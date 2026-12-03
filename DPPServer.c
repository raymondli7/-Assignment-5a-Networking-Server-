#define WIN32_LEAN_AND_MEAN
#define _CRT_SECURE_NO_WARNINGS
#include "DPPServer.h"
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <errno.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <limits.h>
#pragma comment(lib, "ws2_32.lib")

/* Win32 compatibility helpers for the original POSIX simulation. */
typedef CRITICAL_SECTION pthread_mutex_t;
typedef CONDITION_VARIABLE pthread_cond_t;
typedef HANDLE pthread_t;
typedef DWORD (WINAPI *thread_fn)(LPVOID);
static void pthread_mutex_lock(pthread_mutex_t *m) { EnterCriticalSection(m); }
static void pthread_mutex_unlock(pthread_mutex_t *m) { LeaveCriticalSection(m); }
static void pthread_cond_broadcast(pthread_cond_t *c) { WakeAllConditionVariable(c); }
static void pthread_cond_wait(pthread_cond_t *c, pthread_mutex_t *m) {
    SleepConditionVariableCS(c, m, INFINITE);
}
static bool wait_condition_ms(pthread_cond_t *c, pthread_mutex_t *m, DWORD ms) {
    if (SleepConditionVariableCS(c, m, ms)) return true;
    return GetLastError() != ERROR_TIMEOUT;
}
static int pthread_create(pthread_t *t, void *unused, thread_fn fn, void *arg) {
    (void)unused;
    *t = CreateThread(NULL, 0, fn, arg, 0, NULL);
    return *t ? 0 : -1;
}
static void pthread_join(pthread_t t, void *unused) {
    (void)unused;
    WaitForSingleObject(t, INFINITE);
    CloseHandle(t);
}
static void pthread_detach(pthread_t t) { CloseHandle(t); }
static int str_casecmp(const char *a, const char *b) { return _stricmp(a, b); }
static char *next_token(char **cursor) {
    char *p = *cursor;
    while (*p == ' ' || *p == '\t') p++;
    if (!*p) { *cursor = p; return 0; }
    char *start = p;
    while (*p && *p != ' ' && *p != '\t') p++;
    if (*p) *p++ = 0;
    *cursor = p;
    return start;
}

/* All simulation state is protected by sim.mu. No thread blocks on a fork
   mutex: forks are logical resources, and ownership is checked under sim.mu. */
typedef enum { THINKING, HUNGRY, WAITING, EATING, FINISHED } PState;
typedef enum { IDLE, RUNNING, COMPLETED, DEADLOCKED, STOPPED } RunState;
typedef struct {
    int philosophers, forks, eat, think, rounds, force_deadlock;
} Config;
typedef struct {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    Config cfg;
    RunState state;
    int owner[DPP_MAX_PHILOSOPHERS];
    int waiting_for[DPP_MAX_PHILOSOPHERS];
    PState pstate[DPP_MAX_PHILOSOPHERS];
    int completed[DPP_MAX_PHILOSOPHERS];
    int first_forks_acquired;
    bool stop;
    bool manager_active;
    unsigned long generation;
    unsigned long progress_sequence;
} Simulation;
static Simulation sim = {0};
static pthread_mutex_t clients_mu;
static int active_clients = 0;

typedef struct { int id; unsigned long generation; } PhilosopherArg;

static const char *run_name(RunState s) {
    switch(s) { case IDLE:return "IDLE"; case RUNNING:return "RUNNING";
        case COMPLETED:return "COMPLETED"; case DEADLOCKED:return "DEADLOCK";
        case STOPPED:return "STOPPED"; } return "UNKNOWN";
}

static const char *ph_name(PState s) {
    switch(s) { case THINKING:return "THINKING"; case HUNGRY:return "HUNGRY";
        case WAITING:return "WAITING"; case EATING:return "EATING";
        case FINISHED:return "FINISHED"; } return "UNKNOWN";
}

static bool send_all(SOCKET fd, const char *buf, size_t n) {
    while (n) {
        int r = send(fd, buf, (int)n, 0);
        if (r < 0 && WSAGetLastError() == WSAEINTR) continue;
        if (r <= 0) return false;
        buf += r; n -= (size_t)r;
    }
    return true;
}

static bool reply(SOCKET fd, const char *fmt, ...) {
    char buf[4096]; va_list ap; va_start(ap, fmt);
    int n = vsnprintf(buf, sizeof buf, fmt, ap); va_end(ap);
    if (n < 0 || (size_t)n >= sizeof buf) return false;
    return send_all(fd, buf, (size_t)n);
}
static void progress_changed_locked(void) {
    sim.progress_sequence++;
    pthread_cond_broadcast(&sim.cv);
}

static void release_forks_locked(int id) {
    for (int f = 0; f < sim.cfg.forks; f++) if (sim.owner[f] == id) sim.owner[f] = -1;
    sim.waiting_for[id] = -1;
    progress_changed_locked();
}

static bool detect_deadlock_locked(void) {
    int n = sim.cfg.philosophers;
    for (int start = 0; start < n; start++) {
        bool seen[DPP_MAX_PHILOSOPHERS] = {false};
        int p = start;
        while (p >= 0 && p < n) {
            if (seen[p]) return true;
            seen[p] = true;
            int fork = sim.waiting_for[p];
            if (fork < 0 || fork >= sim.cfg.forks) break;
            p = sim.owner[fork];
        }
    }
    return false;
}

static void mark_deadlock_locked(void) {
    if (sim.state == RUNNING && detect_deadlock_locked()) {
        sim.state = DEADLOCKED; sim.stop = true;
        fprintf(stderr, "[DPP] Deadlock detected; stopping simulation\n");
        progress_changed_locked();
    }
}

static bool should_stop_locked(unsigned long gen) {
    return sim.stop || sim.generation != gen;
}


static bool delay_seconds(int seconds, unsigned long gen) {
    ULONGLONG deadline = GetTickCount64() + (ULONGLONG)seconds * 1000ULL;
    pthread_mutex_lock(&sim.mu);
    while (!should_stop_locked(gen) && GetTickCount64() < deadline) {
        ULONGLONG remaining = deadline - GetTickCount64();
        DWORD timeout_ms = remaining > 1000 ? 1000 : (DWORD)remaining;
        if (timeout_ms == 0) break;
        wait_condition_ms(&sim.cv, &sim.mu, timeout_ms);
    }
    bool ok = !should_stop_locked(gen);
    pthread_mutex_unlock(&sim.mu);
    return ok;
}

static bool acquire_fork(int id, int fork, unsigned long gen) {
    pthread_mutex_lock(&sim.mu);
    while (!should_stop_locked(gen)) {
        if (sim.owner[fork] == -1) {
            sim.owner[fork] = id;
            sim.waiting_for[id] = -1;
            progress_changed_locked();
            pthread_mutex_unlock(&sim.mu);
            return true;
        }
        sim.pstate[id] = WAITING;
        sim.waiting_for[id] = fork;
        progress_changed_locked();
        mark_deadlock_locked();
        if (should_stop_locked(gen)) break;
        pthread_cond_wait(&sim.cv, &sim.mu);
    }
    sim.waiting_for[id] = -1;
    pthread_mutex_unlock(&sim.mu);
    return false;
}

static DWORD WINAPI philosopher(LPVOID opaque) {
    PhilosopherArg a = *(PhilosopherArg *)opaque; free(opaque);
    int id = a.id;
    int left = id, right = (id + 1) % sim.cfg.forks;
    for (int round = 0; round < sim.cfg.rounds; round++) {
        pthread_mutex_lock(&sim.mu);
        if (should_stop_locked(a.generation)) { pthread_mutex_unlock(&sim.mu); break; }
        sim.pstate[id] = THINKING;
        progress_changed_locked();
        pthread_mutex_unlock(&sim.mu);
        if (!delay_seconds(sim.cfg.think, a.generation)) break;
        pthread_mutex_lock(&sim.mu);
        if (should_stop_locked(a.generation)) { pthread_mutex_unlock(&sim.mu); break; }
        sim.pstate[id] = HUNGRY;
        progress_changed_locked();
        pthread_mutex_unlock(&sim.mu);
        if (!acquire_fork(id, left, a.generation)) break;
        if (sim.cfg.force_deadlock && round == 0) {
            pthread_mutex_lock(&sim.mu);
            sim.first_forks_acquired++;
            pthread_cond_broadcast(&sim.cv);
            while (!should_stop_locked(a.generation) &&
                   sim.first_forks_acquired < sim.cfg.philosophers)
                pthread_cond_wait(&sim.cv, &sim.mu);
            bool stopped = should_stop_locked(a.generation);
            pthread_mutex_unlock(&sim.mu);
            if (stopped) break;
        }
        if (!acquire_fork(id, right, a.generation)) break;
        pthread_mutex_lock(&sim.mu);
        if (should_stop_locked(a.generation)) { pthread_mutex_unlock(&sim.mu); break; }
        sim.pstate[id] = EATING;
        progress_changed_locked();
        pthread_mutex_unlock(&sim.mu);
        if (!delay_seconds(sim.cfg.eat, a.generation)) break;
        pthread_mutex_lock(&sim.mu);
        release_forks_locked(id);
        sim.completed[id]++;
        progress_changed_locked();
        pthread_mutex_unlock(&sim.mu);
    }
    pthread_mutex_lock(&sim.mu);
    release_forks_locked(id);
    sim.pstate[id] = FINISHED;
    progress_changed_locked();
    pthread_mutex_unlock(&sim.mu);
    return 0;
}

static DWORD WINAPI manager(LPVOID opaque) {
    unsigned long gen = *(unsigned long *)opaque; free(opaque);
    pthread_t tids[DPP_MAX_PHILOSOPHERS]; int created = 0;
    int n = sim.cfg.philosophers;
    for (int i = 0; i < n; i++) {
        PhilosopherArg *a = malloc(sizeof *a);
        if (!a) break;
        *a = (PhilosopherArg){i, gen};
        if (pthread_create(&tids[i], NULL, philosopher, a) != 0) { free(a); break; }
        created++;
    }
    if (created != n) {
        pthread_mutex_lock(&sim.mu);
        sim.stop = true; sim.state = STOPPED;
        progress_changed_locked();
        pthread_cond_broadcast(&sim.cv);
        pthread_mutex_unlock(&sim.mu);
    }
    for (int i = 0; i < created; i++) pthread_join(tids[i], NULL);
    pthread_mutex_lock(&sim.mu);
    if (sim.generation == gen) {
        sim.manager_active = false;
        if (sim.state == RUNNING) sim.state = COMPLETED;
        progress_changed_locked();
        /* DEADLOCK remains visible; fork ownership has been cleaned up. */
    }
    pthread_mutex_unlock(&sim.mu);
    return 0;
}

static void reset_locked(void) {
    sim.cfg = (Config){5, 5, 2, 2, 3, 0};
    sim.state = IDLE; sim.stop = false; sim.manager_active = false; sim.first_forks_acquired = 0;
    progress_changed_locked();
    for (int i = 0; i < DPP_MAX_PHILOSOPHERS; i++) {
        sim.owner[i] = -1; sim.waiting_for[i] = -1;
        sim.pstate[i] = THINKING; sim.completed[i] = 0;
    }
}
static bool parse_int(const char *s, int *out) {
    if (!s || !*s) return false;
    char *end; errno = 0; long v = strtol(s, &end, 10);
    if (errno || *end || v < 0 || v > 1000000) return false;
    *out = (int)v; return true;
}
static void status_response(SOCKET fd) {
    pthread_mutex_lock(&sim.mu);
    reply(fd, "210 SIMULATION %s\r\n", run_name(sim.state));
    for (int i = 0; i < sim.cfg.philosophers; i++)
        reply(fd, "PHILOSOPHER %d: %s ROUNDS %d WAITING_FOR %d\r\n",
              i, ph_name(sim.pstate[i]), sim.completed[i], sim.waiting_for[i]);
    for (int f = 0; f < sim.cfg.forks; f++)
        reply(fd, "FORK %d: OWNER %d\r\n", f, sim.owner[f]);
    reply(fd, ".\r\n");
    pthread_mutex_unlock(&sim.mu);
}


typedef struct {
    RunState state;
    int n, forks, owner[DPP_MAX_PHILOSOPHERS];
    int waiting[DPP_MAX_PHILOSOPHERS], rounds[DPP_MAX_PHILOSOPHERS];
    PState philosopher[DPP_MAX_PHILOSOPHERS];
    unsigned long sequence, generation;
    bool cleaning;
} ProgressSnapshot;

static void snapshot_locked(ProgressSnapshot *p) {
    p->state = sim.state;
    p->n = sim.cfg.philosophers;
    p->forks = sim.cfg.forks;
    p->sequence = sim.progress_sequence;
    p->generation = sim.generation;
    p->cleaning = sim.manager_active;
    for (int i = 0; i < p->n; ++i) {
        p->philosopher[i] = sim.pstate[i];
        p->waiting[i] = sim.waiting_for[i];
        p->rounds[i] = sim.completed[i];
    }
    for (int i = 0; i < p->forks; ++i) p->owner[i] = sim.owner[i];
}

static bool send_progress(SOCKET fd, const ProgressSnapshot *p) {
    if (!reply(fd, "PROGRESS SEQUENCE %lu STATE %s\r\n", p->sequence, run_name(p->state))) return false;
    for (int i = 0; i < p->n; i++) {
        if (!reply(fd, "PHILOSOPHER %d: %s ROUNDS %d WAITING_FOR %d\r\n",
                   i, ph_name(p->philosopher[i]), p->rounds[i], p->waiting[i])) return false;
    }
    for (int i = 0; i < p->forks; i++) {
        if (!reply(fd, "FORK %d: OWNER %d\r\n", i, p->owner[i])) return false;
    }
    return reply(fd, "PROGRESS END\r\n");
}

static void watch_simulation(SOCKET fd) {
    ProgressSnapshot p;
    pthread_mutex_lock(&sim.mu);
    if (sim.state == IDLE) {
        pthread_mutex_unlock(&sim.mu);
        reply(fd, "409 NO SIMULATION TO WATCH\r\n");
        return;
    }
    unsigned long generation = sim.generation;
    snapshot_locked(&p);
    pthread_mutex_unlock(&sim.mu);
    if (!reply(fd, "210 PROGRESS STREAM\r\n")) return;
    for (;;) {
        if (!send_progress(fd, &p)) return;
        if (p.state != RUNNING && !p.cleaning) break;
        pthread_mutex_lock(&sim.mu);
        while (sim.progress_sequence == p.sequence && sim.generation == generation &&
               (sim.state == RUNNING || sim.manager_active)) {
            DWORD timeout_ms = 1000;
            if (!wait_condition_ms(&sim.cv, &sim.mu, timeout_ms)) break;
        }
        snapshot_locked(&p);
        pthread_mutex_unlock(&sim.mu);
        if (p.generation != generation) break;
    }
    reply(fd, "RESULT %s\r\n.\r\n", run_name(p.state));
}

static void process_command(SOCKET fd, char *line) {
    char command_copy[DPP_LINE_MAX];

    strcpy(command_copy, line);
    char *save = command_copy;
    char *cmd = next_token(&save);
    if (!cmd) return;
    char *a = next_token(&save);
    char *b = next_token(&save);
    char *extra = next_token(&save);
    if (!str_casecmp(cmd, "HELP") && !a) {
        reply(fd, "210 COMMANDS\r\nHELP\r\nSET PHILOSOPHERS <2-20>\r\nSET FORKS <2-20>\r\nSET EAT <1-30>\r\nSET THINK <0-30>\r\nSET ROUNDS <1-100>\r\nSET MODE NORMAL|DEADLOCK\r\nSHOW\r\nSTART\r\nSTATUS\r\nWATCH\r\nRESET\r\nQUIT\r\n.\r\n");
    } else if (!str_casecmp(cmd, "SHOW") && !a) {
        pthread_mutex_lock(&sim.mu);
        reply(fd, "210 CONFIGURATION\r\nPHILOSOPHERS: %d\r\nFORKS: %d\r\nEAT: %d\r\nTHINK: %d\r\nROUNDS: %d\r\nMODE: %s\r\nSIMULATION: %s\r\n.\r\n",
              sim.cfg.philosophers, sim.cfg.forks, sim.cfg.eat, sim.cfg.think,
              sim.cfg.rounds, sim.cfg.force_deadlock ? "DEADLOCK" : "NORMAL", run_name(sim.state));
        pthread_mutex_unlock(&sim.mu);
    } else if (!str_casecmp(cmd, "STATUS") && !a) {
        status_response(fd);
    } else if (!str_casecmp(cmd, "WATCH") && !a) {
        watch_simulation(fd);
    } else if (!str_casecmp(cmd, "SET") && a && b && !extra) {
        pthread_mutex_lock(&sim.mu);
        if (sim.state != IDLE) reply(fd, "409 RESET REQUIRED BEFORE CONFIGURATION\r\n");
        else if (!str_casecmp(a, "MODE")) {
            if (!str_casecmp(b, "NORMAL") || !str_casecmp(b, "DEADLOCK")) {
                sim.cfg.force_deadlock = !str_casecmp(b, "DEADLOCK");
                reply(fd, "200 MODE SET\r\n");
            } else reply(fd, "400 INVALID MODE\r\n");
        } else {
            int v, *target = NULL, lo = 0, hi = 0;
            if (!str_casecmp(a, "PHILOSOPHERS")) { target=&sim.cfg.philosophers; lo=2; hi=20; }
            else if (!str_casecmp(a, "FORKS")) { target=&sim.cfg.forks; lo=2; hi=20; }
            else if (!str_casecmp(a, "EAT")) { target=&sim.cfg.eat; lo=1; hi=30; }
            else if (!str_casecmp(a, "THINK")) { target=&sim.cfg.think; lo=0; hi=30; }
            else if (!str_casecmp(a, "ROUNDS")) { target=&sim.cfg.rounds; lo=1; hi=100; }
            if (!target || !parse_int(b, &v) || v < lo || v > hi)
                reply(fd, "400 INVALID SETTING OR VALUE\r\n");
            else { *target = v; reply(fd, "200 %s SET TO %d\r\n", a, v); }
        }
        pthread_mutex_unlock(&sim.mu);
    } else if (!str_casecmp(cmd, "START") && !a) {
        pthread_mutex_lock(&sim.mu);
        if (sim.state != IDLE) reply(fd, "409 RESET REQUIRED BEFORE START\r\n");
        else if (sim.cfg.philosophers != sim.cfg.forks)
            reply(fd, "409 FORKS MUST EQUAL PHILOSOPHERS\r\n");
        else {
            unsigned long *gen = malloc(sizeof *gen);
            if (!gen) reply(fd, "500 OUT OF MEMORY\r\n");
            else {
                *gen = ++sim.generation;
                sim.state = RUNNING; sim.manager_active = true;
                progress_changed_locked();
                pthread_t thread;
                if (pthread_create(&thread, NULL, manager, gen) != 0) {
                    sim.state = IDLE; sim.manager_active = false; free(gen); reply(fd, "500 CANNOT START SIMULATION\r\n");
                } else { pthread_detach(thread); reply(fd, "200 SIMULATION STARTED\r\n"); }
            }
        }
        pthread_mutex_unlock(&sim.mu);
    } else if (!str_casecmp(cmd, "RESET") && !a) {
        pthread_mutex_lock(&sim.mu);
        if (sim.manager_active) reply(fd, "409 SIMULATION STILL CLEANING UP\r\n");
        else { reset_locked(); reply(fd, "200 SIMULATION RESET\r\n"); }
        pthread_mutex_unlock(&sim.mu);
    } else reply(fd, "400 INVALID COMMAND OR ARGUMENTS\r\n");
}
static DWORD WINAPI client_thread(LPVOID opaque) {
    SOCKET fd = *(SOCKET *)opaque; free(opaque);
    DWORD send_timeout_ms = 3000;
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, (const char *)&send_timeout_ms, sizeof send_timeout_ms);
    reply(fd, "220 DPP/1.0 SERVER READY\r\n");
    char line[DPP_LINE_MAX_OLD]; size_t used = 0;
    char buf[512]; int n;
    while ((n = recv(fd, buf, sizeof buf, 0)) > 0) {
        for (int i = 0; i < n; i++) {
            if (buf[i] == '\n') {
                line[used] = '\0';
                if (used && line[used-1] == '\r') line[--used] = '\0';
                if (!str_casecmp(line, "QUIT")) {
                    reply(fd, "221 GOODBYE\r\n"); goto done;
                }
                process_command(fd, line); used = 0;
            } else {line[used++] = buf[i];}
            //else { reply(fd, "400 LINE TOO LONG\r\n"); goto done; }
        }
    }
done:
    closesocket(fd);
    pthread_mutex_lock(&clients_mu); active_clients--; pthread_mutex_unlock(&clients_mu);
    return 0;
}
int main(void) {
    char listen_ip[16];
    int listen_port;

    printf("Enter listening IPv4 address (e.g. 0.0.0.0): ");
    fflush(stdout);
    if (scanf("%15s", listen_ip) != 1) {
        fprintf(stderr, "Invalid IP address input\n");
        return 1;
    }
    printf("Enter listening TCP port (1-65535): ");
    fflush(stdout);
    if (scanf("%d", &listen_port) != 1 || listen_port < 1 || listen_port > 65535) {
        fprintf(stderr, "Invalid port\n");
        return 1;
    }

    WSADATA wsa;
    if (WSAStartup(MAKEWORD(2, 2), &wsa) != 0) {
        fprintf(stderr, "WSAStartup failed\n"); return 1;
    }
    InitializeCriticalSection(&sim.mu);
    InitializeConditionVariable(&sim.cv);
    InitializeCriticalSection(&clients_mu);
    pthread_mutex_lock(&sim.mu); reset_locked(); pthread_mutex_unlock(&sim.mu);
    SOCKET server = socket(AF_INET, SOCK_STREAM, 0);
    if (server == INVALID_SOCKET) { fprintf(stderr, "socket failed: %d\n", WSAGetLastError()); return 1; }
    int yes = 1; setsockopt(server, SOL_SOCKET, SO_REUSEADDR, (const char *)&yes, sizeof yes);
    struct sockaddr_in addr = {0}; addr.sin_family = AF_INET;
    addr.sin_port = htons((u_short)listen_port);
    if (InetPtonA(AF_INET, listen_ip, &addr.sin_addr) != 1) {
        fprintf(stderr, "Invalid IPv4 address: %s\n", listen_ip);
        closesocket(server);
        WSACleanup();
        return 1;
    }
    if (bind(server, (struct sockaddr *)&addr, sizeof addr) != 0 || listen(server, 16) != 0) {
        fprintf(stderr, "bind/listen failed: %d\n", WSAGetLastError()); closesocket(server); return 1;
    }
    printf("DPP/1.0 listening on %s:%d\n", listen_ip, listen_port);
    fflush(stdout);
    for (;;) {
        SOCKET fd = accept(server, NULL, NULL);
        if (fd == INVALID_SOCKET) { if (WSAGetLastError() == WSAEINTR) continue; fprintf(stderr, "accept failed: %d\n", WSAGetLastError()); break; }
        pthread_mutex_lock(&clients_mu);
        if (active_clients >= DPP_MAX_CLIENTS) {
            pthread_mutex_unlock(&clients_mu);
            reply(fd, "421 TOO MANY CLIENTS\r\n"); closesocket(fd); continue;
        }
        active_clients++; pthread_mutex_unlock(&clients_mu);
        SOCKET *arg = malloc(sizeof *arg);
        if (!arg) { closesocket(fd); pthread_mutex_lock(&clients_mu); active_clients--; pthread_mutex_unlock(&clients_mu); continue; }
        *arg = fd; pthread_t tid;
        if (pthread_create(&tid, NULL, client_thread, arg) != 0) {
            free(arg); closesocket(fd);
            pthread_mutex_lock(&clients_mu); active_clients--; pthread_mutex_unlock(&clients_mu);
        } else pthread_detach(tid);
    }
    closesocket(server); WSACleanup(); return 0;
}

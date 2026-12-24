/*
 * IxOS Stage 1 Living-Runtime Linux Platform Tender (`tender.c`)
 *
 * Implements ONLY the minimal OS/hardware mechanisms pure Lean cannot emit:
 *   1. 2 GiB W^X code window (`mmap` + 9 fixed RX trampoline slots at `windowBase`)
 *   2. Shared 64 KiB slab pool (`mmap` + hardware `mprotect` R/RW/NONE + scrub)
 *   3. K OS worker threads (one pthread per CPU core, pinned via `sched_setaffinity`),
 *      running real native x86-64 `.ixsip` code concurrently with cooperative M:N yields
 *   4. Unix domain socket control plane (`ixosctl`)
 *   5. Thread-safe single-owner Monitor mailbox so Lean's main thread executes 100% of
 *      the verified `IxOS.Monitor` + `IxOS.Format` state machine with zero FFI races.
 */

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

#include <lean/lean.h>
#include "ixos_abi.h"

/* From blake3_mini.c */
extern void ixos_blake3_256(const uint8_t *input, size_t len, uint8_t out[32]);

/* From trampoline.S */
extern void ixos_trampoline_stub_0(void);
extern void ixos_trampoline_stub_1(void);
extern void ixos_trampoline_stub_2(void);
extern void ixos_trampoline_stub_3(void);
extern void ixos_trampoline_stub_4(void);
extern void ixos_trampoline_stub_5(void);
extern void ixos_trampoline_stub_6(void);
extern void ixos_trampoline_stub_7(void);
extern void ixos_trampoline_stub_8(void);
extern void ixos_trampoline_stub_9(void);
extern void ixos_trampoline_stub_10(void);
extern void ixos_trampoline_stub_11(void);
extern void ixos_trampoline_stub_12(void);
extern void ixos_trampoline_stub_13(void);
extern void ixos_trampoline_stub_14(void);
extern void ixos_sip_bootstrap_trampoline(void);
extern uint64_t ixos_call_ixcc_init(uint64_t fn, uint64_t region, uint64_t size, uint64_t budget);
extern uint64_t ixos_call_ixcc_step(uint64_t fn, uint64_t region, uint64_t state, uint64_t event,
                                    uint64_t *out_word);
extern uint64_t ixos_call_ixcc_pure(uint64_t fn, uint64_t region, const uint64_t args[4],
                                    uint64_t *out_word);

#define CODE_WINDOW_BYTES (2ULL * 1024ULL * 1024ULL * 1024ULL) /* 2 GiB */
#define SLAB_BYTES        65536ULL
#define MAX_SIPS          4096
#define MAX_CORES         256
#define MAX_RPC_SLOTS     512

/* Request kind constants matching `IxOSDaemon/TenderFfi.lean`. */
#define REQ_DISPATCH     1u
#define REQ_YIELD        2u
#define REQ_SLAB_ALLOC   3u
#define REQ_SLAB_FREE    4u
#define REQ_IPC_SEND     5u
#define REQ_IPC_RECV     6u
#define REQ_FREEZE_ARENA 7u
#define REQ_DROP_ARENA   8u
#define REQ_EXIT_SIP     9u
#define REQ_LOOKUP_ENTRY 10u
#define REQ_SPAWN        11u
#define REQ_KILL_SIP     12u
#define REQ_LOAD_CODE    13u
#define REQ_OPEN_CHAN    14u
#define REQ_SPAWN_TYPED  15u
#define REQ_CTL_LINE     100u
#define REQ_SHUTDOWN     255u

/* Exact layout matching `trampoline.S`! */
typedef struct {
    uint64_t rdi, rsi, rdx, rcx, r8, r9, r10, r11;
    uint64_t rbx, rbp, r12, r13, r14, r15;
    uint64_t stub_or_ret;
    uint64_t ret_rip;
} SipFrame;

/* Exact prefix layout matching `trampoline.S` (offset 0 = saved_sip_rsp, offset 8 = monitor_rsp)! */
typedef struct WorkerCtx {
    uint64_t saved_sip_rsp;
    uint64_t monitor_rsp;
    uint64_t core_id;
    uint64_t current_sip;
    pthread_t thread;
} WorkerCtx;

extern uint64_t ixos_ctx_enter(WorkerCtx *worker, uint64_t sip_rsp);

/* Worker-private TLS pointer (initial-exec model matching GOTTPOFF in `trampoline.S`). */
__thread WorkerCtx *ixos_tls_worker __attribute__((tls_model("initial-exec"))) = NULL;

typedef struct {
    bool     active;
    bool     pending_recv;
    uint64_t saved_rsp;
    void    *stack_mmap;     /* includes 4 KiB bottom guard page */
    size_t   stack_mmap_len;
    char    *arg_blob;       /* optional NUL/newline-delimited args / channel types for .monadicStep */
    char    *pending_spawn_blob; /* optional argBlob passed by .monadicStep spawnBuf */
    uint64_t step_a0;        /* chan0 / pure arg0 */
    uint64_t step_a1;        /* chan1 / pure arg1 */
    uint64_t step_a2;        /* accountId / pure arg2 */
    uint64_t step_a3;        /* pure arg3 */
    uint64_t recv_chan;
    uint64_t recv_cls;
    uint64_t recv_out_ptr;
} SipExecSlot;

typedef struct RpcSlot {
    bool            in_use;
    bool            done;
    uint64_t        req_id;
    uint32_t        kind;
    uint64_t        core_id;
    uint64_t        sip_id;
    uint64_t        a0, a1, a2, a3, a4, a5;
    uint8_t        *payload;
    size_t          payload_len;
    int64_t         resp_status;
    uint64_t        resp_r0, resp_r1, resp_r2;
    char           *resp_text;
    pthread_cond_t  reply_cv;
    struct RpcSlot *next;
} RpcSlot;

static struct {
    uint8_t        *code_window;
    size_t          code_bump;
    uint8_t        *slab_pool;
    uint64_t        num_slabs;
    uint64_t        num_cores;
    char            socket_path[256];
    char            store_dir[256];
    int             listen_fd;
    pthread_t       ctl_thread;
    volatile bool   shutting_down;

    WorkerCtx       workers[MAX_CORES];
    SipExecSlot     sips[MAX_SIPS];
    pthread_mutex_t sip_lock;

    /* Single-owner Lean Monitor RPC mailbox */
    pthread_mutex_t mbox_lock;
    pthread_cond_t  mbox_cv;
    pthread_cond_t  runnable_cv;
    uint64_t        runnable_epoch;
    uint64_t        next_req_id;
    RpcSlot        *q_head;
    RpcSlot        *q_tail;
    RpcSlot         slots[MAX_RPC_SLOTS];
} G;

static size_t align_up_sz(size_t n, size_t a) {
    return (n + a - 1) & ~(a - 1);
}

/* Submit a synchronous RPC to the Lean Monitor thread and block until Lean replies. */
static void rpc_call(uint32_t kind, uint64_t core_id, uint64_t sip_id,
                     uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3,
                     uint64_t a4, uint64_t a5,
                     const uint8_t *payload, size_t payload_len,
                     int64_t *out_status, uint64_t *out_r0, uint64_t *out_r1,
                     uint64_t *out_r2, char **out_text) {
    pthread_mutex_lock(&G.mbox_lock);
    if (G.shutting_down) {
        pthread_mutex_unlock(&G.mbox_lock);
        if (out_status) *out_status = -1;
        if (out_r0) *out_r0 = 0;
        if (out_r1) *out_r1 = 0;
        if (out_r2) *out_r2 = 0;
        if (out_text) *out_text = NULL;
        return;
    }
    RpcSlot *slot = NULL;
    while (!slot && !G.shutting_down) {
        for (int i = 0; i < MAX_RPC_SLOTS; i++) {
            if (!G.slots[i].in_use) {
                slot = &G.slots[i];
                break;
            }
        }
        if (!slot && !G.shutting_down) pthread_cond_wait(&G.runnable_cv, &G.mbox_lock);
    }
    if (!slot || G.shutting_down) {
        pthread_mutex_unlock(&G.mbox_lock);
        if (out_status) *out_status = -1;
        if (out_r0) *out_r0 = 0;
        if (out_r1) *out_r1 = 0;
        if (out_r2) *out_r2 = 0;
        if (out_text) *out_text = NULL;
        return;
    }

    slot->in_use = true;
    slot->done = false;
    slot->req_id = ++G.next_req_id;
    slot->kind = kind;
    slot->core_id = core_id;
    slot->sip_id = sip_id;
    slot->a0 = a0; slot->a1 = a1; slot->a2 = a2;
    slot->a3 = a3; slot->a4 = a4; slot->a5 = a5;
    slot->payload = NULL;
    slot->payload_len = payload_len;
    if (payload && payload_len > 0) {
        slot->payload = (uint8_t *)malloc(payload_len);
        memcpy(slot->payload, payload, payload_len);
    }
    slot->resp_status = 0;
    slot->resp_r0 = slot->resp_r1 = slot->resp_r2 = 0;
    slot->resp_text = NULL;
    slot->next = NULL;

    if (G.q_tail) {
        G.q_tail->next = slot;
        G.q_tail = slot;
    } else {
        G.q_head = G.q_tail = slot;
    }
    pthread_cond_signal(&G.mbox_cv);

    while (!slot->done) {
        pthread_cond_wait(&slot->reply_cv, &G.mbox_lock);
    }

    if (out_status) *out_status = slot->resp_status;
    if (out_r0) *out_r0 = slot->resp_r0;
    if (out_r1) *out_r1 = slot->resp_r1;
    if (out_r2) *out_r2 = slot->resp_r2;
    if (out_text) {
        *out_text = slot->resp_text;
    } else if (slot->resp_text) {
        free(slot->resp_text);
    }
    if (slot->payload) free(slot->payload);
    slot->payload = NULL;
    slot->resp_text = NULL;
    slot->in_use = false;
    pthread_cond_signal(&G.runnable_cv);
    pthread_mutex_unlock(&G.mbox_lock);
}

/* Handle `ixos_io` locally on worker core without stalling the Monitor thread. */
static int64_t handle_sip_io(uint64_t sip_id, uint64_t core_id,
                             uint64_t op, uint64_t fd, uint64_t buf_ptr, uint64_t len) {
    if (op == IXOS_IO_READ) {
        if (fd != 0) return -EBADF;
        if (!buf_ptr || len == 0) return 0;
        if (len > 4096) len = 4096;
        struct pollfd pfd;
        pfd.fd = 0;
        pfd.events = POLLIN;
        pfd.revents = 0;
        int pr = poll(&pfd, 1, 20);
        if (pr == 0) return -EAGAIN;
        if (pr < 0) return -errno;
        ssize_t n = read(0, (void *)(uintptr_t)buf_ptr, (size_t)len);
        return (n < 0) ? (int64_t)(-errno) : (int64_t)n;
    } else if (op == IXOS_IO_WRITE) {
        if (fd != 1 && fd != 2) return -EBADF;
        if (len > 65536) len = 65536;
        char hdr[64];
        int hlen = snprintf(hdr, sizeof(hdr), "[sip %llu @ core %llu] ",
                            (unsigned long long)sip_id, (unsigned long long)core_id);
        FILE *out = (fd == 2) ? stderr : stdout;
        flockfile(out);
        fwrite(hdr, 1, (size_t)hlen, out);
        if (buf_ptr && len > 0) fwrite((const void *)(uintptr_t)buf_ptr, 1, (size_t)len, out);
        fflush(out);
        funlockfile(out);
        return (int64_t)len;
    } else if (op == IXOS_IO_WRITE_RAW) {
        if (fd != 1 && fd != 2) return -EBADF;
        if (len > 65536) len = 65536;
        FILE *out = (fd == 2) ? stderr : stdout;
        flockfile(out);
        if (buf_ptr && len > 0) fwrite((const void *)(uintptr_t)buf_ptr, 1, (size_t)len, out);
        fflush(out);
        funlockfile(out);
        return (int64_t)len;
    } else if (op == IXOS_IO_CLOCK) {
        struct timespec ts;
        clock_gettime(CLOCK_MONOTONIC, &ts);
        return (int64_t)((uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec);
    } else if (op == IXOS_IO_READ_STORE) {
        /* Read a flat filename strictly inside `G.store_dir` (no '/', no '..'). */
        if (G.store_dir[0] == '\0' || fd == 0 || buf_ptr == 0 || len == 0) return -ENOENT;
        const char *rel = (const char *)(uintptr_t)fd;
        size_t rlen = 0;
        while (rlen < 128 && rel[rlen] != '\0') {
            char c = rel[rlen];
            bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                      (c >= '0' && c <= '9') || c == '.' || c == '_' || c == '-';
            if (!ok) return -EINVAL;
            rlen++;
        }
        if (rlen == 0 || rlen >= 128 || strstr(rel, "..") != NULL) return -EINVAL;
        char full[512];
        int n = snprintf(full, sizeof(full), "%s/%s", G.store_dir, rel);
        if (n <= 0 || (size_t)n >= sizeof(full)) return -ENAMETOOLONG;
        int f = open(full, O_RDONLY);
        if (f < 0) return -errno;
        if (len > SLAB_BYTES) len = SLAB_BYTES;
        size_t got = 0;
        while (got < (size_t)len) {
            ssize_t r = read(f, (uint8_t *)(uintptr_t)buf_ptr + got, (size_t)len - got);
            if (r < 0) {
                int e = errno;
                close(f);
                return -e;
            }
            if (r == 0) break;
            got += (size_t)r;
        }
        close(f);
        return (int64_t)got;
    }
    return -ENOSYS;
}

/* Worker OS thread (1 per CPU core): dispatches runnable SIPs and executes native x86-64. */
static void *worker_thread_main(void *arg) {
    WorkerCtx *w = (WorkerCtx *)arg;
    ixos_tls_worker = w;

    /* Best-effort CPU affinity pinning (1 thread per host core). */
    long nproc = sysconf(_SC_NPROCESSORS_ONLN);
    if (nproc > 0) {
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET((int)(w->core_id % (uint64_t)nproc), &set);
        (void)pthread_setaffinity_np(pthread_self(), sizeof(set), &set);
    }

    while (!G.shutting_down) {
        uint64_t epoch_before;
        pthread_mutex_lock(&G.mbox_lock);
        epoch_before = G.runnable_epoch;
        pthread_mutex_unlock(&G.mbox_lock);

        int64_t dispatched = 0;
        uint64_t sip_id = 0;
        rpc_call(REQ_DISPATCH, w->core_id, 0, 0, 0, 0, 0, 0, 0, NULL, 0,
                 &dispatched, &sip_id, NULL, NULL, NULL);

        if (dispatched != 1) {
            pthread_mutex_lock(&G.mbox_lock);
            if (!G.shutting_down && G.runnable_epoch == epoch_before) {
                pthread_cond_wait(&G.runnable_cv, &G.mbox_lock);
            }
            pthread_mutex_unlock(&G.mbox_lock);
            continue;
        }

        if (sip_id >= MAX_SIPS) continue;
        w->current_sip = sip_id;

        pthread_mutex_lock(&G.sip_lock);
        SipExecSlot *slot = &G.sips[sip_id];
        if (!slot->active) {
            pthread_mutex_unlock(&G.sip_lock);
            continue;
        }
        uint64_t sip_rsp = slot->saved_rsp;
        bool retry_recv = slot->pending_recv;
        uint64_t r_chan = slot->recv_chan;
        uint64_t r_cls  = slot->recv_cls;
        uint64_t r_out  = slot->recv_out_ptr;
        pthread_mutex_unlock(&G.sip_lock);

        /* If SIP was parked in blockedRecv and just woke up, transparently retry recvMsg! */
        if (retry_recv) {
            int64_t st_code = 0;
            uint64_t mk = 0, mv = 0, mh = 0;
            rpc_call(REQ_IPC_RECV, w->core_id, sip_id, r_chan, r_cls, 0, 0, 0, 0, NULL, 0,
                     &st_code, &mk, &mv, &mh, NULL);
            if (st_code == 1) {
                /* Still blocked (spurious wakeup / another waiter took it). */
                continue;
            }
            SipFrame *f = (SipFrame *)(uintptr_t)sip_rsp;
            if (st_code == 0 && r_out != 0) {
                struct ixos_msg *m = (struct ixos_msg *)(uintptr_t)r_out;
                m->kind = mk;
                m->value = mv;
                m->handle = mh;
            }
            f->stub_or_ret = (uint64_t)st_code;
            pthread_mutex_lock(&G.sip_lock);
            slot->pending_recv = false;
            pthread_mutex_unlock(&G.sip_lock);
        }

        /* Execute SIP natively on this core until it yields, blocks, or exits! */
        bool keep_running = true;
        while (keep_running && !G.shutting_down) {
            uint64_t stub_id = ixos_ctx_enter(w, sip_rsp);
            sip_rsp = w->saved_sip_rsp;
            SipFrame *frame = (SipFrame *)(uintptr_t)sip_rsp;

            /* If SIP was forcibly killed externally (`ixosctl kill`), evict & reclaim stack! */
            pthread_mutex_lock(&G.sip_lock);
            bool still_active = slot->active;
            if (!still_active && slot->stack_mmap) {
                munmap(slot->stack_mmap, slot->stack_mmap_len);
                slot->stack_mmap = NULL;
                slot->stack_mmap_len = 0;
            }
            pthread_mutex_unlock(&G.sip_lock);
            if (!still_active) {
                keep_running = false;
                break;
            }

            switch (stub_id) {
            case 0: { /* ixos_yield() */
                pthread_mutex_lock(&G.sip_lock);
                slot->saved_rsp = sip_rsp;
                pthread_mutex_unlock(&G.sip_lock);
                frame->stub_or_ret = 0;
                rpc_call(REQ_YIELD, w->core_id, sip_id, 0, 0, 0, 0, 0, 0, NULL, 0,
                         NULL, NULL, NULL, NULL, NULL);
                keep_running = false; /* release core to next runnable SIP */
                break;
            }
            case 1: { /* ixos_slab_alloc(cls) */
                int64_t st_code = 0;
                uint64_t base = 0;
                rpc_call(REQ_SLAB_ALLOC, w->core_id, sip_id, frame->rdi, 0, 0, 0, 0, 0, NULL, 0,
                         &st_code, &base, NULL, NULL, NULL);
                frame->stub_or_ret = (st_code == 0) ? base : 0ULL;
                break;
            }
            case 2: { /* ixos_slab_free(base) */
                int64_t st_code = 0;
                rpc_call(REQ_SLAB_FREE, w->core_id, sip_id, frame->rdi, 0, 0, 0, 0, 0, NULL, 0,
                         &st_code, NULL, NULL, NULL, NULL);
                frame->stub_or_ret = (uint64_t)st_code;
                break;
            }
            case 3: { /* ixos_ipc_send(chan, kind, arg0, offset, type_addr_ptr) */
                int64_t st_code = -EINVAL;
                if (frame->r8 != 0) {
                    rpc_call(REQ_IPC_SEND, w->core_id, sip_id,
                             frame->rdi, frame->rsi, frame->rdx, frame->rcx, 0, 0,
                             (const uint8_t *)(uintptr_t)frame->r8, 32,
                             &st_code, NULL, NULL, NULL, NULL);
                }
                frame->stub_or_ret = (uint64_t)st_code;
                break;
            }
            case 4: { /* ixos_ipc_recv(chan, recv_cls, out_msg_ptr) */
                int64_t st_code = 0;
                uint64_t mk = 0, mv = 0, mh = 0;
                rpc_call(REQ_IPC_RECV, w->core_id, sip_id,
                         frame->rdi, frame->rsi, 0, 0, 0, 0, NULL, 0,
                         &st_code, &mk, &mv, &mh, NULL);
                if (st_code == 1) {
                    /* Parked in blockedRecv: save frame & release core! */
                    pthread_mutex_lock(&G.sip_lock);
                    slot->saved_rsp = sip_rsp;
                    slot->pending_recv = true;
                    slot->recv_chan = frame->rdi;
                    slot->recv_cls  = frame->rsi;
                    slot->recv_out_ptr = frame->rdx;
                    pthread_mutex_unlock(&G.sip_lock);
                    keep_running = false;
                } else {
                    if (st_code == 0 && frame->rdx != 0) {
                        struct ixos_msg *m = (struct ixos_msg *)(uintptr_t)frame->rdx;
                        m->kind = mk;
                        m->value = mv;
                        m->handle = mh;
                    }
                    frame->stub_or_ret = (uint64_t)st_code;
                }
                break;
            }
            case 5: { /* ixos_freeze_arena(slab_base, type_addr_ptr) */
                int64_t st_code = -EINVAL;
                uint64_t aid = 0;
                if (frame->rsi != 0) {
                    rpc_call(REQ_FREEZE_ARENA, w->core_id, sip_id, frame->rdi, 0, 0, 0, 0, 0,
                             (const uint8_t *)(uintptr_t)frame->rsi, 32,
                             &st_code, &aid, NULL, NULL, NULL);
                }
                frame->stub_or_ret = (st_code == 0) ? aid : (uint64_t)st_code;
                break;
            }
            case 6: { /* ixos_drop_arena(arena_id) */
                int64_t st_code = 0;
                rpc_call(REQ_DROP_ARENA, w->core_id, sip_id, frame->rdi, 0, 0, 0, 0, 0, NULL, 0,
                         &st_code, NULL, NULL, NULL, NULL);
                frame->stub_or_ret = (uint64_t)st_code;
                break;
            }
            case 7: { /* ixos_io(op, fd, buf, len) */
                int64_t res = handle_sip_io(sip_id, w->core_id,
                                            frame->rdi, frame->rsi, frame->rdx, frame->rcx);
                frame->stub_or_ret = (uint64_t)res;
                break;
            }
            case 9: { /* ixos_lookup_entry(target_addr_ptr) */
                int64_t st_code = -EINVAL;
                uint64_t code_id = 0;
                if (frame->rdi != 0) {
                    rpc_call(REQ_LOOKUP_ENTRY, w->core_id, sip_id, 0, 0, 0, 0, 0, 0,
                             (const uint8_t *)(uintptr_t)frame->rdi, 32,
                             &st_code, &code_id, NULL, NULL, NULL);
                }
                frame->stub_or_ret = (st_code == 0) ? code_id : (uint64_t)st_code;
                break;
            }
            case 10: { /* ixos_spawn(account, target_addr_ptr, a0, a1, a2) */
                int64_t st_code = -EINVAL;
                uint64_t child_sid = 0;
                if (frame->rsi != 0) {
                    char *sblob = NULL;
                    pthread_mutex_lock(&G.sip_lock);
                    sblob = slot->pending_spawn_blob;
                    slot->pending_spawn_blob = NULL;
                    pthread_mutex_unlock(&G.sip_lock);
                    if (sblob && sblob[0] != '\0') {
                        size_t blen = strlen(sblob);
                        uint8_t *tmp = (uint8_t *)malloc(32 + blen);
                        memcpy(tmp, (const uint8_t *)(uintptr_t)frame->rsi, 32);
                        memcpy(tmp + 32, sblob, blen);
                        rpc_call(REQ_SPAWN, w->core_id, sip_id,
                                 frame->rdi, frame->rdx, frame->rcx, frame->r8, 0, 0,
                                 tmp, 32 + blen,
                                 &st_code, &child_sid, NULL, NULL, NULL);
                        free(tmp);
                    } else {
                        rpc_call(REQ_SPAWN, w->core_id, sip_id,
                                 frame->rdi, frame->rdx, frame->rcx, frame->r8, 0, 0,
                                 (const uint8_t *)(uintptr_t)frame->rsi, 32,
                                 &st_code, &child_sid, NULL, NULL, NULL);
                    }
                    if (sblob) free(sblob);
                }
                frame->stub_or_ret = (st_code == 0) ? child_sid : (uint64_t)st_code;
                break;
            }
            case 11: { /* ixos_kill(target_sip_id) */
                int64_t st_code = 0;
                rpc_call(REQ_KILL_SIP, w->core_id, sip_id, frame->rdi, 0, 0, 0, 0, 0, NULL, 0,
                         &st_code, NULL, NULL, NULL, NULL);
                frame->stub_or_ret = (uint64_t)st_code;
                break;
            }
            case 12: { /* ixos_load_code(ixsip_bytes_ptr, len) */
                int64_t st_code = -EINVAL;
                uint64_t code_id = 0;
                if (frame->rdi != 0 && frame->rsi > 0 && frame->rsi <= (1024ULL * 1024ULL)) {
                    rpc_call(REQ_LOAD_CODE, w->core_id, sip_id, 0, 0, 0, 0, 0, 0,
                             (const uint8_t *)(uintptr_t)frame->rdi, (size_t)frame->rsi,
                             &st_code, &code_id, NULL, NULL, NULL);
                }
                frame->stub_or_ret = (st_code == 0) ? code_id : (uint64_t)st_code;
                break;
            }
            case 13: { /* ixos_open_chan(receiver_sip, type_addr_ptr, cap) */
                int64_t st_code = -EINVAL;
                uint64_t chan_id = 0;
                if (frame->rsi != 0) {
                    rpc_call(REQ_OPEN_CHAN, w->core_id, sip_id,
                             frame->rdi, frame->rdx, 0, 0, 0, 0,
                             (const uint8_t *)(uintptr_t)frame->rsi, 32,
                             &st_code, &chan_id, NULL, NULL, NULL);
                }
                frame->stub_or_ret = (st_code == 0) ? chan_id : (uint64_t)st_code;
                break;
            }
            case 14: { /* ixos_spawn_typed(account, target_addr_ptr, args_ptr, nargs) */
                int64_t st_code = -EINVAL;
                uint64_t child_sid = 0;
                uint64_t nargs = frame->rcx;
                if (frame->rsi != 0 && nargs <= 5 && (nargs == 0 || frame->rdx != 0)) {
                    size_t plen = 32 + (size_t)nargs * sizeof(struct ixos_spawn_arg);
                    uint8_t *tmp = (uint8_t *)malloc(plen);
                    memcpy(tmp, (const uint8_t *)(uintptr_t)frame->rsi, 32);
                    if (nargs > 0) {
                        memcpy(tmp + 32, (const void *)(uintptr_t)frame->rdx,
                               (size_t)nargs * sizeof(struct ixos_spawn_arg));
                    }
                    rpc_call(REQ_SPAWN_TYPED, w->core_id, sip_id,
                             frame->rdi, nargs, 0, 0, 0, 0,
                             tmp, plen, &st_code, &child_sid, NULL, NULL, NULL);
                    free(tmp);
                }
                frame->stub_or_ret = (st_code == 0) ? child_sid : (uint64_t)st_code;
                break;
            }
            case 8: /* ixos_exit(code) */
            default: {
                rpc_call(REQ_EXIT_SIP, w->core_id, sip_id, frame->rdi, 0, 0, 0, 0, 0, NULL, 0,
                         NULL, NULL, NULL, NULL, NULL);
                /* Now off the SIP's stack: safe to unmap coroutine stack! */
                pthread_mutex_lock(&G.sip_lock);
                if (slot->stack_mmap) {
                    munmap(slot->stack_mmap, slot->stack_mmap_len);
                    slot->stack_mmap = NULL;
                    slot->stack_mmap_len = 0;
                }
                slot->active = false;
                slot->pending_recv = false;
                pthread_mutex_unlock(&G.sip_lock);
                keep_running = false;
                break;
            }
            }
        }
    }
    return NULL;
}

/* Control-plane Unix socket thread (`ixosctl` client handler). */
static void *ctl_thread_main(void *arg) {
    (void)arg;
    while (!G.shutting_down) {
        int cfd = accept(G.listen_fd, NULL, NULL);
        if (cfd < 0) {
            if (errno == EINTR) continue;
            break;
        }
        char buf[4096];
        ssize_t n = read(cfd, buf, sizeof(buf) - 1);
        if (n > 0) {
            buf[n] = '\0';
            while (n > 0 && (buf[n - 1] == '\n' || buf[n - 1] == '\r')) buf[--n] = '\0';
            char *reply = NULL;
            rpc_call(REQ_CTL_LINE, 0, 0, 0, 0, 0, 0, 0, 0,
                     (const uint8_t *)buf, (size_t)n, NULL, NULL, NULL, NULL, &reply);
            if (reply) {
                size_t rlen = strlen(reply);
                (void)write(cfd, reply, rlen);
                (void)write(cfd, "\n", 1);
                bool was_shutdown = (strncmp(reply, "OK SHUTTING_DOWN", 16) == 0);
                free(reply);
                if (was_shutdown) {
                    close(cfd);
                    break;
                }
            }
        }
        close(cfd);
    }
    return NULL;
}

static void populate_trampoline_page(uint8_t *page) {
    void (*targets[15])(void) = {
        ixos_trampoline_stub_0, ixos_trampoline_stub_1, ixos_trampoline_stub_2,
        ixos_trampoline_stub_3, ixos_trampoline_stub_4, ixos_trampoline_stub_5,
        ixos_trampoline_stub_6, ixos_trampoline_stub_7, ixos_trampoline_stub_8,
        ixos_trampoline_stub_9, ixos_trampoline_stub_10, ixos_trampoline_stub_11,
        ixos_trampoline_stub_12, ixos_trampoline_stub_13, ixos_trampoline_stub_14
    };
    memset(page, 0x90, 4096);
    for (int i = 0; i < 15; i++) {
        uint8_t *slot = page + 16 * i;
        uint64_t addr = (uint64_t)(uintptr_t)targets[i];
        /* movabs rax, addr (48 B8 <8B>); jmp rax (FF E0) */
        slot[0] = 0x48;
        slot[1] = 0xB8;
        memcpy(slot + 2, &addr, 8);
        slot[10] = 0xFF;
        slot[11] = 0xE0;
    }
}

/* ========================= Lean FFI Exports ========================= */

LEAN_EXPORT lean_obj_res ixos_tender_nproc(lean_obj_arg u) {
    (void)u;
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(n > 0 ? n : 1)));
}

LEAN_EXPORT lean_obj_res ixos_tender_start(uint64_t num_cores, uint64_t num_slabs,
                                           b_lean_obj_arg sock_path_obj,
                                           b_lean_obj_arg store_dir_obj) {
    signal(SIGPIPE, SIG_IGN);
    memset(&G, 0, sizeof(G));
    if (num_cores == 0) num_cores = 1;
    if (num_cores > MAX_CORES) num_cores = MAX_CORES;
    G.num_cores = num_cores;
    G.num_slabs = num_slabs;
    G.listen_fd = -1;
    const char *sdir = lean_string_cstr(store_dir_obj);
    if (sdir && sdir[0] != '\0') {
        snprintf(G.store_dir, sizeof(G.store_dir), "%s", sdir);
    }

    pthread_mutex_init(&G.sip_lock, NULL);
    pthread_mutex_init(&G.mbox_lock, NULL);
    pthread_cond_init(&G.mbox_cv, NULL);
    pthread_cond_init(&G.runnable_cv, NULL);
    for (int i = 0; i < MAX_RPC_SLOTS; i++) {
        pthread_cond_init(&G.slots[i].reply_cv, NULL);
    }

    /* 1. Reserve 2 GiB W^X code window (`PROT_NONE` reservation). */
    void *win = mmap(NULL, CODE_WINDOW_BYTES, PROT_NONE,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (win == MAP_FAILED) goto fail;
    G.code_window = (uint8_t *)win;

    /* Map and populate `[windowBase .. windowBase + 4 KiB)` with the 9 fixed RX stubs. */
    if (mprotect(G.code_window, 4096, PROT_READ | PROT_WRITE) != 0) goto fail;
    populate_trampoline_page(G.code_window);
    if (mprotect(G.code_window, 4096, PROT_READ | PROT_EXEC) != 0) goto fail;
    G.code_bump = 4096;

    /* 2. Reserve shared `num_slabs * 65536` slab pool. */
    void *pool = mmap(NULL, (size_t)(num_slabs * SLAB_BYTES), PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (pool == MAP_FAILED) goto fail;
    G.slab_pool = (uint8_t *)pool;

    /* 3. Bind Unix domain socket for `ixosctl`. */
    const char *spath = lean_string_cstr(sock_path_obj);
    snprintf(G.socket_path, sizeof(G.socket_path), "%s", spath);
    unlink(G.socket_path);
    G.listen_fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (G.listen_fd < 0) goto fail;
    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    snprintf(addr.sun_path, sizeof(addr.sun_path), "%s", G.socket_path);
    if (bind(G.listen_fd, (struct sockaddr *)&addr, sizeof(addr)) != 0) goto fail;
    if (listen(G.listen_fd, 64) != 0) goto fail;

    /* 4. Launch K worker OS threads (1 per core) + 1 control-plane thread. */
    for (uint64_t i = 0; i < G.num_cores; i++) {
        G.workers[i].core_id = i;
        if (pthread_create(&G.workers[i].thread, NULL, worker_thread_main, &G.workers[i]) != 0)
            goto fail;
    }
    if (pthread_create(&G.ctl_thread, NULL, ctl_thread_main, NULL) != 0) goto fail;

    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint64((uint64_t)(uintptr_t)G.code_window));
    lean_ctor_set(pair, 1, lean_box_uint64((uint64_t)(uintptr_t)G.slab_pool));
    return lean_io_result_mk_ok(pair);

fail: ;
    lean_object *z = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(z, 0, lean_box_uint64(0));
    lean_ctor_set(z, 1, lean_box_uint64(0));
    return lean_io_result_mk_ok(z);
}

LEAN_EXPORT lean_obj_res ixos_tender_next_req(lean_obj_arg u) {
    (void)u;
    pthread_mutex_lock(&G.mbox_lock);
    while (!G.q_head) {
        pthread_cond_wait(&G.mbox_cv, &G.mbox_lock);
    }
    RpcSlot *slot = G.q_head;
    G.q_head = slot->next;
    if (!G.q_head) G.q_tail = NULL;
    slot->next = NULL;

    uint64_t req_id = slot->req_id;
    uint32_t kind   = slot->kind;
    uint64_t core   = slot->core_id;
    uint64_t sip    = slot->sip_id;
    uint64_t a0 = slot->a0, a1 = slot->a1, a2 = slot->a2;
    uint64_t a3 = slot->a3, a4 = slot->a4, a5 = slot->a5;
    lean_object *ba = lean_alloc_sarray(1, slot->payload_len, slot->payload_len);
    if (slot->payload && slot->payload_len > 0) {
        memcpy(lean_sarray_cptr(ba), slot->payload, slot->payload_len);
    }
    pthread_mutex_unlock(&G.mbox_lock);

    /*
     * Lean 4 structure layout for `TenderReq`:
     *   1 object field: `payload : ByteArray` (field 0)
     *   Scalar bytes (sorted descending by alignment / exact Lean ctor layout):
     *   9 x UInt64 (72 bytes) + 1 x UInt32 (4 bytes) = 76 bytes!
     *   Wait: Lean 4 lays out scalar fields in decreasing alignment order (UInt64s in decl
     *   order, then UInt32s in decl order):
     *     offset  0: reqId (u64)
     *     offset  8: coreId (u64)
     *     offset 16: sipId (u64)
     *     offset 24: a0 (u64)
     *     offset 32: a1 (u64)
     *     offset 40: a2 (u64)
     *     offset 48: a3 (u64)
     *     offset 56: a4 (u64)
     *     offset 64: a5 (u64)
     *     offset 72: kind (u32)
     */
    lean_object *obj = lean_alloc_ctor(0, 1, 9 * 8 + 4);
    lean_ctor_set(obj, 0, ba);
    lean_ctor_set_uint64(obj, sizeof(void *) + 0,  req_id);
    lean_ctor_set_uint64(obj, sizeof(void *) + 8,  core);
    lean_ctor_set_uint64(obj, sizeof(void *) + 16, sip);
    lean_ctor_set_uint64(obj, sizeof(void *) + 24, a0);
    lean_ctor_set_uint64(obj, sizeof(void *) + 32, a1);
    lean_ctor_set_uint64(obj, sizeof(void *) + 40, a2);
    lean_ctor_set_uint64(obj, sizeof(void *) + 48, a3);
    lean_ctor_set_uint64(obj, sizeof(void *) + 56, a4);
    lean_ctor_set_uint64(obj, sizeof(void *) + 64, a5);
    lean_ctor_set_uint32(obj, sizeof(void *) + 72, kind);
    return lean_io_result_mk_ok(obj);
}

LEAN_EXPORT lean_obj_res ixos_tender_reply(uint64_t req_id, uint64_t status_u64,
                                           uint64_t r0, uint64_t r1, uint64_t r2,
                                           b_lean_obj_arg text_obj, uint8_t wake_workers) {
    pthread_mutex_lock(&G.mbox_lock);
    for (int i = 0; i < MAX_RPC_SLOTS; i++) {
        if (G.slots[i].in_use && G.slots[i].req_id == req_id) {
            G.slots[i].resp_status = (int64_t)status_u64;
            G.slots[i].resp_r0 = r0;
            G.slots[i].resp_r1 = r1;
            G.slots[i].resp_r2 = r2;
            const char *s = lean_string_cstr(text_obj);
            if (s && s[0] != '\0') G.slots[i].resp_text = strdup(s);
            G.slots[i].done = true;
            pthread_cond_signal(&G.slots[i].reply_cv);
            break;
        }
    }
    if (wake_workers) {
        G.runnable_epoch++;
        pthread_cond_broadcast(&G.runnable_cv);
    }
    pthread_mutex_unlock(&G.mbox_lock);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixos_tender_next_load_base(lean_obj_arg u) {
    (void)u;
    uint64_t addr = (uint64_t)(uintptr_t)(G.code_window + G.code_bump);
    return lean_io_result_mk_ok(lean_box_uint64(addr));
}

LEAN_EXPORT lean_obj_res ixos_tender_map_module(uint64_t load_base,
                                                b_lean_obj_arg text_ba,
                                                b_lean_obj_arg rodata_ba) {
    size_t text_len = lean_sarray_size(text_ba);
    size_t rodata_len = lean_sarray_size(rodata_ba);
    size_t text_pages = align_up_sz(text_len, 4096);
    size_t rodata_pages = align_up_sz(rodata_len, 4096);
    size_t total = text_pages + rodata_pages;

    uint64_t expected = (uint64_t)(uintptr_t)(G.code_window + G.code_bump);
    if (load_base != expected || G.code_bump + total > CODE_WINDOW_BYTES) {
        return lean_io_result_mk_ok(lean_box(0));
    }

    uint8_t *dst = G.code_window + G.code_bump;
    if (mprotect(dst, total, PROT_READ | PROT_WRITE) != 0) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    memset(dst, 0x90, text_pages);
    memcpy(dst, lean_sarray_cptr(text_ba), text_len);
    if (rodata_pages > 0) {
        memset(dst + text_pages, 0, rodata_pages);
        memcpy(dst + text_pages, lean_sarray_cptr(rodata_ba), rodata_len);
    }
    /* Enforce W^X: .text = RX, .rodata = R (non-executable, non-writable). */
    if (mprotect(dst, text_pages, PROT_READ | PROT_EXEC) != 0) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    if (rodata_pages > 0) {
        if (mprotect(dst + text_pages, rodata_pages, PROT_READ) != 0) {
            return lean_io_result_mk_ok(lean_box(0));
        }
    }
    G.code_bump += total;
    return lean_io_result_mk_ok(lean_box(1));
}

LEAN_EXPORT lean_obj_res ixos_tender_slab_protect(uint64_t slab_idx, uint64_t prot_mode,
                                                  uint8_t scrub) {
    if (slab_idx < G.num_slabs && G.slab_pool) {
        uint8_t *addr = G.slab_pool + slab_idx * SLAB_BYTES;
        if (scrub) {
            (void)mprotect(addr, SLAB_BYTES, PROT_READ | PROT_WRITE);
            memset(addr, 0, SLAB_BYTES);
        }
        int prot = PROT_NONE;
        if (prot_mode == 1) prot = PROT_READ;
        else if (prot_mode == 2) prot = PROT_READ | PROT_WRITE;
        (void)mprotect(addr, SLAB_BYTES, prot);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/*
 * Native `.monadicStep` coroutine runner for IxCC-compiled Lean `StepMachine` roots
 * (`step : Nat -> Nat -> Nat`, exact `IxCC.Exe.Machine` ABI + IxOS `read`/`yield`/`rtOp`/`bufPut`
 * kinds 4..7). Runs ON the SIP's own coroutine stack so every slab/IPC/lookup/spawn/load/kill
 * call transitions cleanly through the normal trampolines into the verified Lean Monitor.
 */
static void step_flush_buf(uint64_t fd, char *buf, size_t *len) {
    if (*len > 0) {
        typedef int64_t (*io_stub_fn)(uint64_t, uint64_t, const void *, uint64_t);
        ((io_stub_fn)ixos_trampoline_stub_7)(IXOS_IO_WRITE, fd, buf, (uint64_t)(*len));
        *len = 0;
    }
}

static uint64_t step_parse_u64(const char *s) {
    uint64_t acc = 0;
    if (!s) return 0;
    while (*s >= '0' && *s <= '9') {
        acc = acc * 10ULL + (uint64_t)(*s - '0');
        s++;
    }
    return acc;
}

static int step_parse_hex64(const char *s, uint64_t out[4]) {
    if (!s || strlen(s) < 64) return 0;
    for (int w = 0; w < 4; w++) {
        uint64_t acc = 0;
        for (int i = 0; i < 16; i++) {
            char c = s[w * 16 + i];
            int nib = -1;
            if (c >= '0' && c <= '9') nib = c - '0';
            else if (c >= 'a' && c <= 'f') nib = 10 + (c - 'a');
            else if (c >= 'A' && c <= 'F') nib = 10 + (c - 'A');
            if (nib < 0) return 0;
            acc = (acc << 4) | (uint64_t)nib;
        }
        out[w] = acc;
    }
    return 1;
}

static int step_parse_hex16(const char *s, uint64_t *out) {
    if (!s || strlen(s) < 16) return 0;
    uint64_t acc = 0;
    for (int i = 0; i < 16; i++) {
        char c = s[i];
        int nib = -1;
        if (c >= '0' && c <= '9') nib = c - '0';
        else if (c >= 'a' && c <= 'f') nib = 10 + (c - 'a');
        else if (c >= 'A' && c <= 'F') nib = 10 + (c - 'A');
        if (nib < 0) return 0;
        acc = (acc << 4) | (uint64_t)nib;
    }
    *out = acc;
    return 1;
}

/*
 * Exact mirror of verified `IxOS.HeapAbi.walkSlabGraph`: validates that every heap cell
 * transitively reachable from `root_word` is 8-aligned and strictly contained inside
 * `[slab_base + 704 .. slab_base + 65536)` (zero escaping pointers). When `do_seal` is true,
 * stamps every reachable cell's 32-bit `rc` word to `0x80000000` (`INT32_MIN`) so `IxCC`'s
 * Perceus `inc`/`dec`/`isUnique` perform zero writes on `PROT_READ` (`PF_R`) frozen slabs.
 */
static bool ixos_walk_ixcc_slab(uint8_t *slab_base, uint64_t root_word, bool do_seal) {
    uint64_t base = (uint64_t)(uintptr_t)slab_base;
    uint64_t stack[4096];
    uint8_t  visited[1024]; /* 8192 8-byte slots in a 64 KiB slab */
    memset(visited, 0, sizeof(visited));
    size_t sp = 0;
    stack[sp++] = root_word;

    while (sp > 0) {
        uint64_t w = stack[--sp];
        if ((w & 1ULL) != 0ULL) continue; /* immediate (Nat < 2^63 or nullary ctor) */
        if (w < base || w >= base + SLAB_BYTES) return false;
        uint64_t off = w - base;
        if ((off & 7ULL) != 0ULL || off < 640ULL || off + 8ULL > SLAB_BYTES) return false;

        uint64_t slot = off >> 3;
        if (visited[slot >> 3] & (uint8_t)(1u << (slot & 7ULL))) continue;
        visited[slot >> 3] |= (uint8_t)(1u << (slot & 7ULL));

        uint64_t hdr = *(const uint64_t *)(slab_base + off);
        uint64_t scan = hdr & 0xFFULL;
        uint64_t tag  = (hdr >> 16) & 0xFFFFULL;

        if (do_seal) {
            *(uint32_t *)(slab_base + off + 4) = 0x80000000U; /* INT32_MIN = immortalRc */
        }

        if (scan == 0xFFULL) {
            /* Boxed dynamic array cell (`IxCC.Rt.Rc.Array.ElemKind.boxed.tag = 0x7F01`). */
            if (tag != 0x7F01ULL || off + 24ULL > SLAB_BYTES) return false;
            uint64_t sz = *(const uint64_t *)(slab_base + off + 8);
            if (sz > 4096ULL || off + 24ULL + 8ULL * sz > SLAB_BYTES) return false;
            for (uint64_t j = 0; j < sz; j++) {
                if (sp >= 4096) return false;
                stack[sp++] = *(const uint64_t *)(slab_base + off + 24ULL + 8ULL * j);
            }
        } else if (tag > 0x7EFFULL) {
            /* Packed array or big-Nat leaf cell: no pointer fields when `scan == 0`. */
            if (scan != 0ULL) return false;
        } else {
            /* Standard constructor cell: `scan` fields at `+8 .. +8*scan`. */
            if (off + 8ULL * (1ULL + scan) > SLAB_BYTES) return false;
            for (uint64_t j = 0; j < scan; j++) {
                if (sp >= 4096) return false;
                stack[sp++] = *(const uint64_t *)(slab_base + off + 8ULL + 8ULL * j);
            }
        }
    }
    return true;
}

/*
 * Native `EntryKind.pure` runner for IxCC-compiled `.placed` Lean functions
 * (`f : A_1 -> ... -> A_k -> B`). Runs on this SIP's coroutine stack, invokes the compiled
 * Lean function directly on zero-copy `FROZEN` (`PF_R`) or `OWNED` (`!` FBIP in-place)
 * heap pointers, seals/validates the returned Lean heap graph, and sends the typed result
 * directly on the caller's transferred reply channel!
 */
static uint64_t ixos_pure_entry(void *region_ptr, uint64_t entry_addr,
                                uint64_t init_addr, uint64_t sip_id,
                                uint64_t stack_budget) {
    typedef int64_t (*send_fn)(uint64_t, uint64_t, uint64_t, uint64_t, const uint64_t[4]);
    typedef int64_t (*freeze_fn)(void *, const uint64_t[4]);
    typedef int64_t (*drop_fn)(uint64_t);

    send_fn   do_send   = (send_fn)ixos_trampoline_stub_3;
    freeze_fn do_freeze = (freeze_fn)ixos_trampoline_stub_5;
    drop_fn   do_drop   = (drop_fn)ixos_trampoline_stub_6;

    char meta[256];
    meta[0] = '\0';
    uint64_t raw_args[4] = {0, 0, 0, 0};
    pthread_mutex_lock(&G.sip_lock);
    if (sip_id < MAX_SIPS) {
        if (G.sips[sip_id].arg_blob) {
            snprintf(meta, sizeof(meta), "%s", G.sips[sip_id].arg_blob);
        }
        raw_args[0] = G.sips[sip_id].step_a0;
        raw_args[1] = G.sips[sip_id].step_a1;
        raw_args[2] = G.sips[sip_id].step_a2;
        raw_args[3] = G.sips[sip_id].step_a3;
    }
    pthread_mutex_unlock(&G.sip_lock);

    /* Parse metadata: "<retTypeHex64> <hasReply> <replyCid> <retOwned> <nArgs> <inOwnedHex16> <k0> <k1> <k2> <k3>" */
    uint64_t ret_type[4] = {0, 0, 0, 0};
    uint64_t has_reply = 0, reply_cid = 0, ret_owned = 0, n_args = 0, in_owned_slab = 0;
    uint64_t arg_kinds[4] = {0, 0, 0, 0};

    if (!step_parse_hex64(meta, ret_type)) return 74ULL;
    const char *p = meta + 64;
    while (*p == ' ') p++;
    has_reply = step_parse_u64(p); while (*p && *p != ' ') p++; while (*p == ' ') p++;
    reply_cid = step_parse_u64(p); while (*p && *p != ' ') p++; while (*p == ' ') p++;
    ret_owned = step_parse_u64(p); while (*p && *p != ' ') p++; while (*p == ' ') p++;
    n_args    = step_parse_u64(p); while (*p && *p != ' ') p++; while (*p == ' ') p++;
    (void)step_parse_hex16(p, &in_owned_slab); while (*p && *p != ' ') p++; while (*p == ' ') p++;
    for (int i = 0; i < 4; i++) {
        arg_kinds[i] = step_parse_u64(p);
        while (*p && *p != ' ') p++;
        while (*p == ' ') p++;
    }
    if (n_args > 4) return 74ULL;

    /* Choose heap region: reuse transferred `OWNED` slab in place for Perceus FBIP when valid! */
    uint8_t *work_region = (uint8_t *)region_ptr;
    bool reused_owned = false;
    if (in_owned_slab != 0ULL) {
        uint8_t *cand = (uint8_t *)(uintptr_t)in_owned_slab;
        uint64_t cand_limit = *(const uint64_t *)(cand + 32);
        uint64_t cand_base  = *(const uint64_t *)(cand + 40);
        if (cand_base == in_owned_slab && cand_limit == in_owned_slab + SLAB_BYTES) {
            work_region = cand;
            *(uint64_t *)(work_region + 16) = stack_budget; /* ctx - 48: stackBudget */
            reused_owned = true;
        }
    }
    if (!reused_owned) {
        if (init_addr != 0ULL) {
            uint64_t ist = ixos_call_ixcc_init(init_addr, (uint64_t)(uintptr_t)work_region,
                                               SLAB_BYTES, stack_budget);
            if (ist != 0ULL) return (ist <= 4ULL) ? (64ULL + ist) : 70ULL;
        } else {
            *(uint64_t *)(work_region + 16) = stack_budget;
        }
    }

    /* Marshal arguments for `.placed` entry: tag `.inlineWord` as `2*n+1`, pass pointers raw! */
    uint64_t call_args[4] = {0, 0, 0, 0};
    for (uint64_t i = 0; i < n_args; i++) {
        if (arg_kinds[i] == 0ULL) {
            if (raw_args[i] >= (1ULL << 63)) return 67ULL; /* natOverflow */
            call_args[i] = (raw_args[i] << 1) | 1ULL;
        } else {
            call_args[i] = raw_args[i];
        }
    }

    uint64_t raw_word = 0;
    uint64_t st = ixos_call_ixcc_pure(entry_addr, (uint64_t)(uintptr_t)work_region,
                                      call_args, &raw_word);
    if (st != 0ULL) return (st <= 4ULL) ? (64ULL + st) : 70ULL;

    if (has_reply) {
        if ((raw_word & 1ULL) != 0ULL) {
            /* Immediate Nat / nullary constructor: send zero-copy word directly! */
            int64_t rc = do_send(reply_cid, IXOS_MSG_INLINE_WORD, raw_word >> 1, 0, ret_type);
            if (rc != 0) return 75ULL;
        } else {
            /* Heap pointer inside `work_region`: validate containment, then freeze or transfer! */
            uint64_t base_u64 = (uint64_t)(uintptr_t)work_region;
            if (raw_word < base_u64 || raw_word >= base_u64 + SLAB_BYTES) return 73ULL;
            uint64_t off = raw_word - base_u64;
            if (ret_owned) {
                if (!ixos_walk_ixcc_slab(work_region, raw_word, false)) return 73ULL;
                int64_t rc = do_send(reply_cid, IXOS_MSG_OWNED, base_u64, off, ret_type);
                if (rc != 0) return 75ULL;
            } else {
                if (!ixos_walk_ixcc_slab(work_region, raw_word, true)) return 73ULL;
                int64_t aid = do_freeze(work_region, ret_type);
                if (aid < 0) return 76ULL;
                int64_t rc = do_send(reply_cid, IXOS_MSG_FROZEN, (uint64_t)aid, off, ret_type);
                (void)do_drop((uint64_t)aid);
                if (rc != 0) return 75ULL;
            }
        }
    }
    return 0ULL;
}

static uint64_t ixos_step_machine_entry(void *region_ptr, uint64_t entry_addr,
                                        uint64_t init_addr, uint64_t sip_id,
                                        uint64_t stack_budget) {
    typedef void     (*yield_fn)(void);
    typedef void    *(*alloc_fn)(uint64_t);
    typedef int64_t  (*free_fn)(void *);
    typedef int64_t  (*send_fn)(uint64_t, uint64_t, uint64_t, uint64_t, const uint64_t[4]);
    typedef int64_t  (*recv_fn)(uint64_t, uint64_t, struct ixos_msg *);
    typedef int64_t  (*freeze_fn)(void *, const uint64_t[4]);
    typedef int64_t  (*drop_fn)(uint64_t);
    typedef int64_t  (*io_fn)(uint64_t, uint64_t, const void *, uint64_t);
    typedef int64_t  (*lookup_fn)(const uint64_t[4]);
    typedef int64_t  (*spawn_fn)(uint64_t, const uint64_t[4], uint64_t, uint64_t, uint64_t);
    typedef int64_t  (*kill_fn)(uint64_t);
    typedef int64_t  (*load_fn)(const void *, uint64_t);

    yield_fn  do_yield  = (yield_fn)ixos_trampoline_stub_0;
    alloc_fn  do_alloc  = (alloc_fn)ixos_trampoline_stub_1;
    free_fn   do_free   = (free_fn)ixos_trampoline_stub_2;
    send_fn   do_send   = (send_fn)ixos_trampoline_stub_3;
    recv_fn   do_recv   = (recv_fn)ixos_trampoline_stub_4;
    freeze_fn do_freeze = (freeze_fn)ixos_trampoline_stub_5;
    drop_fn   do_drop   = (drop_fn)ixos_trampoline_stub_6;
    io_fn     do_io     = (io_fn)ixos_trampoline_stub_7;
    lookup_fn do_lookup = (lookup_fn)ixos_trampoline_stub_9;
    spawn_fn  do_spawn  = (spawn_fn)ixos_trampoline_stub_10;
    kill_fn   do_kill   = (kill_fn)ixos_trampoline_stub_11;
    load_fn   do_load   = (load_fn)ixos_trampoline_stub_12;

    uint64_t region_base = (uint64_t)(uintptr_t)region_ptr;

    /* Copy newline-delimited argument list + channel metadata onto this SIP's coroutine stack. */
    char arg_storage[512];
    const char *argv_ptrs[16];
    uint64_t argc = 0;
    uint64_t chan0 = 0, chan1 = 0, account = 0;
    arg_storage[0] = '\0';
    pthread_mutex_lock(&G.sip_lock);
    if (sip_id < MAX_SIPS) {
        const char *blob = G.sips[sip_id].arg_blob;
        if (blob && blob[0] != '\0') {
            snprintf(arg_storage, sizeof(arg_storage), "%s", blob);
        }
        chan0 = G.sips[sip_id].step_a0;
        chan1 = G.sips[sip_id].step_a1;
        account = G.sips[sip_id].step_a2;
    }
    pthread_mutex_unlock(&G.sip_lock);

    if (arg_storage[0] != '\0') {
        char *p = arg_storage;
        while (*p != '\0' && argc < 16) {
            argv_ptrs[argc++] = p;
            while (*p != '\0' && *p != '\n') p++;
            if (*p == '\n') *p++ = '\0';
        }
    }

    /* Optional channel typeAddr digests parsed from argv[0] / argv[1] when 64-hex. */
    uint64_t chan0_type[4] = {0, 0, 0, 0};
    uint64_t chan1_type[4] = {0, 0, 0, 0};
    if (argc >= 1) (void)step_parse_hex64(argv_ptrs[0], chan0_type);
    if (argc >= 2) (void)step_parse_hex64(argv_ptrs[1], chan1_type);

    uint64_t cur_arg = 0;
    uint64_t cur_pos = 0;
    uint64_t state = 0;
    uint64_t event = argc;
    uint64_t steps = 0;

    /* Zero-copy IPC & control scratchpad owned by this SIP. */
    uint8_t *tx_slab = NULL;
    size_t   tx_len  = 0;
    uint64_t rx_ptr  = 0;
    uint64_t rx_kind = 0;
    uint64_t rx_handle = 0;
    size_t   rx_pos  = 0;
    uint64_t last_ptr = 0;

    char out_buf[256], err_buf[256];
    size_t out_len = 0, err_len = 0;
    uint64_t exit_code = 0;

    for (;;) {
        *((uint64_t *)(uintptr_t)(region_base + 16)) = stack_budget;
        if (init_addr != 0) {
            uint64_t ist = ixos_call_ixcc_init(init_addr, region_base, SLAB_BYTES, stack_budget);
            if (ist != 0) { exit_code = (ist <= 4) ? (64ULL + ist) : 70ULL; break; }
        }

        uint64_t raw_word = 0;
        uint64_t st = ixos_call_ixcc_step(entry_addr, region_base, state, event, &raw_word);
        if (st != 0) { exit_code = (st <= 4) ? (64ULL + st) : 70ULL; break; }
        if ((raw_word & 1ULL) == 0ULL) { exit_code = 71ULL; break; }

        uint64_t w = raw_word >> 1;
        state = w >> 11;
        uint64_t req = w & 2047ULL;
        uint64_t kind = req & 7ULL;
        uint64_t payload = req >> 3;

        if (kind == 0ULL) { /* arg */
            if (payload != 0ULL) { exit_code = 72ULL; break; }
            if (cur_arg >= argc) {
                event = 257ULL;
            } else {
                uint8_t ch = (uint8_t)argv_ptrs[cur_arg][cur_pos];
                if (ch == 0) {
                    cur_arg++; cur_pos = 0; event = 256ULL;
                } else {
                    cur_pos++; event = (uint64_t)ch;
                }
            }
        } else if (kind == 1ULL) { /* write stdout */
            out_buf[out_len++] = (char)(payload & 0xFFULL);
            if (out_len >= sizeof(out_buf) || payload == '\n') step_flush_buf(1, out_buf, &out_len);
            event = 0ULL;
        } else if (kind == 2ULL) { /* write stderr */
            err_buf[err_len++] = (char)(payload & 0xFFULL);
            if (err_len >= sizeof(err_buf) || payload == '\n') step_flush_buf(2, err_buf, &err_len);
            event = 0ULL;
        } else if (kind == 3ULL) { /* exit */
            exit_code = payload & 0xFFULL;
            break;
        } else if (kind == 4ULL && payload == 0ULL) { /* read stdin byte */
            uint8_t ch = 0;
            for (;;) {
                int64_t rn = do_io(IXOS_IO_READ, 0, &ch, 1);
                if (rn == -EAGAIN) { do_yield(); continue; }
                event = (rn == 1) ? (uint64_t)ch : 256ULL;
                break;
            }
        } else if (kind == 5ULL && payload == 0ULL) { /* cooperative yield */
            do_yield();
            event = 0ULL;
        } else if (kind == 7ULL) { /* bufPut(byte): append to 64 KiB staging slab */
            if (!tx_slab) {
                tx_slab = (uint8_t *)do_alloc(4);
                tx_len = 0;
                if (tx_slab) last_ptr = (uint64_t)(uintptr_t)tx_slab;
            }
            if (tx_slab && tx_len + 1 < SLAB_BYTES) {
                tx_slab[tx_len++] = (uint8_t)(payload & 0xFFULL);
                tx_slab[tx_len] = 0;
                event = 0ULL;
            } else {
                event = 1ULL;
            }
        } else if (kind == 6ULL) { /* rtOp(op): zero-copy IPC / lookup / spawn / load / kill */
            if (payload == 0ULL || payload == 10ULL) { /* sendFrozen on chan0 / chan1 */
                uint64_t ch = (payload == 10ULL) ? chan1 : chan0;
                const uint64_t *ta = (payload == 10ULL) ? chan1_type : chan0_type;
                if (!tx_slab) { tx_slab = (uint8_t *)do_alloc(4); tx_len = 0; }
                if (!tx_slab) {
                    event = 1ULL;
                } else {
                    last_ptr = (uint64_t)(uintptr_t)tx_slab;
                    int64_t aid = do_freeze(tx_slab, ta);
                    if (aid < 0) {
                        event = 1ULL;
                    } else {
                        int64_t rc = do_send(ch, IXOS_MSG_FROZEN, (uint64_t)aid, 0, ta);
                        (void)do_drop((uint64_t)aid);
                        tx_slab = NULL;
                        tx_len = 0;
                        event = (rc == 0) ? 0ULL : 1ULL;
                    }
                }
            } else if (payload == 1ULL || payload == 11ULL) { /* sendOwned on chan0 / chan1 */
                uint64_t ch = (payload == 11ULL) ? chan1 : chan0;
                const uint64_t *ta = (payload == 11ULL) ? chan1_type : chan0_type;
                if (!tx_slab) { tx_slab = (uint8_t *)do_alloc(4); tx_len = 0; }
                if (!tx_slab) {
                    event = 1ULL;
                } else {
                    last_ptr = (uint64_t)(uintptr_t)tx_slab;
                    int64_t rc = do_send(ch, IXOS_MSG_OWNED, (uint64_t)(uintptr_t)tx_slab, 0, ta);
                    if (rc == 0) { tx_slab = NULL; tx_len = 0; event = 0ULL; }
                    else { event = 1ULL; }
                }
            } else if (payload == 2ULL || payload == 12ULL) { /* recv on chan0 / chan1 */
                uint64_t ch = (payload == 12ULL) ? chan1 : chan0;
                struct ixos_msg m = {0, 0, 0};
                int64_t rc = do_recv(ch, 4, &m);
                if (rc == 0) {
                    rx_kind = m.kind;
                    rx_ptr = m.value;
                    rx_handle = m.handle;
                    rx_pos = 0;
                    last_ptr = m.value;
                    event = m.kind + 1ULL;
                } else {
                    rx_kind = 0;
                    rx_ptr = 0;
                    rx_handle = 0;
                    rx_pos = 0;
                    last_ptr = 0;
                    event = 0ULL;
                }
            } else if (payload == 3ULL) { /* recvByte from zero-copy rx_ptr */
                if (!rx_ptr || rx_pos >= SLAB_BYTES) {
                    event = 256ULL;
                } else {
                    uint8_t b = ((const uint8_t *)(uintptr_t)rx_ptr)[rx_pos];
                    if (b == 0) { event = 256ULL; }
                    else { rx_pos++; event = (uint64_t)b; }
                }
            } else if (payload == 4ULL) { /* dropRx */
                if (rx_ptr != 0) {
                    if (rx_kind == IXOS_MSG_FROZEN) (void)do_drop(rx_handle);
                    else if (rx_kind == IXOS_MSG_OWNED) (void)do_free((void *)(uintptr_t)rx_ptr);
                    rx_ptr = 0; rx_kind = 0; rx_handle = 0; rx_pos = 0;
                }
                event = 0ULL;
            } else if (payload == 5ULL) { /* lookupBuf (64-hex targetAddr in tx_slab) */
                uint64_t ta[4];
                if (tx_slab && step_parse_hex64((const char *)tx_slab, ta)) {
                    int64_t cid = do_lookup(ta);
                    event = (cid >= 0) ? (uint64_t)(cid + 1) : 0ULL;
                } else {
                    event = 0ULL;
                }
                tx_len = 0;
                if (tx_slab) tx_slab[0] = 0;
            } else if (payload == 6ULL) { /* spawnBuf ("<64-hex>[ <args...>]") */
                uint64_t ta[4];
                if (tx_slab && step_parse_hex64((const char *)tx_slab, ta)) {
                    const char *rest = (const char *)tx_slab + 64;
                    while (*rest == ' ' || *rest == '\t' || *rest == '\n') rest++;
                    uint64_t a0 = 0;
                    if (*rest != '\0') {
                        /* Convert space-delimited args to newline-delimited argBlob for .monadicStep! */
                        char *dup = strdup(rest);
                        for (char *q = dup; *q; q++) {
                            if (*q == ' ') *q = '\n';
                        }
                        a0 = step_parse_u64(rest);
                        pthread_mutex_lock(&G.sip_lock);
                        if (sip_id < MAX_SIPS) {
                            if (G.sips[sip_id].pending_spawn_blob) free(G.sips[sip_id].pending_spawn_blob);
                            G.sips[sip_id].pending_spawn_blob = dup;
                        } else {
                            free(dup);
                        }
                        pthread_mutex_unlock(&G.sip_lock);
                    }
                    int64_t child = do_spawn(account, ta, a0, 0, 0);
                    event = (child >= 0) ? (uint64_t)(child + 1) : 0ULL;
                } else {
                    event = 0ULL;
                }
                tx_len = 0;
                if (tx_slab) tx_slab[0] = 0;
            } else if (payload == 7ULL) { /* killBuf */
                if (tx_slab && tx_len > 0) {
                    uint64_t sid = step_parse_u64((const char *)tx_slab);
                    event = (do_kill(sid) == 0) ? 0ULL : 1ULL;
                } else {
                    event = 1ULL;
                }
                tx_len = 0;
                if (tx_slab) tx_slab[0] = 0;
            } else if (payload == 8ULL) { /* loadBuf */
                if (tx_slab && tx_len > 0) {
                    int64_t cid = do_load(tx_slab, tx_len);
                    event = (cid >= 0) ? (uint64_t)(cid + 1) : 0ULL;
                } else {
                    event = 0ULL;
                }
                tx_len = 0;
                if (tx_slab) tx_slab[0] = 0;
            } else if (payload == 9ULL) { /* printPtr: format 64-bit zero-copy pointer into stdout */
                uint64_t pval = rx_ptr ? rx_ptr : (tx_slab ? (uint64_t)(uintptr_t)tx_slab : last_ptr);
                char hbuf[24];
                int hlen = snprintf(hbuf, sizeof(hbuf), "0x%016llx", (unsigned long long)pval);
                for (int i = 0; i < hlen; i++) {
                    out_buf[out_len++] = hbuf[i];
                    if (out_len >= sizeof(out_buf)) step_flush_buf(1, out_buf, &out_len);
                }
                event = 0ULL;
            } else {
                exit_code = 72ULL;
                break;
            }
        } else {
            exit_code = 72ULL;
            break;
        }

        if ((++steps & 63ULL) == 0ULL) {
            do_yield();
        }
    }

    /* Cleanly reclaim any scratchpad slab / rx arena before exit. */
    if (tx_slab) (void)do_free(tx_slab);
    if (rx_ptr != 0) {
        if (rx_kind == IXOS_MSG_FROZEN) (void)do_drop(rx_handle);
        else if (rx_kind == IXOS_MSG_OWNED) (void)do_free((void *)(uintptr_t)rx_ptr);
    }
    step_flush_buf(1, out_buf, &out_len);
    step_flush_buf(2, err_buf, &err_len);
    return exit_code;
}

LEAN_EXPORT lean_obj_res ixos_tender_prepare_sip(uint64_t sip_id, uint64_t entry_addr,
                                                 uint64_t init_addr, uint64_t region_base,
                                                 uint64_t stack_size,
                                                 uint64_t a0, uint64_t a1, uint64_t a2,
                                                 uint64_t a3, uint64_t a4,
                                                 uint64_t entry_kind,
                                                 b_lean_obj_arg arg_blob_obj) {
    if (sip_id >= MAX_SIPS) return lean_io_result_mk_ok(lean_box_uint64(0));
    size_t ssz = align_up_sz((size_t)(stack_size < 16384 ? 16384 : stack_size), 4096);
    size_t total = ssz + 4096; /* bottom 4 KiB PROT_NONE guard page */
    uint8_t *mem = (uint8_t *)mmap(NULL, total, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) return lean_io_result_mk_ok(lean_box_uint64(0));
    (void)mprotect(mem, 4096, PROT_NONE);

    /* Initialize IxCC.Rt.Layout ctx block at `region_base + 64`. */
    uint64_t stack_budget = (ssz > 16384) ? (uint64_t)(ssz - 16384) : 8192ULL;
    if (region_base != 0) {
        uint64_t *ctx = (uint64_t *)(uintptr_t)(region_base + 64);
        ctx[-6] = stack_budget;          /* ctx - 48: stackBudget */
        ctx[-5] = region_base + 640;     /* ctx - 40: bump */
        ctx[-4] = region_base + SLAB_BYTES; /* ctx - 32: limit */
        ctx[-3] = region_base;           /* ctx - 24: regionBase */
        ctx[-2] = 10000;                 /* ctx - 16: fuelRemaining */
    }

    const char *blob_cstr = lean_string_cstr(arg_blob_obj);
    char *blob_dup = (blob_cstr && blob_cstr[0] != '\0') ? strdup(blob_cstr) : NULL;

    /* Build initial 128-byte SipFrame at top of coroutine stack. */
    uint8_t *stack_top = mem + total;
    SipFrame *f = (SipFrame *)(stack_top - sizeof(SipFrame));
    memset(f, 0, sizeof(SipFrame));
    if (entry_kind == 2ULL) {
        /* `.monadicStep`: run IxCC StepMachine loop on this SIP's coroutine stack! */
        f->rdi = region_base;
        f->rsi = entry_addr;
        f->rdx = init_addr;
        f->rcx = sip_id;
        f->r8  = stack_budget;
        f->r9  = 0;
        f->r12 = (uint64_t)(uintptr_t)ixos_step_machine_entry;
        f->r13 = 0; /* runner invokes cx_init before every step call */
    } else if (entry_kind == 1ULL) {
        /* `.pure`: run IxCC `.placed` function with zero-copy FROZEN / OWNED FBIP boundary! */
        f->rdi = region_base;
        f->rsi = entry_addr;
        f->rdx = init_addr;
        f->rcx = sip_id;
        f->r8  = stack_budget;
        f->r9  = 0;
        f->r12 = (uint64_t)(uintptr_t)ixos_pure_entry;
        f->r13 = 0; /* runner invokes cx_init or reuses transferred OWNED slab in place */
    } else {
        f->rdi = region_base;
        f->rsi = a0;
        f->rdx = a1;
        f->rcx = a2;
        f->r8  = a3;
        f->r9  = a4;
        f->r12 = entry_addr;
        f->r13 = init_addr;
    }
    f->r14 = region_base;
    f->r15 = region_base + 64;
    f->stub_or_ret = 0;
    f->ret_rip = (uint64_t)(uintptr_t)ixos_sip_bootstrap_trampoline;

    pthread_mutex_lock(&G.sip_lock);
    SipExecSlot *slot = &G.sips[sip_id];
    if (slot->arg_blob) free(slot->arg_blob);
    slot->active = true;
    slot->pending_recv = false;
    slot->saved_rsp = (uint64_t)(uintptr_t)f;
    slot->stack_mmap = mem;
    slot->stack_mmap_len = total;
    slot->arg_blob = blob_dup;
    slot->step_a0 = a0;
    slot->step_a1 = a1;
    slot->step_a2 = a2;
    slot->step_a3 = a3;
    pthread_mutex_unlock(&G.sip_lock);

    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)(uintptr_t)(mem + 4096)));
}

LEAN_EXPORT lean_obj_res ixos_tender_destroy_sip(uint64_t sip_id) {
    if (sip_id < MAX_SIPS) {
        pthread_mutex_lock(&G.sip_lock);
        G.sips[sip_id].active = false;
        G.sips[sip_id].pending_recv = false;
        pthread_mutex_unlock(&G.sip_lock);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixos_tender_blake3(b_lean_obj_arg ba) {
    uint8_t out[32];
    ixos_blake3_256(lean_sarray_cptr(ba), lean_sarray_size(ba), out);
    uint64_t w[4];
    memcpy(w, out, 32);
    /* Return nested pair (w0, (w1, (w2, w3))) */
    lean_object *p3 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p3, 0, lean_box_uint64(w[2]));
    lean_ctor_set(p3, 1, lean_box_uint64(w[3]));
    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, lean_box_uint64(w[1]));
    lean_ctor_set(p2, 1, p3);
    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint64(w[0]));
    lean_ctor_set(p1, 1, p2);
    return lean_io_result_mk_ok(p1);
}

LEAN_EXPORT lean_obj_res ixos_tender_stop(lean_obj_arg u) {
    (void)u;
    pthread_mutex_lock(&G.mbox_lock);
    G.shutting_down = true;
    G.q_head = G.q_tail = NULL;
    for (int i = 0; i < MAX_RPC_SLOTS; i++) {
        if (G.slots[i].in_use && !G.slots[i].done) {
            G.slots[i].resp_status = -1;
            G.slots[i].done = true;
            pthread_cond_signal(&G.slots[i].reply_cv);
        }
    }
    G.runnable_epoch++;
    pthread_cond_broadcast(&G.runnable_cv);
    pthread_mutex_unlock(&G.mbox_lock);

    if (G.listen_fd >= 0) {
        shutdown(G.listen_fd, SHUT_RDWR);
        close(G.listen_fd);
        G.listen_fd = -1;
    }
    for (uint64_t i = 0; i < G.num_cores; i++) {
        pthread_join(G.workers[i].thread, NULL);
    }
    pthread_join(G.ctl_thread, NULL);

    /* Reclaim any stacks from SIPs terminated externally while parked/runnable. */
    for (int i = 0; i < MAX_SIPS; i++) {
        if (G.sips[i].stack_mmap) {
            munmap(G.sips[i].stack_mmap, G.sips[i].stack_mmap_len);
            G.sips[i].stack_mmap = NULL;
            G.sips[i].stack_mmap_len = 0;
        }
        if (G.sips[i].arg_blob) {
            free(G.sips[i].arg_blob);
            G.sips[i].arg_blob = NULL;
        }
        if (G.sips[i].pending_spawn_blob) {
            free(G.sips[i].pending_spawn_blob);
            G.sips[i].pending_spawn_blob = NULL;
        }
    }
    if (G.socket_path[0] != '\0') unlink(G.socket_path);
    return lean_io_result_mk_ok(lean_box(0));
}

/* ========================= ixosctl Unix Socket Client ========================= */

LEAN_EXPORT lean_obj_res ixos_ctl_send(b_lean_obj_arg sock_path_obj, b_lean_obj_arg line_obj) {
    const char *spath = lean_string_cstr(sock_path_obj);
    const char *line = lean_string_cstr(line_obj);
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return lean_io_result_mk_ok(lean_mk_string("ERR socket() failed"));
    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    snprintf(addr.sun_path, sizeof(addr.sun_path), "%s", spath);
    if (connect(fd, (struct sockaddr *)&addr, sizeof(addr)) != 0) {
        close(fd);
        return lean_io_result_mk_ok(lean_mk_string("ERR connect() failed (is ixosd running?)"));
    }
    size_t len = strlen(line);
    (void)write(fd, line, len);
    (void)write(fd, "\n", 1);
    shutdown(fd, SHUT_WR);

    char resp[16384];
    size_t total = 0;
    while (total < sizeof(resp) - 1) {
        ssize_t n = read(fd, resp + total, sizeof(resp) - 1 - total);
        if (n <= 0) break;
        total += (size_t)n;
    }
    while (total > 0 && (resp[total - 1] == '\n' || resp[total - 1] == '\r')) total--;
    resp[total] = '\0';
    close(fd);
    return lean_io_result_mk_ok(lean_mk_string(resp));
}

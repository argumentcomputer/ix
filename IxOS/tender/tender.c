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
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/openat2.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/un.h>
#include <time.h>
#include <unistd.h>

#ifndef IXOS_TENDER_NO_LEAN
#include <lean/lean.h>
#endif
#include "ixos_abi.h"
#include "ixos_net_abi.h"
#include "ixos_gpu_abi.h"
#include "ixos_gpu_hw.h"
#include "tender_core.h"

_Static_assert(IXOS_GPU_MMAP_PROT_READ == PROT_READ &&
               IXOS_GPU_MMAP_PROT_WRITE == PROT_WRITE,
               "ixos_gpu_hw.h prot constants must match Linux PROT_READ/PROT_WRITE");

#ifndef IXOS_TENDER_NO_LEAN
/* From blake3_mini.c */
extern void ixos_blake3_256(const uint8_t *input, size_t len, uint8_t out[32]);
#endif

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
extern void ixos_trampoline_stub_15(void);
extern void ixos_trampoline_stub_16(void);
extern void ixos_sip_bootstrap_trampoline(void);
extern uint64_t ixos_call_ixcc_init(uint64_t fn, uint64_t region, uint64_t size, uint64_t budget);
extern uint64_t ixos_call_ixcc_step(uint64_t fn, uint64_t region, uint64_t state, uint64_t event,
                                    uint64_t *out_word);
extern uint64_t ixos_call_ixcc_pure(uint64_t fn, uint64_t region, const uint64_t args[4],
                                    uint64_t *out_word);

#define CODE_WINDOW_BYTES (2ULL * 1024ULL * 1024ULL * 1024ULL) /* 2 GiB */
#define SLAB_BYTES        IXOS_SLAB_BYTES
#define MAX_SIPS          4096
#define MAX_CORES         256
#define MAX_RPC_SLOTS     512
#define MAX_NET_SOCKS     64
#define MAX_GPU_MMAPS     16

/* Exact layout matching `trampoline.S`! (384 bytes: 14 GPRs + 16 XMMs + stub_or_ret + ret_rip) */
typedef struct {
    uint64_t rdi, rsi, rdx, rcx, r8, r9, r10, r11;
    uint64_t rbx, rbp, r12, r13, r14, r15;
    uint64_t xmm[32];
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

#ifdef IXOS_NOLIBC
/* Variant-II %fs:16 TCB slot (no glibc TLS / GOTTPOFF in zero-libc static build). */
typedef WorkerCtx *ixos_worker_slot_alias_t __attribute__((__may_alias__));
#define ixos_tls_worker (*(ixos_worker_slot_alias_t *)ixos_nolibc_worker_slot_ptr())
#else
/* Worker-private TLS pointer (initial-exec model matching GOTTPOFF in `trampoline.S`). */
__thread WorkerCtx *ixos_tls_worker __attribute__((tls_model("initial-exec"))) = NULL;
#endif

typedef struct {
    bool     active;
    bool     is_ixcc;
    bool     pending_recv;
    bool     pending_recv_any;
    bool     fuel_debt_pending;
    uint64_t entry_kind;
    uint64_t region_base;
    uint64_t saved_rsp;
    void    *stack_mmap;     /* includes 4 KiB bottom guard page */
    size_t   stack_mmap_len;
    char    *arg_blob;       /* optional NUL/newline-delimited args / channel types for .monadicStep */
    char    *pending_spawn_blob; /* optional argBlob passed by .monadicStep spawnBuf */
    uint64_t pending_spawn_cap_mask; /* optional capMask passed by .actor spawnTypedCaps (tag 27) */
    uint8_t *code_stage_buf; /* incremental O(1)-slab staging buffer for tag 24 (stageCodeChunk) */
    size_t   code_stage_len;
    size_t   code_stage_cap;
    uint64_t step_a0;        /* chan0 / pure arg0 */
    uint64_t step_a1;        /* chan1 / pure arg1 */
    uint64_t step_a2;        /* accountId / pure arg2 */
    uint64_t step_a3;        /* pure arg3 */
    uint64_t recv_chan;
    uint64_t recv_cls;
    uint64_t recv_out_ptr;
    uint64_t recv_any_cids[64];
    uint64_t recv_any_ncids;
    uint64_t recv_any_cls;
    uint64_t recv_any_out_cid;
    uint64_t recv_any_out_msg;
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
    uint64_t       *slab_rw_owner; /* per-slab atomic SipId owner (UINT64_MAX = none) */
    uint64_t        num_slabs;
    uint64_t        num_cores;
    uint64_t        fuel_quantum;
    char            socket_path[256];
    char            store_dir[256];
    int             mount_root_fd;
    bool            mount_ro;
    uint64_t        fs_holder_sip;
    uint64_t        fs_tmp_seq;
    bool            net_enabled;
    bool            net_allow_external;
    uint64_t        net_port_min;
    uint64_t        net_port_max;
    uint64_t        net_holder_sip; /* atomic SipId (UINT64_MAX = none) */
    pthread_mutex_t net_mu;
    pthread_cond_t  net_waiters_cv;
    uint64_t        net_waiters;
    int             net_fds[MAX_NET_SOCKS];
    int             net_epfd;
    int                      gpu_dev_fd;
    struct ixos_gpu_dev_info gpu_info;
    uint64_t                 gpu_holder_sip; /* atomic SipId (UINT64_MAX = none) */
    pthread_mutex_t          gpu_mmap_lock;
    struct {
        void  *addr;
        size_t len;
        int    in_use;
    } gpu_mmaps[MAX_GPU_MMAPS];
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

static bool slab_idx_of_base(uint64_t base, uint64_t *out_idx) {
    if (!G.slab_pool || !G.slab_rw_owner || G.num_slabs == 0ULL) return false;
    uint64_t pool_lo = (uint64_t)(uintptr_t)G.slab_pool;
    uint64_t pool_hi = pool_lo + G.num_slabs * SLAB_BYTES;
    if (base < pool_lo || base >= pool_hi) return false;
    uint64_t delta = base - pool_lo;
    if ((delta & (SLAB_BYTES - 1ULL)) != 0ULL) return false;
    *out_idx = delta / SLAB_BYTES;
    return true;
}

static void slab_owner_set_base(uint64_t base, uint64_t sip_id) {
    uint64_t idx = 0ULL;
    if (sip_id != UINT64_MAX && slab_idx_of_base(base, &idx)) {
        __atomic_store_n(&G.slab_rw_owner[idx], sip_id, __ATOMIC_RELEASE);
    }
}

static void slab_owner_clear_if(uint64_t base, uint64_t expected_sip_id) {
    uint64_t idx = 0ULL;
    if (slab_idx_of_base(base, &idx)) {
        uint64_t exp = expected_sip_id;
        (void)__atomic_compare_exchange_n(&G.slab_rw_owner[idx], &exp, UINT64_MAX,
                                          false, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED);
    }
}

static void slab_owner_transfer_if(uint64_t base, uint64_t from_sip, uint64_t to_sip) {
    uint64_t idx = 0ULL;
    if (to_sip != UINT64_MAX && slab_idx_of_base(base, &idx)) {
        uint64_t exp = from_sip;
        (void)__atomic_compare_exchange_n(&G.slab_rw_owner[idx], &exp, to_sip,
                                          false, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED);
    }
}

static void slab_owner_clear_all_for_sip(uint64_t sip_id) {
    if (!G.slab_rw_owner || sip_id == UINT64_MAX) return;
    for (uint64_t i = 0; i < G.num_slabs; i++) {
        uint64_t exp = sip_id;
        (void)__atomic_compare_exchange_n(&G.slab_rw_owner[i], &exp, UINT64_MAX,
                                          false, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED);
    }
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

/* ---------- Stage 1 Capability-Confined Linux Host-FS Backend (`openat2`) ---------- */

static int sys_openat2(int dirfd, const char *path, struct open_how *how) {
    return (int)syscall(SYS_openat2, dirfd, path, how, sizeof(*how));
}

/* Fail-closed relative path check (defense-in-depth on top of kernel `RESOLVE_BENEATH`). */
static bool fs_validate_relpath(const char *raw, char out[512]) {
    if (!raw) return false;
    if (raw[0] == '\0' || (raw[0] == '.' && raw[1] == '\0')) {
        out[0] = '.'; out[1] = '\0';
        return true;
    }
    if (raw[0] == '/') return false;
    size_t len = 0;
    size_t comp_start = 0;
    while (raw[len] != '\0') {
        unsigned char c = (unsigned char)raw[len];
        if (len >= 510 || c < 0x20 || c == '\\') return false;
        if (c == '/') {
            size_t clen = len - comp_start;
            if (clen == 0) return false; /* no '//' or trailing '/' */
            if (clen == 2 && raw[comp_start] == '.' && raw[comp_start + 1] == '.') return false;
            if (clen == 1 && raw[comp_start] == '.') return false;
            comp_start = len + 1;
        }
        out[len] = (char)c;
        len++;
    }
    size_t last_len = len - comp_start;
    if (last_len == 0) return false;
    if (last_len == 2 && raw[comp_start] == '.' && raw[comp_start + 1] == '.') return false;
    if (last_len == 1 && raw[comp_start] == '.') return false;
    out[len] = '\0';
    return true;
}

/* Open parent directory of `rel` strictly beneath `G.mount_root_fd` via `openat2` and write
 * the final path component into `leaf`. Rejects `"."` as target leaf. */
static int fs_open_parent_beneath(const char *rel, int *out_pfd, char leaf[256]) {
    if (strcmp(rel, ".") == 0) return -EINVAL;
    const char *slash = strrchr(rel, '/');
    const char *lptr = slash ? (slash + 1) : rel;
    size_t llen = strlen(lptr);
    if (llen == 0 || llen >= 256 || strcmp(lptr, ".") == 0 || strcmp(lptr, "..") == 0)
        return -EINVAL;
    memcpy(leaf, lptr, llen + 1);

    char parent[512];
    if (!slash) {
        parent[0] = '.'; parent[1] = '\0';
    } else {
        size_t plen = (size_t)(slash - rel);
        if (plen == 0 || plen >= sizeof(parent)) return -EINVAL;
        memcpy(parent, rel, plen);
        parent[plen] = '\0';
    }
    struct open_how how;
    memset(&how, 0, sizeof(how));
    how.flags   = O_RDONLY | O_DIRECTORY | O_CLOEXEC;
    how.resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS;
    int pfd = sys_openat2(G.mount_root_fd, parent, &how);
    if (pfd < 0) return -errno;
    *out_pfd = pfd;
    return 0;
}

typedef struct {
    char     kind;
    uint64_t size;
    char     name[256];
} FsDirEntry;

static int fs_dir_entry_cmp(const void *a, const void *b) {
    const FsDirEntry *ea = (const FsDirEntry *)a;
    const FsDirEntry *eb = (const FsDirEntry *)b;
    return strcmp(ea->name, eb->name);
}

static int64_t handle_sip_fs_io(uint64_t sip_id, uint64_t op,
                                uint64_t a1, uint64_t a2, uint64_t a3) {
    /* Monitor-enforced capability gate: ONLY the unique `fsMountHolder` SIP may touch `--mount`! */
    uint64_t holder = __atomic_load_n(&G.fs_holder_sip, __ATOMIC_ACQUIRE);
    if (holder == UINT64_MAX || holder != sip_id || G.mount_root_fd < 0) {
        return -EPERM;
    }

    if (op == IXOS_IO_FS_STAT) {
        const char *raw = (const char *)(uintptr_t)a1;
        struct ixos_fs_stat *out = (struct ixos_fs_stat *)(uintptr_t)a2;
        if (!raw || !out) return -EINVAL;
        char rel[512];
        if (!fs_validate_relpath(raw, rel)) return -EINVAL;
        struct open_how how;
        memset(&how, 0, sizeof(how));
        how.flags   = O_PATH | O_CLOEXEC;
        how.resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS;
        int fd = sys_openat2(G.mount_root_fd, rel, &how);
        if (fd < 0) return -errno;
        struct stat st;
        int rc = fstatat(fd, "", &st, AT_EMPTY_PATH);
        int e = errno;
        close(fd);
        if (rc < 0) return -e;
        out->size = S_ISREG(st.st_mode) ? (uint64_t)st.st_size : 0ULL;
        out->kind = S_ISDIR(st.st_mode) ? IXOS_FS_KIND_DIR :
                    (S_ISREG(st.st_mode) ? IXOS_FS_KIND_FILE : 0ULL);
        out->mtime_ns = (uint64_t)st.st_mtim.tv_sec * 1000000000ULL +
                        (uint64_t)st.st_mtim.tv_nsec;
        out->mode = (uint64_t)(st.st_mode & 07777u);
        return 0;
    } else if (op == IXOS_IO_FS_READ) {
        const struct ixos_fs_io_req *req = (const struct ixos_fs_io_req *)(uintptr_t)a1;
        uint8_t *dst = (uint8_t *)(uintptr_t)a2;
        uint64_t max_len = a3;
        if (!req || !req->path || (!dst && max_len > 0)) return -EINVAL;
        char rel[512];
        if (!fs_validate_relpath(req->path, rel) || strcmp(rel, ".") == 0) return -EINVAL;
        uint64_t want = req->len < max_len ? req->len : max_len;
        if (want > SLAB_BYTES) want = SLAB_BYTES;
        if (req->offset > (uint64_t)INT64_MAX - want) return -EINVAL;
        struct open_how how;
        memset(&how, 0, sizeof(how));
        how.flags   = O_RDONLY | O_CLOEXEC;
        how.resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS;
        int fd = sys_openat2(G.mount_root_fd, rel, &how);
        if (fd < 0) return -errno;
        struct stat st;
        if (fstat(fd, &st) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        if (!S_ISREG(st.st_mode)) {
            int e = S_ISDIR(st.st_mode) ? EISDIR : EINVAL;
            close(fd);
            return -e;
        }
        size_t got = 0;
        while (got < (size_t)want) {
            ssize_t r = pread(fd, dst + got, (size_t)want - got,
                              (off_t)(req->offset + (uint64_t)got));
            if (r < 0) {
                if (errno == EINTR) continue;
                int e = errno;
                close(fd);
                return -e;
            }
            if (r == 0) break;
            got += (size_t)r;
        }
        close(fd);
        return (int64_t)got;
    } else if (op == IXOS_IO_FS_WRITE) {
        if (G.mount_ro) return -EROFS;
        const struct ixos_fs_io_req *req = (const struct ixos_fs_io_req *)(uintptr_t)a1;
        const uint8_t *src = (const uint8_t *)(uintptr_t)a2;
        uint64_t len = a3;
        if (!req || !req->path || (!src && len > 0)) return -EINVAL;
        if (len > SLAB_BYTES) len = SLAB_BYTES;
        if (req->offset > (uint64_t)INT64_MAX - len) return -EINVAL;
        char rel[512], leaf[256];
        if (!fs_validate_relpath(req->path, rel)) return -EINVAL;
        int pfd = -1;
        int prc = fs_open_parent_beneath(rel, &pfd, leaf);
        if (prc < 0) return prc;

        if ((req->flags & IXOS_FS_O_ATOMIC) != 0ULL) {
            /* Copy-on-write atomic replacement: write temp file in same dir, then renameat! */
            uint64_t seq = __sync_fetch_and_add(&G.fs_tmp_seq, 1ULL);
            char tmpname[64];
            snprintf(tmpname, sizeof(tmpname), ".ixos.tmp.%llu.%llu",
                     (unsigned long long)sip_id, (unsigned long long)seq);
            struct open_how how;
            memset(&how, 0, sizeof(how));
            how.flags   = O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC;
            how.mode    = 0644;
            how.resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS;
            int tfd = sys_openat2(pfd, tmpname, &how);
            if (tfd < 0) { int e = errno; close(pfd); return -e; }
            size_t done = 0;
            while (done < (size_t)len) {
                ssize_t w = write(tfd, src + done, (size_t)len - done);
                if (w < 0) {
                    if (errno == EINTR) continue;
                    int e = errno;
                    close(tfd);
                    (void)unlinkat(pfd, tmpname, 0);
                    close(pfd);
                    return -e;
                }
                done += (size_t)w;
            }
            close(tfd);
            if (renameat(pfd, tmpname, pfd, leaf) < 0) {
                int e = errno;
                (void)unlinkat(pfd, tmpname, 0);
                close(pfd);
                return -e;
            }
            close(pfd);
            return (int64_t)done;
        } else {
            struct open_how how;
            memset(&how, 0, sizeof(how));
            how.flags = O_WRONLY | O_CLOEXEC;
            if ((req->flags & IXOS_FS_O_CREATE) != 0ULL) { how.flags |= O_CREAT; how.mode = 0644; }
            if ((req->flags & IXOS_FS_O_TRUNC)  != 0ULL) { how.flags |= O_TRUNC; }
            how.resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS;
            int fd = sys_openat2(pfd, leaf, &how);
            int e0 = errno;
            close(pfd);
            if (fd < 0) return -e0;
            size_t done = 0;
            while (done < (size_t)len) {
                ssize_t w = pwrite(fd, src + done, (size_t)len - done,
                                   (off_t)(req->offset + (uint64_t)done));
                if (w < 0) {
                    if (errno == EINTR) continue;
                    int e = errno;
                    close(fd);
                    return -e;
                }
                done += (size_t)w;
            }
            close(fd);
            return (int64_t)done;
        }
    } else if (op == IXOS_IO_FS_READDIR) {
        const char *raw = (const char *)(uintptr_t)a1;
        char *dst = (char *)(uintptr_t)a2;
        uint64_t max_len = a3;
        if (!raw || !dst || max_len == 0) return -EINVAL;
        if (max_len > SLAB_BYTES) max_len = SLAB_BYTES;
        char rel[512];
        if (!fs_validate_relpath(raw, rel)) return -EINVAL;
        struct open_how how;
        memset(&how, 0, sizeof(how));
        how.flags   = O_RDONLY | O_DIRECTORY | O_CLOEXEC;
        how.resolve = RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS;
        int fd = sys_openat2(G.mount_root_fd, rel, &how);
        if (fd < 0) return -errno;
        DIR *d = fdopendir(fd);
        if (!d) { int e = errno; close(fd); return -e; }
        FsDirEntry *ents = (FsDirEntry *)malloc(512 * sizeof(FsDirEntry));
        if (!ents) { closedir(d); return -ENOMEM; }
        size_t nent = 0;
        struct dirent *de;
        while ((de = readdir(d)) != NULL && nent < 512) {
            if (strcmp(de->d_name, ".") == 0 || strcmp(de->d_name, "..") == 0) continue;
            if (strncmp(de->d_name, ".ixos.tmp.", 10) == 0) continue;
            struct stat st;
            if (fstatat(dirfd(d), de->d_name, &st, AT_SYMLINK_NOFOLLOW) != 0) continue;
            char k = 0;
            if (S_ISREG(st.st_mode)) k = 'F';
            else if (S_ISDIR(st.st_mode)) k = 'D';
            else continue; /* skip symlinks, FIFOs, sockets, device nodes */
            ents[nent].kind = k;
            ents[nent].size = (k == 'F') ? (uint64_t)st.st_size : 0ULL;
            snprintf(ents[nent].name, sizeof(ents[nent].name), "%s", de->d_name);
            nent++;
        }
        closedir(d);
        qsort(ents, nent, sizeof(FsDirEntry), fs_dir_entry_cmp);
        size_t pos = 0;
        for (size_t i = 0; i < nent; i++) {
            int wn = snprintf(dst + pos, (size_t)max_len - pos, "%c %llu %s\n",
                              ents[i].kind, (unsigned long long)ents[i].size, ents[i].name);
            if (wn <= 0 || pos + (size_t)wn >= (size_t)max_len) break;
            pos += (size_t)wn;
        }
        if (pos < (size_t)max_len) dst[pos] = '\0';
        free(ents);
        return (int64_t)pos;
    } else if (op == IXOS_IO_FS_MKDIR) {
        if (G.mount_ro) return -EROFS;
        const char *raw = (const char *)(uintptr_t)a1;
        char rel[512], leaf[256];
        if (!fs_validate_relpath(raw, rel)) return -EINVAL;
        int pfd = -1;
        int prc = fs_open_parent_beneath(rel, &pfd, leaf);
        if (prc < 0) return prc;
        int rc = mkdirat(pfd, leaf, 0755);
        int e = errno;
        close(pfd);
        return (rc < 0) ? -e : 0;
    } else if (op == IXOS_IO_FS_UNLINK) {
        if (G.mount_ro) return -EROFS;
        const char *raw = (const char *)(uintptr_t)a1;
        uint64_t flags = a2;
        char rel[512], leaf[256];
        if (!fs_validate_relpath(raw, rel)) return -EINVAL;
        int pfd = -1;
        int prc = fs_open_parent_beneath(rel, &pfd, leaf);
        if (prc < 0) return prc;
        int rc = unlinkat(pfd, leaf, (flags != 0ULL) ? AT_REMOVEDIR : 0);
        int e = errno;
        close(pfd);
        return (rc < 0) ? -e : 0;
    } else if (op == IXOS_IO_FS_RENAME) {
        if (G.mount_ro) return -EROFS;
        const char *raw1 = (const char *)(uintptr_t)a1;
        const char *raw2 = (const char *)(uintptr_t)a2;
        char rel1[512], rel2[512], leaf1[256], leaf2[256];
        if (!fs_validate_relpath(raw1, rel1) || !fs_validate_relpath(raw2, rel2)) return -EINVAL;
        int pfd1 = -1, pfd2 = -1;
        int r1 = fs_open_parent_beneath(rel1, &pfd1, leaf1);
        if (r1 < 0) return r1;
        int r2 = fs_open_parent_beneath(rel2, &pfd2, leaf2);
        if (r2 < 0) { close(pfd1); return r2; }
        int rc = renameat(pfd1, leaf1, pfd2, leaf2);
        int e = errno;
        close(pfd1);
        close(pfd2);
        return (rc < 0) ? -e : 0;
    }
    return -ENOSYS;
}

/* ---------- Stage 1/2A Capability-Confined Linux Host-Network Backend ---------- */

static int net_ensure_epfd_locked(void) {
    if (G.net_epfd < 0) {
        int epfd = epoll_create1(EPOLL_CLOEXEC);
        if (epfd >= 0) {
            G.net_epfd = epfd;
        }
    }
    return G.net_epfd;
}

static void net_close_slot_locked(int idx) {
    if (idx < 0 || idx >= MAX_NET_SOCKS) return;
    int fd = G.net_fds[idx];
    if (fd >= 0) {
        if (G.net_epfd >= 0) {
            (void)epoll_ctl(G.net_epfd, EPOLL_CTL_DEL, fd, NULL);
        }
        G.net_fds[idx] = -1;
        close(fd);
    }
}

static void net_close_all_fds_locked(void) {
    while (G.net_waiters > 0ULL) {
        pthread_cond_wait(&G.net_waiters_cv, &G.net_mu);
    }
    for (int i = 0; i < MAX_NET_SOCKS; i++) {
        net_close_slot_locked(i);
    }
    if (G.net_epfd >= 0) {
        close(G.net_epfd);
        G.net_epfd = -1;
    }
}

static uint64_t net_alloc_slot_locked(int fd) {
    for (int i = 0; i < MAX_NET_SOCKS; i++) {
        if (G.net_fds[i] < 0) {
            uint64_t h = (uint64_t)(i + 1);
            int epfd = net_ensure_epfd_locked();
            if (epfd < 0) return 0ULL;
            struct epoll_event ev;
            memset(&ev, 0, sizeof(ev));
            ev.events   = EPOLLIN | EPOLLERR | EPOLLHUP | EPOLLRDHUP;
            ev.data.u64 = h;
            if (epoll_ctl(epfd, EPOLL_CTL_ADD, fd, &ev) < 0) {
                return 0ULL;
            }
            G.net_fds[i] = fd;
            return h;
        }
    }
    return 0ULL;
}

static int net_get_fd_locked(uint64_t handle) {
    if (handle == 0ULL || handle > (uint64_t)MAX_NET_SOCKS) return -1;
    return G.net_fds[handle - 1ULL];
}

static inline bool net_is_holder_authorized(uint64_t sip_id) {
    uint64_t holder = __atomic_load_n(&G.net_holder_sip, __ATOMIC_ACQUIRE);
    bool enabled    = __atomic_load_n(&G.net_enabled, __ATOMIC_ACQUIRE);
    return enabled && holder != UINT64_MAX && holder == sip_id;
}

static void net6_words_to_in6(const uint64_t ip6[4], struct in6_addr *dst) {
    for (int i = 0; i < 4; i++) {
        uint32_t w = (uint32_t)ip6[i];
        dst->s6_addr[i * 4 + 0] = (uint8_t)(w >> 24);
        dst->s6_addr[i * 4 + 1] = (uint8_t)(w >> 16);
        dst->s6_addr[i * 4 + 2] = (uint8_t)(w >> 8);
        dst->s6_addr[i * 4 + 3] = (uint8_t)(w);
    }
}

static void net6_in6_to_words(const struct in6_addr *src, uint64_t ip6[4]) {
    for (int i = 0; i < 4; i++) {
        ip6[i] = ((uint64_t)src->s6_addr[i * 4 + 0] << 24) |
                 ((uint64_t)src->s6_addr[i * 4 + 1] << 16) |
                 ((uint64_t)src->s6_addr[i * 4 + 2] << 8)  |
                 ((uint64_t)src->s6_addr[i * 4 + 3]);
    }
}

static int64_t net_policy_check(uint64_t ip4, uint64_t port, bool allow_zero_port) {
    if (ip4 > 0xFFFFFFFFULL) return -EINVAL;
    if (!G.net_allow_external && !ixos_net_is_loopback(ip4)) {
        return -EACCES;
    }
    if (port > 65535ULL) return -EACCES;
    if (port == 0ULL) {
        return allow_zero_port ? 0 : -EACCES;
    }
    if (port < G.net_port_min || port > G.net_port_max) {
        return -EACCES;
    }
    return 0;
}

static int64_t net6_policy_check(const uint64_t ip6[4], uint64_t port, bool allow_zero_port) {
    if (!ip6) return -EINVAL;
    for (int i = 0; i < 4; i++) {
        if (ip6[i] > 0xFFFFFFFFULL) return -EINVAL;
    }
    if (!G.net_allow_external) {
        if (ixos_net_is_ipv4_mapped(ip6)) return -EACCES;
        if (!ixos_net_is_ipv6_loopback(ip6)) return -EACCES;
    }
    if (port > 65535ULL) return -EACCES;
    if (port == 0ULL) {
        return allow_zero_port ? 0 : -EACCES;
    }
    if (port < G.net_port_min || port > G.net_port_max) {
        return -EACCES;
    }
    return 0;
}

static int64_t handle_sip_net_io(uint64_t sip_id, uint64_t op,
                                 uint64_t a1, uint64_t a2, uint64_t a3) {
    /* Monitor-enforced capability gate: ONLY the unique `netHolder` SIP may touch host net! */
    if (!net_is_holder_authorized(sip_id)) {
        return -EPERM;
    }

    if (op == IXOS_IO_NET_INFO) {
        if (a2 == 0ULL || a3 < sizeof(struct ixos_net_host_info)) return -EINVAL;
        struct ixos_net_host_info *info = (struct ixos_net_host_info *)(uintptr_t)a2;
        uint64_t active = 0ULL;
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        for (int i = 0; i < MAX_NET_SOCKS; i++) {
            if (G.net_fds[i] >= 0) active++;
        }
        info->backend_kind   = IXOS_NET_BACKEND_LINUX_SOCK;
        info->allow_mask     = G.net_allow_external ? IXOS_NET_CAP_DUAL_ALL : IXOS_NET_CAP_LOOPBACK_DUAL;
        info->port_min       = G.net_port_min;
        info->port_max       = G.net_port_max;
        info->max_sockets    = (uint64_t)MAX_NET_SOCKS;
        info->active_sockets = active;
        pthread_mutex_unlock(&G.net_mu);
        return 0;
    } else if (op == IXOS_IO_NET_TCP_LISTEN) {
        if (a1 == 0ULL || a2 == 0ULL || a3 < sizeof(struct ixos_net_bind_out)) return -EINVAL;
        const struct ixos_net_addr_req *req = (const struct ixos_net_addr_req *)(uintptr_t)a1;
        struct ixos_net_bind_out *out       = (struct ixos_net_bind_out *)(uintptr_t)a2;
        int64_t prc = net_policy_check(req->ip4, req->port, true);
        if (prc < 0) return prc;

        int fd = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
        if (fd < 0) return -errno;
        int one = 1;
        (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));

        struct sockaddr_in sin;
        memset(&sin, 0, sizeof(sin));
        sin.sin_family      = AF_INET;
        sin.sin_addr.s_addr = htonl((uint32_t)req->ip4);
        sin.sin_port        = htons((uint16_t)req->port);
        if (bind(fd, (struct sockaddr *)&sin, sizeof(sin)) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        struct sockaddr_in bound;
        socklen_t blen = sizeof(bound);
        memset(&bound, 0, sizeof(bound));
        if (getsockname(fd, (struct sockaddr *)&bound, &blen) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        uint64_t bound_port = (uint64_t)ntohs(bound.sin_port);
        /* Enforce configured port range even when req->port == 0 (OS ephemeral allocation). */
        if (bound_port < G.net_port_min || bound_port > G.net_port_max) {
            close(fd);
            return -EACCES;
        }
        int backlog = (req->backlog == 0ULL) ? 16 :
                      ((req->backlog > 128ULL) ? 128 : (int)req->backlog);
        if (listen(fd, backlog) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EPERM;
        }
        if (bound_port < G.net_port_min || bound_port > G.net_port_max) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EACCES;
        }
        uint64_t h = net_alloc_slot_locked(fd);
        pthread_mutex_unlock(&G.net_mu);
        if (h == 0ULL) {
            close(fd);
            return -EMFILE;
        }
        out->sock_handle = h;
        out->bound_ip4   = (uint64_t)ntohl(bound.sin_addr.s_addr);
        out->bound_port  = bound_port;
        return 0;
    } else if (op == IXOS_IO_NET_TCP_ACCEPT) {
        if (a2 == 0ULL || a3 < sizeof(struct ixos_net_accept_out)) return -EINVAL;
        struct ixos_net_accept_out *out = (struct ixos_net_accept_out *)(uintptr_t)a2;
        union {
            struct sockaddr     sa;
            struct sockaddr_in  in4;
            struct sockaddr_in6 in6;
        } peer;
        socklen_t plen = sizeof(peer);
        memset(&peer, 0, sizeof(peer));

        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        int lfd = net_get_fd_locked(a1);
        if (lfd < 0) {
            pthread_mutex_unlock(&G.net_mu);
            return -EBADF;
        }
        int cfd;
        do {
            cfd = accept4(lfd, &peer.sa, &plen, SOCK_NONBLOCK | SOCK_CLOEXEC);
        } while (cfd < 0 && errno == EINTR);
        if (cfd < 0) {
            int e = errno;
            pthread_mutex_unlock(&G.net_mu);
            return -e;
        }
        int one = 1;
        (void)setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
        uint64_t ch = net_alloc_slot_locked(cfd);
        pthread_mutex_unlock(&G.net_mu);
        if (ch == 0ULL) {
            close(cfd);
            return -EMFILE;
        }
        out->conn_handle = ch;
        if (peer.sa.sa_family == AF_INET) {
            out->peer_ip4  = (uint64_t)ntohl(peer.in4.sin_addr.s_addr);
            out->peer_port = (uint64_t)ntohs(peer.in4.sin_port);
        } else if (peer.sa.sa_family == AF_INET6) {
            uint64_t pip6[4];
            net6_in6_to_words(&peer.in6.sin6_addr, pip6);
            out->peer_ip4  = ixos_net_is_ipv6_loopback(pip6) ? IXOS_NET_IPV4_LOOPBACK : 0ULL;
            out->peer_port = (uint64_t)ntohs(peer.in6.sin6_port);
        } else {
            out->peer_ip4  = 0ULL;
            out->peer_port = 0ULL;
        }
        return 0;
    } else if (op == IXOS_IO_NET_TCP_CONNECT) {
        if (a1 == 0ULL || a2 == 0ULL || a3 < sizeof(struct ixos_net_bind_out)) return -EINVAL;
        const struct ixos_net_addr_req *req = (const struct ixos_net_addr_req *)(uintptr_t)a1;
        struct ixos_net_bind_out *out       = (struct ixos_net_bind_out *)(uintptr_t)a2;
        int64_t prc = net_policy_check(req->ip4, req->port, false);
        if (prc < 0) return prc;

        int fd = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
        if (fd < 0) return -errno;
        int one = 1;
        (void)setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));

        struct sockaddr_in sin;
        memset(&sin, 0, sizeof(sin));
        sin.sin_family      = AF_INET;
        sin.sin_addr.s_addr = htonl((uint32_t)req->ip4);
        sin.sin_port        = htons((uint16_t)req->port);
        int rc = connect(fd, (struct sockaddr *)&sin, sizeof(sin));
        if (rc < 0) {
            int e = errno;
            if (e == EINPROGRESS) {
                struct pollfd pfd;
                pfd.fd      = fd;
                pfd.events  = POLLOUT;
                pfd.revents = 0;
                int pr;
                do {
                    pr = poll(&pfd, 1, 200);
                } while (pr < 0 && errno == EINTR);
                if (pr == 0) {
                    close(fd);
                    return -ETIMEDOUT;
                }
                if (pr < 0) {
                    int pe = errno;
                    close(fd);
                    return -pe;
                }
                int so_err = 0;
                socklen_t slen = sizeof(so_err);
                if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &slen) < 0) {
                    int ge = errno;
                    close(fd);
                    return -ge;
                }
                if (so_err != 0) {
                    close(fd);
                    return -so_err;
                }
            } else {
                close(fd);
                return -e;
            }
        }
        struct sockaddr_in local;
        socklen_t llen = sizeof(local);
        memset(&local, 0, sizeof(local));
        uint64_t lip4 = 0ULL, lport = 0ULL;
        if (getsockname(fd, (struct sockaddr *)&local, &llen) == 0) {
            lip4  = (uint64_t)ntohl(local.sin_addr.s_addr);
            lport = (uint64_t)ntohs(local.sin_port);
        }
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EPERM;
        }
        uint64_t h = net_alloc_slot_locked(fd);
        pthread_mutex_unlock(&G.net_mu);
        if (h == 0ULL) {
            close(fd);
            return -EMFILE;
        }
        out->sock_handle = h;
        out->bound_ip4   = lip4;
        out->bound_port  = lport;
        return 0;
    } else if (op == IXOS_IO_NET_SEND) {
        if (a3 > 0ULL && a2 == 0ULL) return -EINVAL;
        if (a3 > SLAB_BYTES) a3 = SLAB_BYTES;
        uint8_t dummy = 0;
        const void *buf = (a2 != 0ULL) ? (const void *)(uintptr_t)a2 : (const void *)&dummy;
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        int fd = net_get_fd_locked(a1);
        if (fd < 0) {
            pthread_mutex_unlock(&G.net_mu);
            return -EBADF;
        }
        ssize_t n;
        do {
            n = sendto(fd, buf, (size_t)a3, MSG_NOSIGNAL | MSG_DONTWAIT, NULL, 0);
        } while (n < 0 && errno == EINTR);
        int e = errno;
        pthread_mutex_unlock(&G.net_mu);
        return (n < 0) ? (int64_t)(-e) : (int64_t)n;
    } else if (op == IXOS_IO_NET_RECV) {
        if (a3 > 0ULL && a2 == 0ULL) return -EINVAL;
        if (a3 > SLAB_BYTES) a3 = SLAB_BYTES;
        uint8_t dummy = 0;
        void *buf = (a2 != 0ULL) ? (void *)(uintptr_t)a2 : (void *)&dummy;
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        int fd = net_get_fd_locked(a1);
        if (fd < 0) {
            pthread_mutex_unlock(&G.net_mu);
            return -EBADF;
        }
        ssize_t n;
        do {
            n = recvfrom(fd, buf, (size_t)a3, MSG_DONTWAIT, NULL, NULL);
        } while (n < 0 && errno == EINTR);
        int e = errno;
        pthread_mutex_unlock(&G.net_mu);
        return (n < 0) ? (int64_t)(-e) : (int64_t)n;
    } else if (op == IXOS_IO_NET_UDP_BIND) {
        if (a1 == 0ULL || a2 == 0ULL || a3 < sizeof(struct ixos_net_bind_out)) return -EINVAL;
        const struct ixos_net_addr_req *req = (const struct ixos_net_addr_req *)(uintptr_t)a1;
        struct ixos_net_bind_out *out       = (struct ixos_net_bind_out *)(uintptr_t)a2;
        int64_t prc = net_policy_check(req->ip4, req->port, true);
        if (prc < 0) return prc;

        int fd = socket(AF_INET, SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
        if (fd < 0) return -errno;
        int one = 1;
        (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));

        struct sockaddr_in sin;
        memset(&sin, 0, sizeof(sin));
        sin.sin_family      = AF_INET;
        sin.sin_addr.s_addr = htonl((uint32_t)req->ip4);
        sin.sin_port        = htons((uint16_t)req->port);
        if (bind(fd, (struct sockaddr *)&sin, sizeof(sin)) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        struct sockaddr_in bound;
        socklen_t blen = sizeof(bound);
        memset(&bound, 0, sizeof(bound));
        if (getsockname(fd, (struct sockaddr *)&bound, &blen) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        uint64_t bound_port = (uint64_t)ntohs(bound.sin_port);
        /* Enforce configured port range even when req->port == 0 (OS ephemeral allocation). */
        if (bound_port < G.net_port_min || bound_port > G.net_port_max) {
            close(fd);
            return -EACCES;
        }
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EPERM;
        }
        if (bound_port < G.net_port_min || bound_port > G.net_port_max) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EACCES;
        }
        uint64_t h = net_alloc_slot_locked(fd);
        pthread_mutex_unlock(&G.net_mu);
        if (h == 0ULL) {
            close(fd);
            return -EMFILE;
        }
        out->sock_handle = h;
        out->bound_ip4   = (uint64_t)ntohl(bound.sin_addr.s_addr);
        out->bound_port  = bound_port;
        return 0;
    } else if (op == IXOS_IO_NET_UDP_SENDTO) {
        if (a1 == 0ULL || (a3 > 0ULL && a2 == 0ULL)) return -EINVAL;
        if (a3 > SLAB_BYTES) a3 = SLAB_BYTES;
        const struct ixos_net_dgram_req *req = (const struct ixos_net_dgram_req *)(uintptr_t)a1;
        int64_t prc = net_policy_check(req->ip4, req->port, false);
        if (prc < 0) return prc;

        struct sockaddr_in sin;
        memset(&sin, 0, sizeof(sin));
        sin.sin_family      = AF_INET;
        sin.sin_addr.s_addr = htonl((uint32_t)req->ip4);
        sin.sin_port        = htons((uint16_t)req->port);
        uint8_t dummy = 0;
        const void *buf = (a2 != 0ULL) ? (const void *)(uintptr_t)a2 : (const void *)&dummy;

        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        int fd = net_get_fd_locked(req->sock_handle);
        if (fd < 0) {
            pthread_mutex_unlock(&G.net_mu);
            return -EBADF;
        }
        ssize_t n;
        do {
            n = sendto(fd, buf, (size_t)a3, MSG_NOSIGNAL | MSG_DONTWAIT,
                       (const struct sockaddr *)&sin, sizeof(sin));
        } while (n < 0 && errno == EINTR);
        int e = errno;
        pthread_mutex_unlock(&G.net_mu);
        return (n < 0) ? (int64_t)(-e) : (int64_t)n;
    } else if (op == IXOS_IO_NET_UDP_RECVFROM) {
        if (a1 == 0ULL || (a3 > 0ULL && a2 == 0ULL)) return -EINVAL;
        if (a3 > SLAB_BYTES) a3 = SLAB_BYTES;
        struct ixos_net_dgram_req *req = (struct ixos_net_dgram_req *)(uintptr_t)a1;
        struct sockaddr_in sin;
        socklen_t slen = sizeof(sin);
        memset(&sin, 0, sizeof(sin));
        uint8_t dummy = 0;
        void *buf = (a2 != 0ULL) ? (void *)(uintptr_t)a2 : (void *)&dummy;

        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        int fd = net_get_fd_locked(req->sock_handle);
        if (fd < 0) {
            pthread_mutex_unlock(&G.net_mu);
            return -EBADF;
        }
        ssize_t n;
        do {
            n = recvfrom(fd, buf, (size_t)a3, MSG_DONTWAIT,
                         (struct sockaddr *)&sin, &slen);
        } while (n < 0 && errno == EINTR);
        int e = errno;
        pthread_mutex_unlock(&G.net_mu);
        if (n < 0) return (int64_t)(-e);
        req->ip4  = (uint64_t)ntohl(sin.sin_addr.s_addr);
        req->port = (uint64_t)ntohs(sin.sin_port);
        return (int64_t)n;
    } else if (op == IXOS_IO_NET_POLL) {
        if (a3 == 0ULL) return 0;
        if (a2 == 0ULL || a3 > (uint64_t)MAX_NET_SOCKS) return -EINVAL;
        int timeout_ms = (a1 > 25ULL) ? 25 : (int)a1;
        struct ixos_net_poll_entry *ents = (struct ixos_net_poll_entry *)(uintptr_t)a2;
        struct pollfd pfds[MAX_NET_SOCKS];

        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        for (uint64_t i = 0; i < a3; i++) {
            int fd = net_get_fd_locked(ents[i].sock_handle);
            if (fd < 0) {
                pthread_mutex_unlock(&G.net_mu);
                return -EBADF;
            }
            pfds[i].fd = fd;
            short ev = 0;
            if ((ents[i].events & IXOS_NET_POLL_IN)  != 0ULL) ev |= POLLIN;
            if ((ents[i].events & IXOS_NET_POLL_OUT) != 0ULL) ev |= POLLOUT;
            pfds[i].events  = ev;
            pfds[i].revents = 0;
        }
        G.net_waiters++;
        pthread_mutex_unlock(&G.net_mu);

        int pr;
        do {
            pr = poll(pfds, (nfds_t)a3, timeout_ms);
        } while (pr < 0 && errno == EINTR && !G.shutting_down);
        int e = errno;

        pthread_mutex_lock(&G.net_mu);
        G.net_waiters--;
        if (G.net_waiters == 0ULL) {
            pthread_cond_broadcast(&G.net_waiters_cv);
        }
        bool still_holder = net_is_holder_authorized(sip_id);
        pthread_mutex_unlock(&G.net_mu);

        if (!still_holder) return -EPERM;
        if (pr < 0) return -e;
        for (uint64_t i = 0; i < a3; i++) {
            uint64_t rv = 0ULL;
            if ((pfds[i].revents & POLLIN) != 0)                rv |= IXOS_NET_POLL_IN;
            if ((pfds[i].revents & POLLOUT) != 0)               rv |= IXOS_NET_POLL_OUT;
            if ((pfds[i].revents & (POLLERR | POLLNVAL)) != 0)  rv |= IXOS_NET_POLL_ERR;
            if ((pfds[i].revents & (POLLHUP | POLLRDHUP)) != 0) rv |= IXOS_NET_POLL_HUP;
            ents[i].revents = rv;
        }
        return (int64_t)pr;
    } else if (op == IXOS_IO_NET_CLOSE) {
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        if (a1 == 0ULL || a1 > (uint64_t)MAX_NET_SOCKS || G.net_fds[a1 - 1ULL] < 0) {
            pthread_mutex_unlock(&G.net_mu);
            return -EBADF;
        }
        net_close_slot_locked((int)(a1 - 1ULL));
        pthread_mutex_unlock(&G.net_mu);
        return 0;
    } else if (op == IXOS_IO_NET_EPOLL_WAIT) {
        if (a3 == 0ULL) return 0;
        if (a2 == 0ULL) return -EINVAL;
        int timeout_ms = (a1 > 20ULL) ? 20 : (int)a1;
        uint64_t max_entries = (a3 > (uint64_t)MAX_NET_SOCKS) ? (uint64_t)MAX_NET_SOCKS : a3;
        struct ixos_net_poll_entry *ents = (struct ixos_net_poll_entry *)(uintptr_t)a2;
        struct epoll_event evs[MAX_NET_SOCKS];

        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        int epfd = net_ensure_epfd_locked();
        if (epfd < 0) {
            int e = errno;
            pthread_mutex_unlock(&G.net_mu);
            return -e;
        }
        G.net_waiters++;
        pthread_mutex_unlock(&G.net_mu);

        int nr;
        do {
            nr = epoll_wait(epfd, evs, (int)max_entries, timeout_ms);
        } while (nr < 0 && errno == EINTR && !G.shutting_down);
        int e = errno;

        pthread_mutex_lock(&G.net_mu);
        G.net_waiters--;
        if (G.net_waiters == 0ULL) {
            pthread_cond_broadcast(&G.net_waiters_cv);
        }
        bool still_holder = net_is_holder_authorized(sip_id);
        pthread_mutex_unlock(&G.net_mu);

        if (!still_holder) return -EPERM;
        if (nr < 0) return -e;
        for (int i = 0; i < nr; i++) {
            uint64_t rv = 0ULL;
            uint32_t ev = evs[i].events;
            if ((ev & EPOLLIN) != 0U)                 rv |= IXOS_NET_POLL_IN;
            if ((ev & EPOLLOUT) != 0U)                rv |= IXOS_NET_POLL_OUT;
            if ((ev & EPOLLERR) != 0U)                rv |= IXOS_NET_POLL_ERR;
            if ((ev & (EPOLLHUP | EPOLLRDHUP)) != 0U) rv |= IXOS_NET_POLL_HUP;
            ents[i].sock_handle = evs[i].data.u64;
            ents[i].events      = IXOS_NET_POLL_IN;
            ents[i].revents     = rv;
        }
        return (int64_t)nr;
    } else if (op == IXOS_IO_NET_TCP6_LISTEN) {
        if (a1 == 0ULL || a2 == 0ULL || a3 < sizeof(struct ixos_net6_bind_out)) return -EINVAL;
        const struct ixos_net6_addr_req *req = (const struct ixos_net6_addr_req *)(uintptr_t)a1;
        struct ixos_net6_bind_out *out       = (struct ixos_net6_bind_out *)(uintptr_t)a2;
        int64_t prc = net6_policy_check(req->ip6, req->port, true);
        if (prc < 0) return prc;

        int fd = socket(AF_INET6, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
        if (fd < 0) return -errno;
        int one = 1;
        if (setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof(one)) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));

        struct sockaddr_in6 sin6;
        memset(&sin6, 0, sizeof(sin6));
        sin6.sin6_family = AF_INET6;
        sin6.sin6_port   = htons((uint16_t)req->port);
        net6_words_to_in6(req->ip6, &sin6.sin6_addr);
        if (bind(fd, (struct sockaddr *)&sin6, sizeof(sin6)) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        struct sockaddr_in6 bound;
        socklen_t blen = sizeof(bound);
        memset(&bound, 0, sizeof(bound));
        if (getsockname(fd, (struct sockaddr *)&bound, &blen) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        uint64_t bound_port = (uint64_t)ntohs(bound.sin6_port);
        /* Enforce configured port range even when req->port == 0 (OS ephemeral allocation). */
        if (bound_port < G.net_port_min || bound_port > G.net_port_max) {
            close(fd);
            return -EACCES;
        }
        int backlog = (req->backlog == 0ULL) ? 16 :
                      ((req->backlog > 128ULL) ? 128 : (int)req->backlog);
        if (listen(fd, backlog) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EPERM;
        }
        if (bound_port < G.net_port_min || bound_port > G.net_port_max) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EACCES;
        }
        uint64_t h = net_alloc_slot_locked(fd);
        pthread_mutex_unlock(&G.net_mu);
        if (h == 0ULL) {
            close(fd);
            return -EMFILE;
        }
        out->sock_handle = h;
        net6_in6_to_words(&bound.sin6_addr, out->bound_ip6);
        out->bound_port  = bound_port;
        return 0;
    } else if (op == IXOS_IO_NET_TCP6_CONNECT) {
        if (a1 == 0ULL || a2 == 0ULL || a3 < sizeof(struct ixos_net6_bind_out)) return -EINVAL;
        const struct ixos_net6_addr_req *req = (const struct ixos_net6_addr_req *)(uintptr_t)a1;
        struct ixos_net6_bind_out *out       = (struct ixos_net6_bind_out *)(uintptr_t)a2;
        int64_t prc = net6_policy_check(req->ip6, req->port, false);
        if (prc < 0) return prc;

        int fd = socket(AF_INET6, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
        if (fd < 0) return -errno;
        int one = 1;
        if (setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof(one)) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        (void)setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));

        struct sockaddr_in6 sin6;
        memset(&sin6, 0, sizeof(sin6));
        sin6.sin6_family = AF_INET6;
        sin6.sin6_port   = htons((uint16_t)req->port);
        net6_words_to_in6(req->ip6, &sin6.sin6_addr);
        int rc = connect(fd, (struct sockaddr *)&sin6, sizeof(sin6));
        if (rc < 0) {
            int e = errno;
            if (e == EINPROGRESS) {
                struct pollfd pfd;
                pfd.fd      = fd;
                pfd.events  = POLLOUT;
                pfd.revents = 0;
                int pr;
                do {
                    pr = poll(&pfd, 1, 200);
                } while (pr < 0 && errno == EINTR);
                if (pr == 0) {
                    close(fd);
                    return -ETIMEDOUT;
                }
                if (pr < 0) {
                    int pe = errno;
                    close(fd);
                    return -pe;
                }
                int so_err = 0;
                socklen_t slen = sizeof(so_err);
                if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &slen) < 0) {
                    int ge = errno;
                    close(fd);
                    return -ge;
                }
                if (so_err != 0) {
                    close(fd);
                    return -so_err;
                }
            } else {
                close(fd);
                return -e;
            }
        }
        struct sockaddr_in6 local;
        socklen_t llen = sizeof(local);
        memset(&local, 0, sizeof(local));
        uint64_t lip6[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
        uint64_t lport = 0ULL;
        if (getsockname(fd, (struct sockaddr *)&local, &llen) == 0) {
            net6_in6_to_words(&local.sin6_addr, lip6);
            lport = (uint64_t)ntohs(local.sin6_port);
        }
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EPERM;
        }
        uint64_t h = net_alloc_slot_locked(fd);
        pthread_mutex_unlock(&G.net_mu);
        if (h == 0ULL) {
            close(fd);
            return -EMFILE;
        }
        out->sock_handle  = h;
        out->bound_ip6[0] = lip6[0];
        out->bound_ip6[1] = lip6[1];
        out->bound_ip6[2] = lip6[2];
        out->bound_ip6[3] = lip6[3];
        out->bound_port   = lport;
        return 0;
    } else if (op == IXOS_IO_NET_UDP6_BIND) {
        if (a1 == 0ULL || a2 == 0ULL || a3 < sizeof(struct ixos_net6_bind_out)) return -EINVAL;
        const struct ixos_net6_addr_req *req = (const struct ixos_net6_addr_req *)(uintptr_t)a1;
        struct ixos_net6_bind_out *out       = (struct ixos_net6_bind_out *)(uintptr_t)a2;
        int64_t prc = net6_policy_check(req->ip6, req->port, true);
        if (prc < 0) return prc;

        int fd = socket(AF_INET6, SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
        if (fd < 0) return -errno;
        int one = 1;
        if (setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof(one)) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));

        struct sockaddr_in6 sin6;
        memset(&sin6, 0, sizeof(sin6));
        sin6.sin6_family = AF_INET6;
        sin6.sin6_port   = htons((uint16_t)req->port);
        net6_words_to_in6(req->ip6, &sin6.sin6_addr);
        if (bind(fd, (struct sockaddr *)&sin6, sizeof(sin6)) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        struct sockaddr_in6 bound;
        socklen_t blen = sizeof(bound);
        memset(&bound, 0, sizeof(bound));
        if (getsockname(fd, (struct sockaddr *)&bound, &blen) < 0) {
            int e = errno;
            close(fd);
            return -e;
        }
        uint64_t bound_port = (uint64_t)ntohs(bound.sin6_port);
        /* Enforce configured port range even when req->port == 0 (OS ephemeral allocation). */
        if (bound_port < G.net_port_min || bound_port > G.net_port_max) {
            close(fd);
            return -EACCES;
        }
        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EPERM;
        }
        if (bound_port < G.net_port_min || bound_port > G.net_port_max) {
            pthread_mutex_unlock(&G.net_mu);
            close(fd);
            return -EACCES;
        }
        uint64_t h = net_alloc_slot_locked(fd);
        pthread_mutex_unlock(&G.net_mu);
        if (h == 0ULL) {
            close(fd);
            return -EMFILE;
        }
        out->sock_handle = h;
        net6_in6_to_words(&bound.sin6_addr, out->bound_ip6);
        out->bound_port  = bound_port;
        return 0;
    } else if (op == IXOS_IO_NET_UDP6_SENDTO) {
        if (a1 == 0ULL || (a3 > 0ULL && a2 == 0ULL)) return -EINVAL;
        if (a3 > SLAB_BYTES) a3 = SLAB_BYTES;
        const struct ixos_net6_dgram_req *req = (const struct ixos_net6_dgram_req *)(uintptr_t)a1;
        int64_t prc = net6_policy_check(req->ip6, req->port, false);
        if (prc < 0) return prc;

        struct sockaddr_in6 sin6;
        memset(&sin6, 0, sizeof(sin6));
        sin6.sin6_family = AF_INET6;
        sin6.sin6_port   = htons((uint16_t)req->port);
        net6_words_to_in6(req->ip6, &sin6.sin6_addr);
        uint8_t dummy = 0;
        const void *buf = (a2 != 0ULL) ? (const void *)(uintptr_t)a2 : (const void *)&dummy;

        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        int fd = net_get_fd_locked(req->sock_handle);
        if (fd < 0) {
            pthread_mutex_unlock(&G.net_mu);
            return -EBADF;
        }
        ssize_t n;
        do {
            n = sendto(fd, buf, (size_t)a3, MSG_NOSIGNAL | MSG_DONTWAIT,
                       (const struct sockaddr *)&sin6, sizeof(sin6));
        } while (n < 0 && errno == EINTR);
        int e = errno;
        pthread_mutex_unlock(&G.net_mu);
        return (n < 0) ? (int64_t)(-e) : (int64_t)n;
    } else if (op == IXOS_IO_NET_UDP6_RECVFROM) {
        if (a1 == 0ULL || (a3 > 0ULL && a2 == 0ULL)) return -EINVAL;
        if (a3 > SLAB_BYTES) a3 = SLAB_BYTES;
        struct ixos_net6_dgram_req *req = (struct ixos_net6_dgram_req *)(uintptr_t)a1;
        struct sockaddr_in6 sin6;
        socklen_t slen = sizeof(sin6);
        memset(&sin6, 0, sizeof(sin6));
        uint8_t dummy = 0;
        void *buf = (a2 != 0ULL) ? (void *)(uintptr_t)a2 : (void *)&dummy;

        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        int fd = net_get_fd_locked(req->sock_handle);
        if (fd < 0) {
            pthread_mutex_unlock(&G.net_mu);
            return -EBADF;
        }
        ssize_t n;
        do {
            n = recvfrom(fd, buf, (size_t)a3, MSG_DONTWAIT,
                         (struct sockaddr *)&sin6, &slen);
        } while (n < 0 && errno == EINTR);
        int e = errno;
        pthread_mutex_unlock(&G.net_mu);
        if (n < 0) return (int64_t)(-e);
        net6_in6_to_words(&sin6.sin6_addr, req->ip6);
        req->port = (uint64_t)ntohs(sin6.sin6_port);
        return (int64_t)n;
    } else if (op == IXOS_IO_NET_RX_DMA_RECV) {
        if (!G.slab_pool || !G.slab_rw_owner || G.num_slabs == 0ULL || a2 == 0ULL) return -EFAULT;
        uint64_t pool_lo = (uint64_t)(uintptr_t)G.slab_pool;
        uint64_t pool_hi = pool_lo + G.num_slabs * SLAB_BYTES;
        if (a2 < pool_lo || a2 >= pool_hi) return -EFAULT;
        uint64_t slab_idx = (a2 - pool_lo) / SLAB_BYTES;
        uint64_t slab_off = (a2 - pool_lo) & (SLAB_BYTES - 1ULL);
        if (a3 > SLAB_BYTES || a3 > SLAB_BYTES - slab_off) return -EFAULT;
        /* Verify the destination slab is privately writable-owned by `sip_id`. */
        if (__atomic_load_n(&G.slab_rw_owner[slab_idx], __ATOMIC_ACQUIRE) != sip_id) {
            return -EPERM;
        }

        pthread_mutex_lock(&G.net_mu);
        if (!net_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        if (__atomic_load_n(&G.slab_rw_owner[slab_idx], __ATOMIC_ACQUIRE) != sip_id) {
            pthread_mutex_unlock(&G.net_mu);
            return -EPERM;
        }
        int fd = net_get_fd_locked(a1);
        if (fd < 0) {
            pthread_mutex_unlock(&G.net_mu);
            return -EBADF;
        }
        ssize_t n;
        do {
            n = recvfrom(fd, (void *)(uintptr_t)a2, (size_t)a3, MSG_DONTWAIT, NULL, NULL);
        } while (n < 0 && errno == EINTR);
        int e = errno;
        pthread_mutex_unlock(&G.net_mu);
        return (n < 0) ? (int64_t)(-e) : (int64_t)n;
    }
    return -ENOSYS;
}

/* ---------- Stage 1 Capability-Confined GPU Hardware Bridge ---------- */

static void gpu_info_reset_sw(struct ixos_gpu_dev_info *info) {
    memset(info, 0, sizeof(*info));
    info->backend_kind       = IXOS_GPU_BACKEND_SW;
    info->has_drm_fd         = 0ULL;
    info->drm_major          = 0ULL;
    info->drm_minor          = 0ULL;
    info->max_vram_bytes     = 16ULL * 1024ULL * 1024ULL;
    info->max_workgroup_size = 256ULL;
    info->caps_mask          = IXOS_GPU_CAP_COMPUTE_SW;
    snprintf(info->driver_name, sizeof(info->driver_name), "%s", "ixos-sw-simt");
}

static void gpu_unmap_all_bos(void) {
    pthread_mutex_lock(&G.gpu_mmap_lock);
    for (int i = 0; i < MAX_GPU_MMAPS; i++) {
        if (G.gpu_mmaps[i].in_use) {
            if (G.gpu_mmaps[i].addr && G.gpu_mmaps[i].len > 0) {
                (void)munmap(G.gpu_mmaps[i].addr, G.gpu_mmaps[i].len);
            }
            G.gpu_mmaps[i].addr   = NULL;
            G.gpu_mmaps[i].len    = 0;
            G.gpu_mmaps[i].in_use = 0;
        }
    }
    pthread_mutex_unlock(&G.gpu_mmap_lock);
}

static inline bool gpu_is_holder_authorized(uint64_t sip_id) {
    uint64_t holder = __atomic_load_n(&G.gpu_holder_sip, __ATOMIC_ACQUIRE);
    return holder != UINT64_MAX && holder == sip_id;
}

static int64_t handle_sip_gpu_io(uint64_t sip_id, uint64_t op,
                                 uint64_t a1, uint64_t a2, uint64_t a3) {
    /* Monitor-enforced capability gate: ONLY the unique `gpuHolder` SIP may touch GPU I/O! */
    if (!gpu_is_holder_authorized(sip_id)) return -EPERM;

    if (op == IXOS_IO_GPU_INFO) {
        (void)a1;
        if (a2 == 0ULL || a3 < sizeof(struct ixos_gpu_dev_info)) return -EINVAL;
        memcpy((void *)(uintptr_t)a2, &G.gpu_info, sizeof(G.gpu_info));
        return 0;
    } else if (op == IXOS_IO_GPU_DRM_GET_CAP) {
        if (G.gpu_dev_fd < 0) return -19; /* -ENODEV */
        if (a2 == 0ULL || a3 < sizeof(uint64_t)) return -EINVAL;
        struct ixos_drm_get_cap cap;
        cap.capability = a1;
        cap.value = 0ULL;
        if (ioctl(G.gpu_dev_fd, IXOS_DRM_IOCTL_GET_CAP, &cap) < 0) {
            return (int64_t)(-errno);
        }
        *(uint64_t *)(uintptr_t)a2 = cap.value;
        return 0;
    } else if (op == IXOS_IO_GPU_DRM_IOCTL) {
        if (G.gpu_dev_fd < 0) return -19; /* -ENODEV */
        uint64_t expected = ixos_gpu_drm_ioctl_expected_size(a1, G.gpu_info.backend_kind);
        if (expected == 0ULL) return -EPERM;
        if (a2 == 0ULL || a3 < expected) return -EINVAL;
        int rc = ioctl(G.gpu_dev_fd, (unsigned long)a1, (void *)(uintptr_t)a2);
        return (rc < 0) ? (int64_t)(-errno) : (int64_t)rc;
    } else if (op == IXOS_IO_GPU_MMAP_BO) {
        (void)a1;
        if (G.gpu_dev_fd < 0) return -19; /* -ENODEV */
        if (a2 == 0ULL || a3 < sizeof(struct ixos_gpu_mmap_req)) return -EINVAL;
        struct ixos_gpu_mmap_req *req = (struct ixos_gpu_mmap_req *)(uintptr_t)a2;
        uint64_t offset   = req->offset;
        uint64_t length   = req->length;
        uint64_t req_prot = req->prot;
        req->out_addr     = 0ULL;

        if (length == 0ULL || length > IXOS_GPU_MMAP_MAX_BYTES) return -EINVAL;
        if ((offset & 4095ULL) != 0ULL ||
            offset > 0x7FFFFFFFFFFFF000ULL - length) {
            return -EINVAL;
        }
        /* Strictly restrict protection to PROT_READ or PROT_READ|PROT_WRITE (NEVER PROT_EXEC). */
        int mmap_prot = 0;
        if (req_prot == (uint64_t)PROT_READ) {
            mmap_prot = PROT_READ;
        } else if (req_prot == (uint64_t)(PROT_READ | PROT_WRITE)) {
            mmap_prot = PROT_READ | PROT_WRITE;
        } else {
            return -EINVAL;
        }

        pthread_mutex_lock(&G.gpu_mmap_lock);
        if (!gpu_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.gpu_mmap_lock);
            return -EPERM;
        }
        int dev_fd = G.gpu_dev_fd;
        if (dev_fd < 0) {
            pthread_mutex_unlock(&G.gpu_mmap_lock);
            return -19; /* -ENODEV */
        }
        int slot_idx = -1;
        for (int i = 0; i < MAX_GPU_MMAPS; i++) {
            if (!G.gpu_mmaps[i].in_use) {
                slot_idx = i;
                break;
            }
        }
        if (slot_idx < 0) {
            pthread_mutex_unlock(&G.gpu_mmap_lock);
            return -ENOMEM;
        }
        void *mapped = mmap(NULL, (size_t)length, mmap_prot, MAP_SHARED,
                            dev_fd, (off_t)offset);
        if (mapped == MAP_FAILED) {
            pthread_mutex_unlock(&G.gpu_mmap_lock);
            return -ENOMEM;
        }
        G.gpu_mmaps[slot_idx].addr   = mapped;
        G.gpu_mmaps[slot_idx].len    = (size_t)length;
        G.gpu_mmaps[slot_idx].in_use = 1;
        pthread_mutex_unlock(&G.gpu_mmap_lock);

        req->out_addr = (uint64_t)(uintptr_t)mapped;
        return 0;
    } else if (op == IXOS_IO_GPU_MUNMAP_BO) {
        (void)a2;
        (void)a3;
        if (a1 == 0ULL) return -ENOENT;
        void *target = (void *)(uintptr_t)a1;
        pthread_mutex_lock(&G.gpu_mmap_lock);
        if (!gpu_is_holder_authorized(sip_id)) {
            pthread_mutex_unlock(&G.gpu_mmap_lock);
            return -EPERM;
        }
        for (int i = 0; i < MAX_GPU_MMAPS; i++) {
            if (G.gpu_mmaps[i].in_use && G.gpu_mmaps[i].addr == target) {
                size_t len = G.gpu_mmaps[i].len;
                (void)munmap(target, len);
                G.gpu_mmaps[i].addr   = NULL;
                G.gpu_mmaps[i].len    = 0;
                G.gpu_mmaps[i].in_use = 0;
                pthread_mutex_unlock(&G.gpu_mmap_lock);
                return 0;
            }
        }
        pthread_mutex_unlock(&G.gpu_mmap_lock);
        return -ENOENT;
    }
    return -ENOSYS;
}

/* Handle `ixos_io` locally on worker core without stalling the Monitor thread. */
static int64_t handle_sip_io(uint64_t sip_id, uint64_t core_id,
                             uint64_t op, uint64_t fd, uint64_t buf_ptr, uint64_t len) {
    if (op >= IXOS_IO_FS_STAT && op <= IXOS_IO_FS_RENAME) {
        return handle_sip_fs_io(sip_id, op, fd, buf_ptr, len);
    }
    if ((op >= IXOS_IO_GPU_INFO && op <= IXOS_IO_GPU_DRM_IOCTL) ||
        op == IXOS_IO_GPU_MMAP_BO || op == IXOS_IO_GPU_MUNMAP_BO) {
        return handle_sip_gpu_io(sip_id, op, fd, buf_ptr, len);
    }
    if (op >= IXOS_IO_NET_INFO && op <= IXOS_IO_NET_RX_DMA_RECV &&
        op != IXOS_IO_NET_PIN_SLAB && op != IXOS_IO_NET_UNPIN_SLAB) {
        return handle_sip_net_io(sip_id, op, fd, buf_ptr, len);
    }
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
    } else if (op == IXOS_IO_READ_STORE || op == IXOS_IO_READ_STORE_AT) {
        /* Read a flat filename strictly inside `G.store_dir` (no '/', no '..'), optionally at offset. */
        if (G.store_dir[0] == '\0' || fd == 0 || buf_ptr == 0 || len == 0) return -ENOENT;
        const char *rel = NULL;
        uint64_t off = 0;
        if (op == IXOS_IO_READ_STORE_AT) {
            const struct ixos_store_read_req *sr = (const struct ixos_store_read_req *)(uintptr_t)fd;
            rel = sr->name;
            off = sr->offset;
            if (!rel) return -EINVAL;
        } else {
            rel = (const char *)(uintptr_t)fd;
        }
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
        if (off > (uint64_t)INT64_MAX - len) { close(f); return -EINVAL; }
        size_t got = 0;
        while (got < (size_t)len) {
            ssize_t r = pread(f, (uint8_t *)(uintptr_t)buf_ptr + got,
                              (size_t)len - got, (off_t)(off + (uint64_t)got));
            if (r < 0) {
                if (errno == EINTR) continue;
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
        bool retry_recv_any = slot->pending_recv_any;
        bool debt_pending = slot->fuel_debt_pending;
        uint64_t r_chan = slot->recv_chan;
        uint64_t r_cls  = slot->recv_cls;
        uint64_t r_out  = slot->recv_out_ptr;
        uint64_t ra_cids[64];
        uint64_t ra_ncids = slot->recv_any_ncids;
        uint64_t ra_cls   = slot->recv_any_cls;
        uint64_t ra_ocid  = slot->recv_any_out_cid;
        uint64_t ra_omsg  = slot->recv_any_out_msg;
        if (retry_recv_any && ra_ncids > 0 && ra_ncids <= 64) {
            memcpy(ra_cids, slot->recv_any_cids, (size_t)ra_ncids * sizeof(uint64_t));
        }
        pthread_mutex_unlock(&G.sip_lock);

        /* Deficit round-robin debt carry: if a heavy block overshot multiple quanta
         * (`fuel - cost + quantum <= 0`), pay down one quantum per turn before resuming! */
        if (debt_pending) {
            SipFrame *df = (SipFrame *)(uintptr_t)sip_rsp;
            bool still_debt = false;
            if (df->r15 >= 64ULL) {
                uint64_t ctx_base = df->r15 - 64ULL;
                uint64_t pool_lo  = (uint64_t)(uintptr_t)G.slab_pool;
                uint64_t pool_hi  = pool_lo + G.num_slabs * SLAB_BYTES;
                if (ctx_base >= pool_lo && ctx_base + SLAB_BYTES <= pool_hi) {
                    int64_t *fuel_ptr = (int64_t *)(uintptr_t)(df->r15 - 16ULL);
                    int64_t next = *fuel_ptr + (int64_t)G.fuel_quantum;
                    *fuel_ptr = next;
                    if (next <= 0) still_debt = true;
                }
            }
            pthread_mutex_lock(&G.sip_lock);
            slot->fuel_debt_pending = still_debt;
            pthread_mutex_unlock(&G.sip_lock);
            if (still_debt) {
                rpc_call(REQ_YIELD, w->core_id, sip_id, 0, 0, 0, 0, 0, 0, NULL, 0,
                         NULL, NULL, NULL, NULL, NULL);
                continue;
            }
        }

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
            if (st_code == 0 && mk == IXOS_MSG_OWNED) {
                uint64_t sb = (mh < G.num_slabs && G.slab_pool)
                                  ? (uint64_t)(uintptr_t)(G.slab_pool + mh * SLAB_BYTES)
                                  : (mv & ~(SLAB_BYTES - 1ULL));
                slab_owner_set_base(sb, sip_id);
            }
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

        /* If SIP was parked in blockedRecvAny and just woke up, retry recvAny! */
        if (retry_recv_any) {
            int64_t st_code = 0;
            uint64_t r0 = 0, r1 = 0, r2 = 0;
            rpc_call(REQ_IPC_RECV_ANY, w->core_id, sip_id,
                     ra_cls, 0, 0, 0, 0, 0,
                     (const uint8_t *)ra_cids, (size_t)(ra_ncids * 8ULL),
                     &st_code, &r0, &r1, &r2, NULL);
            if (st_code == 1) {
                continue;
            }
            SipFrame *f = (SipFrame *)(uintptr_t)sip_rsp;
            if (st_code == 0) {
                if ((r0 & 0xFFULL) == IXOS_MSG_OWNED) {
                    uint64_t sb = (r2 < G.num_slabs && G.slab_pool)
                                      ? (uint64_t)(uintptr_t)(G.slab_pool + r2 * SLAB_BYTES)
                                      : (r1 & ~(SLAB_BYTES - 1ULL));
                    slab_owner_set_base(sb, sip_id);
                }
                if (ra_ocid != 0) *(uint64_t *)(uintptr_t)ra_ocid = (r0 >> 8);
                if (ra_omsg != 0) {
                    struct ixos_msg *m = (struct ixos_msg *)(uintptr_t)ra_omsg;
                    m->kind = r0 & 0xFFULL;
                    m->value = r1;
                    m->handle = r2;
                }
            } else if (st_code == -104) {
                if (ra_ocid != 0) *(uint64_t *)(uintptr_t)ra_ocid = r0;
            }
            f->stub_or_ret = (uint64_t)st_code;
            pthread_mutex_lock(&G.sip_lock);
            slot->pending_recv_any = false;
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
            if (!still_active) {
                slot->pending_spawn_cap_mask = 0ULL;
                if (slot->stack_mmap) {
                    munmap(slot->stack_mmap, slot->stack_mmap_len);
                    slot->stack_mmap = NULL;
                    slot->stack_mmap_len = 0;
                }
            }
            pthread_mutex_unlock(&G.sip_lock);
            if (!still_active) {
                keep_running = false;
                break;
            }

            switch (stub_id) {
            case 0: { /* ixos_yield() */
                /* Signed debt-carrying fuel refill on `[r15 - 16]` (`fuelRemaining`):
                 *   - ONLY for IxCC SIPs (`slot->is_ixcc`) whose `%r15` points at THIS SIP's
                 *     64 KiB-aligned IxCC `ctx` (`ctx_base + 64`), never C SIPs using `%r15`
                 *     as a general-purpose callee-saved register!
                 *   - fuel-exhausted safepoint (`rem <= 0`): carry negative overshoot debt
                 *     forward (`next = rem + quantum`), skipping turns while `next <= 0`;
                 *   - manual voluntary yield (`rem > 0`): grant a fresh quantum. */
                bool debt_pending = false;
                if (slot->is_ixcc && frame->r15 >= 64ULL) {
                    uint64_t ctx_base = frame->r15 - 64ULL;
                    uint64_t pool_lo  = (uint64_t)(uintptr_t)G.slab_pool;
                    uint64_t pool_hi  = pool_lo + G.num_slabs * SLAB_BYTES;
                    bool own_ctx = (ctx_base == slot->region_base) ||
                                   (slot->entry_kind == 1ULL &&
                                    ctx_base >= pool_lo && ctx_base + SLAB_BYTES <= pool_hi &&
                                    ((ctx_base - pool_lo) & (SLAB_BYTES - 1ULL)) == 0ULL &&
                                    *(const uint64_t *)(uintptr_t)(ctx_base + 40ULL) == ctx_base);
                    if (own_ctx) {
                        int64_t *fuel_ptr = (int64_t *)(uintptr_t)(ctx_base + 48ULL);
                        int64_t rem = *fuel_ptr;
                        if (rem <= 0) {
                            int64_t next = rem + (int64_t)G.fuel_quantum;
                            *fuel_ptr = next;
                            if (next <= 0) debt_pending = true;
                        } else {
                            *fuel_ptr = (int64_t)G.fuel_quantum;
                        }
                    }
                }
                frame->stub_or_ret = 0;
                pthread_mutex_lock(&G.sip_lock);
                slot->saved_rsp = sip_rsp;
                slot->fuel_debt_pending = debt_pending;
                pthread_mutex_unlock(&G.sip_lock);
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
                if (st_code == 0) slab_owner_set_base(base, sip_id);
                frame->stub_or_ret = (st_code == 0) ? base : 0ULL;
                break;
            }
            case 2: { /* ixos_slab_free(base) */
                int64_t st_code = 0;
                rpc_call(REQ_SLAB_FREE, w->core_id, sip_id, frame->rdi, 0, 0, 0, 0, 0, NULL, 0,
                         &st_code, NULL, NULL, NULL, NULL);
                if (st_code == 0) slab_owner_clear_if(frame->rdi, sip_id);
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
                    if (st_code == 0 && frame->rsi == IXOS_MSG_OWNED) {
                        slab_owner_clear_if(frame->rdx, sip_id);
                    }
                }
                frame->stub_or_ret = (uint64_t)st_code;
                break;
            }
            case 4: { /* ixos_ipc_recv(chan, recv_cls, out_msg_ptr) */
                /* Publish saved frame & recv descriptor BEFORE REQ_IPC_RECV: once the Monitor
                 * parks this SIP in blockedRecv, another core may send on `chan`, wake this
                 * SIP, and dispatch it BEFORE our rpc_call returns! */
                uint64_t r_chan = frame->rdi;
                uint64_t r_cls  = frame->rsi;
                uint64_t r_out  = frame->rdx;
                pthread_mutex_lock(&G.sip_lock);
                slot->saved_rsp = sip_rsp;
                slot->pending_recv = true;
                slot->recv_chan = r_chan;
                slot->recv_cls  = r_cls;
                slot->recv_out_ptr = r_out;
                pthread_mutex_unlock(&G.sip_lock);

                int64_t st_code = 0;
                uint64_t mk = 0, mv = 0, mh = 0;
                rpc_call(REQ_IPC_RECV, w->core_id, sip_id,
                         r_chan, r_cls, 0, 0, 0, 0, NULL, 0,
                         &st_code, &mk, &mv, &mh, NULL);
                if (st_code == 1) {
                    /* Parked in blockedRecv: slot was already published; do not touch it! */
                    keep_running = false;
                } else {
                    pthread_mutex_lock(&G.sip_lock);
                    slot->pending_recv = false;
                    pthread_mutex_unlock(&G.sip_lock);
                    if (st_code == 0 && mk == IXOS_MSG_OWNED) {
                        uint64_t sb = (mh < G.num_slabs && G.slab_pool)
                                          ? (uint64_t)(uintptr_t)(G.slab_pool + mh * SLAB_BYTES)
                                          : (mv & ~(SLAB_BYTES - 1ULL));
                        slab_owner_set_base(sb, sip_id);
                    }
                    if (st_code == 0 && r_out != 0) {
                        struct ixos_msg *m = (struct ixos_msg *)(uintptr_t)r_out;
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
                    if (st_code == 0) slab_owner_clear_if(frame->rdi, sip_id);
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
                if (frame->rdi == IXOS_IO_DROP_CAPS) {
                    int64_t st_code = -1;
                    uint64_t rem_mask = 0;
                    rpc_call(REQ_DROP_CAPS, w->core_id, sip_id, frame->rsi, 0, 0, 0, 0, 0,
                             NULL, 0, &st_code, &rem_mask, NULL, NULL, NULL);
                    frame->stub_or_ret = (st_code == 0) ? rem_mask : (uint64_t)st_code;
                    break;
                }
                if (frame->rdi == IXOS_IO_MONITOR_STATS) {
                    int64_t st_code = -1;
                    uint64_t packed = 0;
                    rpc_call(REQ_MONITOR_STATS, w->core_id, sip_id, 0, 0, 0, 0, 0, 0,
                             NULL, 0, &st_code, &packed, NULL, NULL, NULL);
                    frame->stub_or_ret = (st_code == 0) ? packed : (uint64_t)st_code;
                    break;
                }
                if (frame->rdi == IXOS_IO_GPU_PIN_SLAB) {
                    if (!gpu_is_holder_authorized(sip_id)) {
                        frame->stub_or_ret = (uint64_t)(int64_t)(-EPERM);
                        break;
                    }
                    int64_t st_code = -1;
                    rpc_call((uint32_t)REQ_GPU_PIN_SLAB, w->core_id, sip_id,
                             frame->rdx, frame->rsi, 0, 0, 0, 0,
                             NULL, 0, &st_code, NULL, NULL, NULL, NULL);
                    if (st_code == 0) slab_owner_clear_if(frame->rdx, sip_id);
                    frame->stub_or_ret = (uint64_t)st_code;
                    break;
                }
                if (frame->rdi == IXOS_IO_GPU_UNPIN_SLAB) {
                    if (!gpu_is_holder_authorized(sip_id)) {
                        frame->stub_or_ret = (uint64_t)(int64_t)(-EPERM);
                        break;
                    }
                    int64_t st_code = -1;
                    rpc_call((uint32_t)REQ_GPU_UNPIN_SLAB, w->core_id, sip_id,
                             frame->rdx, frame->rsi, 0, 0, 0, 0,
                             NULL, 0, &st_code, NULL, NULL, NULL, NULL);
                    if (st_code == 0) slab_owner_set_base(frame->rdx, sip_id);
                    frame->stub_or_ret = (uint64_t)st_code;
                    break;
                }
                if (frame->rdi == IXOS_IO_NET_PIN_SLAB) {
                    int64_t st_code = -1;
                    rpc_call((uint32_t)REQ_NET_PIN_SLAB, w->core_id, sip_id,
                             frame->rsi, frame->rdx, 0, 0, 0, 0,
                             NULL, 0, &st_code, NULL, NULL, NULL, NULL);
                    if (st_code == 0) slab_owner_clear_if(frame->rdx, sip_id);
                    frame->stub_or_ret = (uint64_t)st_code;
                    break;
                }
                if (frame->rdi == IXOS_IO_NET_UNPIN_SLAB) {
                    int64_t st_code = -1;
                    rpc_call((uint32_t)REQ_NET_UNPIN_SLAB, w->core_id, sip_id,
                             frame->rsi, frame->rdx, 0, 0, 0, 0,
                             NULL, 0, &st_code, NULL, NULL, NULL, NULL);
                    if (st_code == 0) slab_owner_set_base(frame->rdx, sip_id);
                    frame->stub_or_ret = (uint64_t)st_code;
                    break;
                }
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
            case 12: { /* ixos_load_code(ixsip_bytes_ptr, len) or scatter-gather when len == 0 */
                int64_t st_code = -EINVAL;
                uint64_t code_id = 0;
                const uint64_t MAX_IMG = 2ULL * 1024ULL * 1024ULL;
                if (frame->rdi != 0 && frame->rsi > 0 && frame->rsi <= MAX_IMG) {
                    rpc_call(REQ_LOAD_CODE, w->core_id, sip_id, 0, 0, 0, 0, 0, 0,
                             (const uint8_t *)(uintptr_t)frame->rdi, (size_t)frame->rsi,
                             &st_code, &code_id, NULL, NULL, NULL);
                } else if (frame->rdi != 0 && frame->rsi == 0) {
                    const struct ixos_code_iovec *iov =
                        (const struct ixos_code_iovec *)(uintptr_t)frame->rdi;
                    if (iov->count >= 1 && iov->count <= 32 &&
                        iov->total_len > 0 && iov->total_len <= MAX_IMG) {
                        uint64_t sum = 0;
                        bool iov_ok = true;
                        for (uint64_t ci = 0; ci < iov->count; ci++) {
                            if (iov->chunks[ci].len > SLAB_BYTES ||
                                (iov->chunks[ci].len > 0 && iov->chunks[ci].ptr == NULL)) {
                                iov_ok = false;
                                break;
                            }
                            sum += iov->chunks[ci].len;
                        }
                        if (iov_ok && sum == iov->total_len) {
                            uint8_t *assembled = (uint8_t *)malloc((size_t)sum);
                            if (assembled) {
                                size_t pos = 0;
                                for (uint64_t ci = 0; ci < iov->count; ci++) {
                                    if (iov->chunks[ci].len > 0) {
                                        memcpy(assembled + pos, iov->chunks[ci].ptr,
                                               (size_t)iov->chunks[ci].len);
                                        pos += (size_t)iov->chunks[ci].len;
                                    }
                                }
                                rpc_call(REQ_LOAD_CODE, w->core_id, sip_id, 0, 0, 0, 0, 0, 0,
                                         assembled, pos, &st_code, &code_id, NULL, NULL, NULL);
                                free(assembled);
                            } else {
                                st_code = -ENOMEM;
                            }
                        }
                    }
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
                uint64_t cap_mask = 0ULL;
                pthread_mutex_lock(&G.sip_lock);
                cap_mask = slot->pending_spawn_cap_mask;
                slot->pending_spawn_cap_mask = 0ULL;
                pthread_mutex_unlock(&G.sip_lock);
                if (frame->rsi != 0 && nargs <= 5 && (nargs == 0 || frame->rdx != 0)) {
                    size_t plen = 32 + (size_t)nargs * sizeof(struct ixos_spawn_arg);
                    uint8_t *tmp = (uint8_t *)malloc(plen);
                    if (tmp) {
                        memcpy(tmp, (const uint8_t *)(uintptr_t)frame->rsi, 32);
                        if (nargs > 0) {
                            memcpy(tmp + 32, (const void *)(uintptr_t)frame->rdx,
                                   (size_t)nargs * sizeof(struct ixos_spawn_arg));
                        }
                        rpc_call(REQ_SPAWN_TYPED, w->core_id, sip_id,
                                 frame->rdi, nargs, cap_mask, 0, 0, 0,
                                 tmp, plen, &st_code, &child_sid, NULL, NULL, NULL);
                        if (st_code == 0 && nargs > 0) {
                            const struct ixos_spawn_arg *sargs =
                                (const struct ixos_spawn_arg *)(tmp + 32);
                            for (uint64_t ai = 0; ai < nargs; ai++) {
                                if (sargs[ai].kind == IXOS_SPAWN_ARG_OWNED) {
                                    slab_owner_transfer_if(sargs[ai].arg0, sip_id, child_sid);
                                }
                            }
                        }
                        free(tmp);
                    } else {
                        st_code = -ENOMEM;
                    }
                }
                frame->stub_or_ret = (st_code == 0) ? child_sid : (uint64_t)st_code;
                break;
            }
            case 15: { /* ixos_ipc_recv_any(cids, ncids, recv_cls, out_cid, out_msg) */
                uint64_t cids_ptr = frame->rdi;
                uint64_t ncids    = frame->rsi;
                uint64_t r_cls    = frame->rdx;
                uint64_t out_cid  = frame->rcx;
                uint64_t out_msg  = frame->r8;
                if (cids_ptr == 0 || ncids == 0 || ncids > 64) {
                    frame->stub_or_ret = (uint64_t)(-EINVAL);
                    break;
                }
                uint64_t cids_copy[64];
                memcpy(cids_copy, (const void *)(uintptr_t)cids_ptr, (size_t)ncids * 8ULL);
                /* Publish saved frame & watch set BEFORE REQ_IPC_RECV_ANY (race-free wakeup!). */
                pthread_mutex_lock(&G.sip_lock);
                slot->saved_rsp = sip_rsp;
                slot->pending_recv_any = true;
                memcpy(slot->recv_any_cids, cids_copy, (size_t)ncids * 8ULL);
                slot->recv_any_ncids   = ncids;
                slot->recv_any_cls     = r_cls;
                slot->recv_any_out_cid = out_cid;
                slot->recv_any_out_msg = out_msg;
                pthread_mutex_unlock(&G.sip_lock);

                int64_t st_code = 0;
                uint64_t r0 = 0, r1 = 0, r2 = 0;
                rpc_call(REQ_IPC_RECV_ANY, w->core_id, sip_id,
                         r_cls, 0, 0, 0, 0, 0,
                         (const uint8_t *)cids_copy, (size_t)ncids * 8ULL,
                         &st_code, &r0, &r1, &r2, NULL);
                if (st_code == 1) {
                    keep_running = false;
                } else {
                    pthread_mutex_lock(&G.sip_lock);
                    slot->pending_recv_any = false;
                    pthread_mutex_unlock(&G.sip_lock);
                    if (st_code == 0) {
                        if ((r0 & 0xFFULL) == IXOS_MSG_OWNED) {
                            uint64_t sb = (r2 < G.num_slabs && G.slab_pool)
                                              ? (uint64_t)(uintptr_t)(G.slab_pool + r2 * SLAB_BYTES)
                                              : (r1 & ~(SLAB_BYTES - 1ULL));
                            slab_owner_set_base(sb, sip_id);
                        }
                        if (out_cid != 0) *(uint64_t *)(uintptr_t)out_cid = (r0 >> 8);
                        if (out_msg != 0) {
                            struct ixos_msg *m = (struct ixos_msg *)(uintptr_t)out_msg;
                            m->kind = r0 & 0xFFULL;
                            m->value = r1;
                            m->handle = r2;
                        }
                    } else if (st_code == -104) {
                        if (out_cid != 0) *(uint64_t *)(uintptr_t)out_cid = r0;
                    }
                    frame->stub_or_ret = (uint64_t)st_code;
                }
                break;
            }
            case 16: { /* ixos_open_chan_peer(via_chan, sender_is_caller, type_addr_ptr, cap) */
                int64_t st_code = -EINVAL;
                uint64_t chan_id = 0;
                if (frame->rdx != 0) {
                    rpc_call(REQ_OPEN_CHAN_PEER, w->core_id, sip_id,
                             frame->rdi, frame->rsi, frame->rcx, 0, 0, 0,
                             (const uint8_t *)(uintptr_t)frame->rdx, 32,
                             &st_code, &chan_id, NULL, NULL, NULL);
                }
                frame->stub_or_ret = (st_code == 0) ? chan_id : (uint64_t)st_code;
                break;
            }
            case 8: /* ixos_exit(code) */
            default: {
                rpc_call(REQ_EXIT_SIP, w->core_id, sip_id, frame->rdi, 0, 0, 0, 0, 0, NULL, 0,
                         NULL, NULL, NULL, NULL, NULL);
                slab_owner_clear_all_for_sip(sip_id);
                /* Now off the SIP's stack: safe to unmap coroutine stack! */
                pthread_mutex_lock(&G.sip_lock);
                if (slot->stack_mmap) {
                    munmap(slot->stack_mmap, slot->stack_mmap_len);
                    slot->stack_mmap = NULL;
                    slot->stack_mmap_len = 0;
                }
                slot->active = false;
                slot->pending_recv = false;
                slot->pending_spawn_cap_mask = 0ULL;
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
                if (write(cfd, reply, rlen) < 0 || write(cfd, "\n", 1) < 0) {
                    /* Client disconnected before reading reply. */
                }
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
    void (*targets[17])(void) = {
        ixos_trampoline_stub_0, ixos_trampoline_stub_1, ixos_trampoline_stub_2,
        ixos_trampoline_stub_3, ixos_trampoline_stub_4, ixos_trampoline_stub_5,
        ixos_trampoline_stub_6, ixos_trampoline_stub_7, ixos_trampoline_stub_8,
        ixos_trampoline_stub_9, ixos_trampoline_stub_10, ixos_trampoline_stub_11,
        ixos_trampoline_stub_12, ixos_trampoline_stub_13, ixos_trampoline_stub_14,
        ixos_trampoline_stub_15, ixos_trampoline_stub_16
    };
    memset(page, 0x90, 4096);
    for (int i = 0; i < 17; i++) {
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

/* ========================= Pure-C Tender Core API ========================= */

uint64_t ixos_tender_nproc_c(void) {
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    return (uint64_t)(n > 0 ? n : 1);
}

bool ixos_tender_start_c(uint64_t num_cores, uint64_t num_slabs,
                         const char *sock_path, const char *store_dir,
                         uint64_t *out_window_base, uint64_t *out_pool_base) {
    signal(SIGPIPE, SIG_IGN);
    memset(&G, 0, sizeof(G));
    if (num_cores == 0) num_cores = 1;
    if (num_cores > MAX_CORES) num_cores = MAX_CORES;
    G.num_cores = num_cores;
    G.num_slabs = num_slabs;
    G.fuel_quantum = 4096ULL;
    G.mount_root_fd = -1;
    __atomic_store_n(&G.fs_holder_sip, UINT64_MAX, __ATOMIC_RELEASE);
    G.net_port_min = 1ULL;
    G.net_port_max = 65535ULL;
    __atomic_store_n(&G.net_holder_sip, UINT64_MAX, __ATOMIC_RELEASE);
    G.net_epfd = -1;
    for (int i = 0; i < MAX_NET_SOCKS; i++) {
        G.net_fds[i] = -1;
    }
    G.gpu_dev_fd = -1;
    __atomic_store_n(&G.gpu_holder_sip, UINT64_MAX, __ATOMIC_RELEASE);
    gpu_info_reset_sw(&G.gpu_info);
    G.listen_fd = -1;
    if (store_dir && store_dir[0] != '\0') {
        snprintf(G.store_dir, sizeof(G.store_dir), "%s", store_dir);
    }

    pthread_mutex_init(&G.net_mu, NULL);
    pthread_cond_init(&G.net_waiters_cv, NULL);
    pthread_mutex_init(&G.gpu_mmap_lock, NULL);
    pthread_mutex_init(&G.sip_lock, NULL);
    pthread_mutex_init(&G.mbox_lock, NULL);
    pthread_cond_init(&G.mbox_cv, NULL);
    pthread_cond_init(&G.runnable_cv, NULL);
    for (int i = 0; i < MAX_RPC_SLOTS; i++) {
        pthread_cond_init(&G.slots[i].reply_cv, NULL);
    }

    if (num_slabs > 0ULL) {
        G.slab_rw_owner = (uint64_t *)malloc((size_t)num_slabs * sizeof(uint64_t));
        if (!G.slab_rw_owner) goto fail;
        for (uint64_t i = 0; i < num_slabs; i++) {
            G.slab_rw_owner[i] = UINT64_MAX;
        }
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

    /* 2. Reserve 64 KiB-aligned shared `num_slabs * 65536` slab pool. */
    size_t want_pool = (size_t)(num_slabs * SLAB_BYTES);
    void *raw_pool = mmap(NULL, want_pool + (size_t)SLAB_BYTES, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw_pool == MAP_FAILED) goto fail;
    uintptr_t raw_u = (uintptr_t)raw_pool;
    uintptr_t aligned_u = (raw_u + (uintptr_t)(SLAB_BYTES - 1ULL)) &
                          ~(uintptr_t)(SLAB_BYTES - 1ULL);
    size_t lead = (size_t)(aligned_u - raw_u);
    size_t trail = (size_t)SLAB_BYTES - lead;
    if (lead > 0) (void)munmap(raw_pool, lead);
    if (trail > 0) (void)munmap((void *)(aligned_u + want_pool), trail);
    G.slab_pool = (uint8_t *)aligned_u;

    /* 3. Bind Unix domain socket for `ixosctl`. */
    if (!sock_path || sock_path[0] == '\0') goto fail;
    size_t spath_len = strlen(sock_path);
    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    if (spath_len >= sizeof(addr.sun_path) || spath_len >= sizeof(G.socket_path)) goto fail;
    memcpy(G.socket_path, sock_path, spath_len + 1);
    unlink(G.socket_path);
    G.listen_fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (G.listen_fd < 0) goto fail;
    addr.sun_family = AF_UNIX;
    memcpy(addr.sun_path, G.socket_path, spath_len + 1);
    if (bind(G.listen_fd, (struct sockaddr *)&addr, sizeof(addr)) != 0) goto fail;
    if (listen(G.listen_fd, 64) != 0) goto fail;

    /* 4. Launch K worker OS threads (1 per core) + 1 control-plane thread. */
    for (uint64_t i = 0; i < G.num_cores; i++) {
        G.workers[i].core_id = i;
        if (pthread_create(&G.workers[i].thread, NULL, worker_thread_main, &G.workers[i]) != 0)
            goto fail;
    }
    if (pthread_create(&G.ctl_thread, NULL, ctl_thread_main, NULL) != 0) goto fail;

    if (out_window_base) *out_window_base = (uint64_t)(uintptr_t)G.code_window;
    if (out_pool_base)   *out_pool_base   = (uint64_t)(uintptr_t)G.slab_pool;
    return true;

fail:
    free(G.slab_rw_owner);
    G.slab_rw_owner = NULL;
    if (out_window_base) *out_window_base = 0;
    if (out_pool_base)   *out_pool_base   = 0;
    return false;
}

void ixos_tender_set_fuel_quantum_c(uint64_t quantum) {
    G.fuel_quantum = (quantum > 0ULL) ? quantum : 1ULL;
}

bool ixos_tender_set_mount_c(const char *mount_dir, bool read_only) {
    if (!mount_dir || mount_dir[0] == '\0') return false;
    int fd = open(mount_dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (fd < 0) return false;
    if (G.mount_root_fd >= 0) close(G.mount_root_fd);
    G.mount_root_fd = fd;
    G.mount_ro = read_only;
    return true;
}

void ixos_tender_set_fs_holder_c(bool has_holder, uint64_t sip_id) {
    uint64_t val = (has_holder && sip_id != UINT64_MAX) ? sip_id : UINT64_MAX;
    __atomic_store_n(&G.fs_holder_sip, val, __ATOMIC_RELEASE);
}

bool ixos_tender_set_net_config_c(bool enabled, bool allow_external,
                                  uint64_t port_min, uint64_t port_max) {
    if (enabled && (port_min > port_max || port_max > 65535ULL)) {
        return false;
    }
    pthread_mutex_lock(&G.net_mu);
    if (!enabled) {
        __atomic_store_n(&G.net_enabled, false, __ATOMIC_RELEASE);
        net_close_all_fds_locked();
        G.net_allow_external = false;
    } else {
        G.net_allow_external = allow_external;
        G.net_port_min       = port_min;
        G.net_port_max       = port_max;
        __atomic_store_n(&G.net_enabled, true, __ATOMIC_RELEASE);
    }
    pthread_mutex_unlock(&G.net_mu);
    return true;
}

void ixos_tender_set_net_holder_c(bool has_holder, uint64_t sip_id) {
    pthread_mutex_lock(&G.net_mu);
    uint64_t prev = __atomic_load_n(&G.net_holder_sip, __ATOMIC_ACQUIRE);
    uint64_t next = (has_holder && sip_id != UINT64_MAX) ? sip_id : UINT64_MAX;
    if (next == UINT64_MAX || (prev != UINT64_MAX && prev != next)) {
        __atomic_store_n(&G.net_holder_sip, UINT64_MAX, __ATOMIC_RELEASE);
        net_close_all_fds_locked();
    }
    __atomic_store_n(&G.net_holder_sip, next, __ATOMIC_RELEASE);
    pthread_mutex_unlock(&G.net_mu);
}

int ixos_tender_set_gpu_dev_c(const char *dev_path) {
    gpu_unmap_all_bos();
    if (G.gpu_dev_fd >= 0) {
        close(G.gpu_dev_fd);
        G.gpu_dev_fd = -1;
    }
    gpu_info_reset_sw(&G.gpu_info);
    if (!dev_path || dev_path[0] == '\0' || strcmp(dev_path, "sw") == 0) {
        return 0;
    }
    int fd = -1;
    if (strcmp(dev_path, "auto") == 0) {
        static const char *const auto_paths[] = {
            "/dev/dri/renderD128",
            "/dev/dri/renderD129",
            "/dev/dri/card0",
        };
        for (size_t i = 0; i < sizeof(auto_paths) / sizeof(auto_paths[0]); i++) {
            fd = open(auto_paths[i], O_RDWR | O_CLOEXEC);
            if (fd < 0) {
                fd = open(auto_paths[i], O_RDONLY | O_CLOEXEC);
            }
            if (fd >= 0) break;
        }
        if (fd < 0) {
            return 0; /* Clean fallback to SW SIMT mode when no DRM node can be opened. */
        }
    } else {
        fd = open(dev_path, O_RDWR | O_CLOEXEC);
        if (fd < 0) {
            fd = open(dev_path, O_RDONLY | O_CLOEXEC);
        }
        if (fd < 0) return -1;
    }

    G.gpu_dev_fd = fd;
    G.gpu_info.has_drm_fd = 1ULL;
    G.gpu_info.backend_kind = IXOS_GPU_BACKEND_DRM_GENERIC;

    char name_buf[32];
    memset(name_buf, 0, sizeof(name_buf));
    struct ixos_drm_version ver;
    memset(&ver, 0, sizeof(ver));
    ver.name_len = sizeof(name_buf) - 1;
    ver.name     = name_buf;
    if (ioctl(fd, IXOS_DRM_IOCTL_VERSION, &ver) == 0) {
        size_t copy_len = (size_t)ver.name_len;
        if (copy_len >= sizeof(name_buf)) copy_len = sizeof(name_buf) - 1;
        name_buf[copy_len] = '\0';
        name_buf[sizeof(name_buf) - 1] = '\0';
        snprintf(G.gpu_info.driver_name, sizeof(G.gpu_info.driver_name), "%s", name_buf);
        G.gpu_info.drm_major = (ver.version_major >= 0) ? (uint64_t)ver.version_major : 0ULL;
        G.gpu_info.drm_minor = (ver.version_minor >= 0) ? (uint64_t)ver.version_minor : 0ULL;
        if (strcmp(name_buf, "amdgpu") == 0) {
            G.gpu_info.backend_kind = IXOS_GPU_BACKEND_DRM_AMDGPU;
        } else if (strcmp(name_buf, "nouveau") == 0) {
            G.gpu_info.backend_kind = IXOS_GPU_BACKEND_DRM_NOUVEAU;
        } else if (strcmp(name_buf, "xe") == 0) {
            G.gpu_info.backend_kind = IXOS_GPU_BACKEND_DRM_XE;
        } else if (strcmp(name_buf, "virtio_gpu") == 0) {
            G.gpu_info.backend_kind = IXOS_GPU_BACKEND_DRM_VIRTGPU;
        } else {
            G.gpu_info.backend_kind = IXOS_GPU_BACKEND_DRM_GENERIC;
        }
    }

    static const struct { uint64_t drm_cap; uint64_t mask_bit; } drm_caps[] = {
        { IXOS_DRM_CAP_DUMB_BUFFER,      IXOS_GPU_CAP_DRM_DUMB },
        { IXOS_DRM_CAP_PRIME,            IXOS_GPU_CAP_DRM_PRIME },
        { IXOS_DRM_CAP_SYNCOBJ,          IXOS_GPU_CAP_DRM_SYNCOBJ },
        { IXOS_DRM_CAP_SYNCOBJ_TIMELINE, IXOS_GPU_CAP_DRM_TIMELINE },
    };
    G.gpu_info.caps_mask |= IXOS_GPU_CAP_COMPUTE_SW;
    for (size_t i = 0; i < sizeof(drm_caps) / sizeof(drm_caps[0]); i++) {
        struct ixos_drm_get_cap cap;
        cap.capability = drm_caps[i].drm_cap;
        cap.value = 0ULL;
        if (ioctl(fd, IXOS_DRM_IOCTL_GET_CAP, &cap) == 0 && cap.value != 0ULL) {
            G.gpu_info.caps_mask |= drm_caps[i].mask_bit;
        }
    }
    return 0;
}

void ixos_tender_set_gpu_holder_c(int has_holder, uint64_t sip_id) {
    uint64_t prev = __atomic_load_n(&G.gpu_holder_sip, __ATOMIC_ACQUIRE);
    uint64_t next = (has_holder && sip_id != UINT64_MAX) ? sip_id : UINT64_MAX;
    if (next == UINT64_MAX) {
        __atomic_store_n(&G.gpu_holder_sip, UINT64_MAX, __ATOMIC_RELEASE);
        gpu_unmap_all_bos();
    } else {
        if (prev != UINT64_MAX && prev != next) {
            __atomic_store_n(&G.gpu_holder_sip, UINT64_MAX, __ATOMIC_RELEASE);
            gpu_unmap_all_bos();
        }
        __atomic_store_n(&G.gpu_holder_sip, next, __ATOMIC_RELEASE);
    }
}

void ixos_tender_next_req_c(IxosTenderReq *out) {
    pthread_mutex_lock(&G.mbox_lock);
    while (!G.q_head) {
        pthread_cond_wait(&G.mbox_cv, &G.mbox_lock);
    }
    RpcSlot *slot = G.q_head;
    G.q_head = slot->next;
    if (!G.q_head) G.q_tail = NULL;
    slot->next = NULL;

    out->req_id  = slot->req_id;
    out->kind    = slot->kind;
    out->core_id = slot->core_id;
    out->sip_id  = slot->sip_id;
    out->a0      = slot->a0;
    out->a1      = slot->a1;
    out->a2      = slot->a2;
    out->a3      = slot->a3;
    out->a4      = slot->a4;
    out->a5      = slot->a5;
    if (slot->payload && slot->payload_len > 0) {
        uint8_t *copy = (uint8_t *)malloc(slot->payload_len);
        if (copy) {
            memcpy(copy, slot->payload, slot->payload_len);
            out->payload     = copy;
            out->payload_len = slot->payload_len;
        } else {
            out->payload     = NULL;
            out->payload_len = 0;
        }
    } else {
        out->payload     = NULL;
        out->payload_len = 0;
    }
    pthread_mutex_unlock(&G.mbox_lock);
}

void ixos_tender_reply_c(uint64_t req_id, int64_t status,
                         uint64_t r0, uint64_t r1, uint64_t r2,
                         const char *text, bool wake_workers) {
    pthread_mutex_lock(&G.mbox_lock);
    for (int i = 0; i < MAX_RPC_SLOTS; i++) {
        if (G.slots[i].in_use && G.slots[i].req_id == req_id) {
            G.slots[i].resp_status = status;
            G.slots[i].resp_r0 = r0;
            G.slots[i].resp_r1 = r1;
            G.slots[i].resp_r2 = r2;
            if (text && text[0] != '\0') G.slots[i].resp_text = strdup(text);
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
}

uint64_t ixos_tender_next_load_base_c(void) {
    return (uint64_t)(uintptr_t)(G.code_window + G.code_bump);
}

bool ixos_tender_map_module_c(uint64_t load_base,
                              const uint8_t *text, size_t text_len,
                              const uint8_t *rodata, size_t rodata_len) {
    if ((text_len > 0 && !text) || (rodata_len > 0 && !rodata)) {
        return false;
    }
    size_t text_pages = align_up_sz(text_len, 4096);
    size_t rodata_pages = align_up_sz(rodata_len, 4096);
    size_t total = text_pages + rodata_pages;

    uint64_t expected = (uint64_t)(uintptr_t)(G.code_window + G.code_bump);
    if (load_base != expected || G.code_bump + total > CODE_WINDOW_BYTES) {
        return false;
    }

    uint8_t *dst = G.code_window + G.code_bump;
    if (mprotect(dst, total, PROT_READ | PROT_WRITE) != 0) {
        return false;
    }
    memset(dst, 0x90, text_pages);
    if (text_len > 0) {
        memcpy(dst, text, text_len);
    }
    if (rodata_pages > 0) {
        memset(dst + text_pages, 0, rodata_pages);
        if (rodata_len > 0) {
            memcpy(dst + text_pages, rodata, rodata_len);
        }
    }
    /* Enforce W^X: .text = RX, .rodata = R (non-executable, non-writable). */
    if (mprotect(dst, text_pages, PROT_READ | PROT_EXEC) != 0) {
        return false;
    }
    if (rodata_pages > 0) {
        if (mprotect(dst + text_pages, rodata_pages, PROT_READ) != 0) {
            return false;
        }
    }
    G.code_bump += total;
    return true;
}

void ixos_tender_slab_protect_c(uint64_t slab_idx, uint64_t prot_mode, bool scrub) {
    if (slab_idx < G.num_slabs && G.slab_pool) {
        if (G.slab_rw_owner && (prot_mode != IXOS_PROT_RW || scrub)) {
            __atomic_store_n(&G.slab_rw_owner[slab_idx], UINT64_MAX, __ATOMIC_RELEASE);
        }
        uint8_t *addr = G.slab_pool + slab_idx * SLAB_BYTES;
        if (scrub) {
            (void)mprotect(addr, SLAB_BYTES, PROT_READ | PROT_WRITE);
            memset(addr, 0, SLAB_BYTES);
        }
        int prot = PROT_NONE;
        if (prot_mode == IXOS_PROT_READ) prot = PROT_READ;
        else if (prot_mode == IXOS_PROT_RW) prot = PROT_READ | PROT_WRITE;
        (void)mprotect(addr, SLAB_BYTES, prot);
    }
}

#ifndef IXOS_TENDER_NO_LEAN
/* ========================= Lean FFI Exports ========================= */

LEAN_EXPORT lean_obj_res ixos_tender_nproc(lean_obj_arg u) {
    (void)u;
    return lean_io_result_mk_ok(lean_box_uint64(ixos_tender_nproc_c()));
}

LEAN_EXPORT lean_obj_res ixos_tender_start(uint64_t num_cores, uint64_t num_slabs,
                                           b_lean_obj_arg sock_path_obj,
                                           b_lean_obj_arg store_dir_obj) {
    uint64_t win_base = 0, pool_base = 0;
    (void)ixos_tender_start_c(num_cores, num_slabs,
                              lean_string_cstr(sock_path_obj),
                              lean_string_cstr(store_dir_obj),
                              &win_base, &pool_base);
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_box_uint64(win_base));
    lean_ctor_set(pair, 1, lean_box_uint64(pool_base));
    return lean_io_result_mk_ok(pair);
}

LEAN_EXPORT lean_obj_res ixos_tender_set_fuel_quantum(uint64_t quantum) {
    ixos_tender_set_fuel_quantum_c(quantum);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixos_tender_set_mount(b_lean_obj_arg mount_dir_obj, uint8_t read_only) {
    bool ok = ixos_tender_set_mount_c(lean_string_cstr(mount_dir_obj), read_only != 0);
    return lean_io_result_mk_ok(lean_box(ok ? 1 : 0));
}

LEAN_EXPORT lean_obj_res ixos_tender_set_fs_holder(uint8_t has_holder, uint64_t sip_id) {
    ixos_tender_set_fs_holder_c(has_holder != 0, sip_id);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixos_tender_set_net_config(uint8_t enabled, uint8_t allow_external,
                                                    uint64_t port_min, uint64_t port_max) {
    bool ok = ixos_tender_set_net_config_c(enabled != 0, allow_external != 0,
                                           port_min, port_max);
    return lean_io_result_mk_ok(lean_box(ok ? 1 : 0));
}

LEAN_EXPORT lean_obj_res ixos_tender_set_net_holder(uint8_t has_holder, uint64_t sip_id) {
    ixos_tender_set_net_holder_c(has_holder != 0, sip_id);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixos_tender_set_gpu_dev(b_lean_obj_arg dev_path_obj) {
    int rc = ixos_tender_set_gpu_dev_c(lean_string_cstr(dev_path_obj));
    return lean_io_result_mk_ok(lean_box(rc == 0 ? 1 : 0));
}

LEAN_EXPORT lean_obj_res ixos_tender_set_gpu_holder(uint8_t has_holder, uint64_t sip_id) {
    ixos_tender_set_gpu_holder_c(has_holder != 0 ? 1 : 0, sip_id);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixos_tender_next_req(lean_obj_arg u) {
    (void)u;
    IxosTenderReq r;
    ixos_tender_next_req_c(&r);

    lean_object *ba = lean_alloc_sarray(1, r.payload_len, r.payload_len);
    if (r.payload && r.payload_len > 0) {
        memcpy(lean_sarray_cptr(ba), r.payload, r.payload_len);
    }
    free(r.payload);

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
    lean_ctor_set_uint64(obj, sizeof(void *) + 0,  r.req_id);
    lean_ctor_set_uint64(obj, sizeof(void *) + 8,  r.core_id);
    lean_ctor_set_uint64(obj, sizeof(void *) + 16, r.sip_id);
    lean_ctor_set_uint64(obj, sizeof(void *) + 24, r.a0);
    lean_ctor_set_uint64(obj, sizeof(void *) + 32, r.a1);
    lean_ctor_set_uint64(obj, sizeof(void *) + 40, r.a2);
    lean_ctor_set_uint64(obj, sizeof(void *) + 48, r.a3);
    lean_ctor_set_uint64(obj, sizeof(void *) + 56, r.a4);
    lean_ctor_set_uint64(obj, sizeof(void *) + 64, r.a5);
    lean_ctor_set_uint32(obj, sizeof(void *) + 72, r.kind);
    return lean_io_result_mk_ok(obj);
}

LEAN_EXPORT lean_obj_res ixos_tender_reply(uint64_t req_id, uint64_t status_u64,
                                           uint64_t r0, uint64_t r1, uint64_t r2,
                                           b_lean_obj_arg text_obj, uint8_t wake_workers) {
    ixos_tender_reply_c(req_id, (int64_t)status_u64, r0, r1, r2,
                        lean_string_cstr(text_obj), wake_workers != 0);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res ixos_tender_next_load_base(lean_obj_arg u) {
    (void)u;
    return lean_io_result_mk_ok(lean_box_uint64(ixos_tender_next_load_base_c()));
}

LEAN_EXPORT lean_obj_res ixos_tender_map_module(uint64_t load_base,
                                                b_lean_obj_arg text_ba,
                                                b_lean_obj_arg rodata_ba) {
    bool ok = ixos_tender_map_module_c(load_base,
                                       lean_sarray_cptr(text_ba), lean_sarray_size(text_ba),
                                       lean_sarray_cptr(rodata_ba), lean_sarray_size(rodata_ba));
    return lean_io_result_mk_ok(lean_box(ok ? 1 : 0));
}

LEAN_EXPORT lean_obj_res ixos_tender_slab_protect(uint64_t slab_idx, uint64_t prot_mode,
                                                  uint8_t scrub) {
    ixos_tender_slab_protect_c(slab_idx, prot_mode, scrub != 0);
    return lean_io_result_mk_ok(lean_box(0));
}
#endif /* IXOS_TENDER_NO_LEAN */

/*
 * Native `.monadicStep` coroutine runner for IxCC-compiled Lean `StepMachine` roots
 * (`step : Nat -> Nat -> Nat`, exact `IxCC.Exe.Machine` ABI + IxOS `read`/`yield`/`rtOp`/`bufPut`
 * kinds 4..7). Runs ON the SIP's own coroutine stack so every slab/IPC/lookup/spawn/load/kill
 * call transitions cleanly through the normal trampolines into the verified Lean Monitor.
 */
static void step_flush_buf(uint64_t fd, char *buf, size_t *len) {
    if (*len > 0) {
        typedef int64_t (*io_stub_fn)(uint64_t, uint64_t, const void *, uint64_t);
        io_stub_fn do_io = (io_stub_fn)ixos_trampoline_stub_7;
        (void)do_io(IXOS_IO_WRITE, fd, buf, (uint64_t)(*len));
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
static uint64_t ixcc_class_bytes(uint64_t c);

static bool ixos_walk_ixcc_slab(uint8_t *slab_base, uint64_t root_word, bool do_seal) {
    if (!slab_base) return false;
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

        if (!do_seal && (int32_t)(hdr >> 32) >= 0) {
            /* Mutable cell: Perceus `dec` recycles onto `ctx[cls]` (must be a valid class). */
            uint64_t cls = (hdr >> 8) & 0xFFULL;
            uint64_t cbytes = ixcc_class_bytes(cls);
            if (cbytes == 0ULL || off + cbytes > SLAB_BYTES) return false;
        }

        if (do_seal) {
            *(uint32_t *)(slab_base + off + 4) = 0x80000000U; /* INT32_MIN = immortalRc */
        }

        if (scan == 0xFFULL) {
            /* Boxed dynamic array cell (`IxCC.Rt.Rc.Array.ElemKind.boxed.tag = 0x7F01`). */
            if (tag != 0x7F01ULL || off + 24ULL > SLAB_BYTES) return false;
            uint64_t sz  = *(const uint64_t *)(slab_base + off + 8);
            uint64_t cap = *(const uint64_t *)(slab_base + off + 16);
            if (sz > 4096ULL || sz > cap || cap > (SLAB_BYTES - (off + 24ULL)) / 8ULL) return false;
            for (uint64_t j = 0; j < sz; j++) {
                if (sp >= 4096) return false;
                stack[sp++] = *(const uint64_t *)(slab_base + off + 24ULL + 8ULL * j);
            }
        } else if (tag > 0x7EFFULL) {
            /* Packed array or big-Nat leaf cell: no pointer fields when `scan == 0`. */
            if (scan != 0ULL) return false;
            if (tag == 0x7F02ULL || tag == 0x7F03ULL || tag == 0x7F04ULL) {
                if (off + 24ULL > SLAB_BYTES) return false;
                uint64_t sz  = *(const uint64_t *)(slab_base + off + 8);
                uint64_t cap = *(const uint64_t *)(slab_base + off + 16);
                uint64_t max_cap = (tag == 0x7F02ULL) ? (SLAB_BYTES - (off + 24ULL))
                                 : (tag == 0x7F04ULL) ? ((SLAB_BYTES - (off + 24ULL)) / 4ULL)
                                 : ((SLAB_BYTES - (off + 24ULL)) / 8ULL);
                if (sz > cap || cap > max_cap) return false;
            }
        } else {
            /* Standard constructor cell: `scan` fields at `+8 .. +8*scan`. */
            if (scan > (SLAB_BYTES - (off + 8ULL)) / 8ULL) return false;
            for (uint64_t j = 0; j < scan; j++) {
                if (sp >= 4096) return false;
                stack[sp++] = *(const uint64_t *)(slab_base + off + 8ULL + 8ULL * j);
            }
        }
    }
    return true;
}

/* Exact slab base inside `G.slab_pool` for Monitor slab ID `sid` (or `0` if out of range). */
static uint64_t slab_base_of_id(uint64_t sid) {
    if (!G.slab_pool || sid >= G.num_slabs) return 0ULL;
    return (uint64_t)(uintptr_t)(G.slab_pool + sid * SLAB_BYTES);
}

/* Exact slab base inside `G.slab_pool` containing `ptr` (or `0` if outside the pool). */
static uint64_t slab_base_of_ptr(uint64_t ptr) {
    if (!G.slab_pool || G.num_slabs == 0ULL) return 0ULL;
    uint64_t lo = (uint64_t)(uintptr_t)G.slab_pool;
    uint64_t hi = lo + G.num_slabs * SLAB_BYTES;
    if (ptr < lo || ptr >= hi) return 0ULL;
    return lo + ((ptr - lo) & ~(SLAB_BYTES - 1ULL));
}

/* Exact mirror of `IxCC.Rt.Rc.classBytes` (classes 1..71). */
static uint64_t ixcc_class_bytes(uint64_t c) {
    if (c == 0ULL || c > 71ULL) return 0ULL;
    if (c <= 32ULL) return 8ULL * c;
    if (c <= 56ULL) {
        uint64_t shift = (c - 33ULL) >> 2;
        uint64_t base  = 32ULL + 8ULL * (((c - 33ULL) & 3ULL) + 1ULL);
        return 8ULL * (base << shift);
    }
    return 8ULL * (4096ULL << (c - 57ULL));
}

/* Smallest `IxCC` size class (`1..57`) fitting `total_bytes` inside one 64 KiB slab. */
static uint64_t ixcc_class_for_bytes(uint64_t total_bytes) {
    if (total_bytes == 0ULL) return 1ULL;
    uint64_t words = (total_bytes + 7ULL) >> 3;
    if (words <= 32ULL) return words;
    for (uint64_t c = 33ULL; c <= 57ULL; c++) {
        if (ixcc_class_bytes(c) >= total_bytes) return c;
    }
    return 0ULL;
}

/*
 * Walk the intrusive multi-slab chain headed at `[r15 - 8]` (`region + 56`),
 * populated by compiler-inserted `ixos_slab_alloc` refills (`IxCC.X86.FuelSafepoint`).
 * Validates every slab address lies 64 KiB-aligned inside `G.slab_pool` with cycle guard.
 */
static size_t actor_collect_extra_slabs(const uint8_t *region, uint64_t *out, size_t cap) {
    if (!region || !G.slab_pool || G.num_slabs == 0ULL) return 0;
    uint64_t reg_base = (uint64_t)(uintptr_t)region;
    uint64_t pool_lo  = (uint64_t)(uintptr_t)G.slab_pool;
    uint64_t pool_hi  = pool_lo + G.num_slabs * SLAB_BYTES;
    uint64_t cur = *(const uint64_t *)(region + 56ULL);
    size_t n = 0;
    while (cur != 0ULL && n < cap) {
        if (cur < pool_lo || cur + SLAB_BYTES > pool_hi) break;
        if (((cur - pool_lo) & (SLAB_BYTES - 1ULL)) != 0ULL) break;
        if (cur == reg_base) break;
        bool dup = false;
        for (size_t i = 0; i < n; i++) {
            if (out[i] == cur) { dup = true; break; }
        }
        if (dup) break;
        out[n++] = cur;
        cur = *(const uint64_t *)(uintptr_t)cur;
    }
    return n;
}

/*
 * Multi-root single-slab graph evacuation (`copy_bases[]` -> fresh `dst_slab`):
 * Copies every heap cell reachable from `in_roots[0..n_roots-1]` whose slab lies in
 * `copy_bases[0..n_copy-1]` into `dst_slab` starting at `+640`, rewriting internal pointers
 * and preserving DAG sharing 1-to-1. Pointers into `keep_bases[0..n_keep-1]` (e.g. `PF_R`
 * frozen arenas during intra-actor compaction) are preserved unchanged zero-copy.
 * Stamps `rc = INT32_MIN` (`0x80000000`) when `do_seal` is true (`PF_R` frozen), or exact
 * mutable Perceus refcounts starting at `0` when `do_seal` is false.
 * Heap-allocates its relocation/work tables (`0` coroutine stack usage) and fails closed
 * (`false`) on any escaping pointer, invalid header, or single-slab overflow.
 */
static bool ixos_evacuate_ixcc_roots(uint8_t *dst_slab,
                                     const uint64_t *in_roots, uint64_t *out_roots, size_t n_roots,
                                     const uint64_t *copy_bases, size_t n_copy,
                                     const uint64_t *keep_bases, size_t n_keep,
                                     bool do_seal) {
    /* Initialize clean IxCC context header in `dst_slab`. */
    memset(dst_slab, 0, 640);
    uint64_t dst_base = (uint64_t)(uintptr_t)dst_slab;
    uint64_t *dctx = (uint64_t *)(dst_slab + 64);
    dctx[-6] = 65536ULL;               /* stackBudget */
    dctx[-5] = dst_base + 640ULL;      /* bump */
    dctx[-4] = dst_base + SLAB_BYTES;  /* limit */
    dctx[-3] = dst_base;               /* regionBase */

    bool any_heap = false;
    for (size_t ri = 0; ri < n_roots; ri++) {
        out_roots[ri] = in_roots[ri];
        if ((in_roots[ri] & 1ULL) == 0ULL) any_heap = true;
    }
    if (!any_heap) return true;

    typedef struct { uint64_t src; uint64_t dst; } EvacEntry;
    const size_t RELOC_CAP = 8192;
    const size_t WORK_CAP  = 4096;
    EvacEntry *reloc = (EvacEntry *)calloc(RELOC_CAP, sizeof(EvacEntry));
    EvacEntry *work  = (EvacEntry *)malloc(WORK_CAP * sizeof(EvacEntry));
    if (!reloc || !work) {
        free(reloc);
        free(work);
        return false;
    }

    bool ok = true;
    size_t wp = 0;
    uint64_t dst_bump = dst_base + 640ULL;

    #define EVAC_MAP_WORD(IN_W, OUT_W) do { \
        uint64_t _w = (IN_W); \
        if ((_w & 1ULL) != 0ULL) { (OUT_W) = _w; break; } \
        if (_w == 0ULL || (_w & 7ULL) != 0ULL) { ok = false; break; } \
        bool _in_keep = false; \
        for (size_t _ki = 0; _ki < n_keep; _ki++) { \
            if (_w >= keep_bases[_ki] + 640ULL && _w <= keep_bases[_ki] + SLAB_BYTES - 8ULL && \
                ((_w - keep_bases[_ki]) & 7ULL) == 0ULL) { \
                _in_keep = true; break; \
            } \
        } \
        if (_in_keep) { (OUT_W) = _w; break; } \
        bool _in_src = false; \
        bool _in_rodata = false; \
        uint64_t _sb = 0; \
        uint64_t _src_hi = 0; \
        for (size_t _si = 0; _si < n_copy; _si++) { \
            if (_w >= copy_bases[_si] + 640ULL && _w <= copy_bases[_si] + SLAB_BYTES - 8ULL) { \
                _in_src = true; _sb = copy_bases[_si]; _src_hi = _sb + SLAB_BYTES; break; \
            } \
        } \
        if (!_in_src && G.code_window && G.code_bump > 4096ULL) { \
            uint64_t _cw_lo = (uint64_t)(uintptr_t)G.code_window + 4096ULL; \
            uint64_t _cw_hi = (uint64_t)(uintptr_t)G.code_window + (uint64_t)G.code_bump; \
            if (_w >= _cw_lo && _w <= _cw_hi - 8ULL) { \
                _in_src = true; _in_rodata = true; _sb = _cw_lo; _src_hi = _cw_hi; \
            } \
        } \
        if (!_in_src || (!_in_rodata && ((_w - _sb) & 7ULL) != 0ULL)) { ok = false; break; } \
        uint64_t _h = ((_w >> 3) * 11400714819323198485ULL) & (RELOC_CAP - 1ULL); \
        uint64_t _mapped = 0ULL; \
        for (size_t _pr = 0; _pr < RELOC_CAP; _pr++) { \
            uint64_t _idx = (_h + _pr) & (RELOC_CAP - 1ULL); \
            if (reloc[_idx].src == _w) { \
                _mapped = reloc[_idx].dst; \
                if (!do_seal) { \
                    int32_t _rc = *(int32_t *)(uintptr_t)(_mapped + 4ULL); \
                    *(int32_t *)(uintptr_t)(_mapped + 4ULL) = _rc + 1; \
                } \
                break; \
            } \
            if (reloc[_idx].src == 0ULL) { \
                uint64_t _hdr  = *(const uint64_t *)(uintptr_t)_w; \
                uint64_t _scan = _hdr & 0xFFULL; \
                uint64_t _cls  = (_hdr >> 8) & 0xFFULL; \
                uint64_t _tag  = (_hdr >> 16) & 0xFFFFULL; \
                uint64_t _cls_bytes = ixcc_class_bytes(_cls); \
                uint64_t _min_bytes = 0; \
                uint64_t _copy_bytes = 0; \
                uint64_t _out_cls = _cls; \
                uint64_t _out_cap = 0; \
                if (_scan == 0xFFULL) { \
                    if (_tag != 0x7F01ULL || _w + 24ULL > _src_hi) { ok = false; break; } \
                    uint64_t _sz  = *(const uint64_t *)(uintptr_t)(_w + 8ULL); \
                    uint64_t _cap = *(const uint64_t *)(uintptr_t)(_w + 16ULL); \
                    if (_sz > _cap || _cap > (_src_hi - (_w + 24ULL)) / 8ULL) { ok = false; break; } \
                    _min_bytes = 24ULL + 8ULL * _cap; \
                } else if (_tag > 0x7EFFULL) { \
                    if (_scan != 0ULL) { ok = false; break; } \
                    if (_in_rodata && _cls == 0ULL && _tag == 0x7F02ULL) { \
                        if (_w + 24ULL > _src_hi) { ok = false; break; } \
                        uint64_t _sz = *(const uint64_t *)(uintptr_t)(_w + 8ULL); \
                        if (_sz > 32744ULL || _w + 24ULL + _sz > _src_hi) { ok = false; break; } \
                        _out_cls = ixcc_class_for_bytes(24ULL + _sz); \
                        if (_out_cls == 0ULL) { ok = false; break; } \
                        _cls_bytes = ixcc_class_bytes(_out_cls); \
                        _min_bytes = _cls_bytes; \
                        _copy_bytes = 24ULL + _sz; \
                        _out_cap = _cls_bytes - 24ULL; \
                    } else { \
                        if (_cls_bytes == 0ULL) { ok = false; break; } \
                        _min_bytes = _cls_bytes; \
                    } \
                } else { \
                    if (_scan > (_src_hi - (_w + 8ULL)) / 8ULL) { ok = false; break; } \
                    _min_bytes = 8ULL * (1ULL + _scan); \
                    if (_in_rodata && _cls == 0ULL) { \
                        _out_cls = ixcc_class_for_bytes(_min_bytes); \
                        _cls_bytes = ixcc_class_bytes(_out_cls); \
                    } \
                } \
                uint64_t _cbytes = (_cls_bytes >= _min_bytes) ? _cls_bytes : _min_bytes; \
                if (_copy_bytes == 0ULL) _copy_bytes = _cbytes; \
                if (_cbytes == 0ULL || _cbytes > SLAB_BYTES || _w + _copy_bytes > _src_hi) { ok = false; break; } \
                if (dst_bump + _cbytes > dst_base + SLAB_BYTES || wp >= WORK_CAP) { ok = false; break; } \
                _mapped = dst_bump; \
                dst_bump += _cbytes; \
                if (_copy_bytes < _cbytes) memset((void *)(uintptr_t)_mapped, 0, (size_t)_cbytes); \
                memcpy((void *)(uintptr_t)_mapped, (const void *)(uintptr_t)_w, (size_t)_copy_bytes); \
                if (_out_cls != _cls) { \
                    uint64_t _nh = (_hdr & ~0xFF00ULL) | ((_out_cls & 0xFFULL) << 8); \
                    *(uint64_t *)(uintptr_t)_mapped = _nh; \
                    if (_out_cap != 0ULL) *(uint64_t *)(uintptr_t)(_mapped + 16ULL) = _out_cap; \
                } \
                *(uint32_t *)(uintptr_t)(_mapped + 4ULL) = do_seal ? 0x80000000U : 0U; \
                reloc[_idx].src = _w; \
                reloc[_idx].dst = _mapped; \
                work[wp].src = _w; \
                work[wp].dst = _mapped; \
                wp++; \
                break; \
            } \
        } \
        if (!ok || _mapped == 0ULL) { ok = false; break; } \
        (OUT_W) = _mapped; \
    } while (0)

    for (size_t ri = 0; ri < n_roots && ok; ri++) {
        EVAC_MAP_WORD(in_roots[ri], out_roots[ri]);
    }

    for (size_t qi = 0; qi < wp && ok; qi++) {
        uint64_t sp_ptr = work[qi].src;
        uint64_t dp_ptr = work[qi].dst;
        uint64_t hdr    = *(const uint64_t *)(uintptr_t)sp_ptr;
        uint64_t scan   = hdr & 0xFFULL;
        uint64_t tag    = (hdr >> 16) & 0xFFFFULL;
        if (scan == 0xFFULL && tag == 0x7F01ULL) {
            uint64_t sz = *(const uint64_t *)(uintptr_t)(sp_ptr + 8ULL);
            for (uint64_t j = 0; j < sz && ok; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(sp_ptr + 24ULL + 8ULL * j);
                uint64_t nw = 0ULL;
                EVAC_MAP_WORD(cw, nw);
                if (ok) *(uint64_t *)(uintptr_t)(dp_ptr + 24ULL + 8ULL * j) = nw;
            }
        } else if (tag <= 0x7EFFULL) {
            for (uint64_t j = 0; j < scan && ok; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(sp_ptr + 8ULL + 8ULL * j);
                uint64_t nw = 0ULL;
                EVAC_MAP_WORD(cw, nw);
                if (ok) *(uint64_t *)(uintptr_t)(dp_ptr + 8ULL + 8ULL * j) = nw;
            }
        }
    }
    #undef EVAC_MAP_WORD

    free(reloc);
    free(work);
    if (!ok) return false;
    dctx[-5] = dst_bump;
    return true;
}

static bool ixos_evacuate_ixcc_graph(uint8_t *dst_slab, uint64_t root_word,
                                     const uint64_t *src_bases, size_t n_src,
                                     bool do_seal, uint64_t *out_root) {
    return ixos_evacuate_ixcc_roots(dst_slab, &root_word, out_root, 1,
                                    src_bases, n_src, NULL, 0, do_seal);
}

/*
 * Native `EntryKind.pure` runner for IxCC-compiled `.placed` Lean functions
 * (`f : A_1 -> ... -> A_k -> B`). Runs on this SIP's coroutine stack, invokes the compiled
 * Lean function directly on zero-copy `FROZEN` (`PF_R`) or `OWNED` (`!` FBIP in-place)
 * heap pointers, supports multi-slab growth (`[r15 - 8]`), seals/validates or evacuates
 * the returned Lean heap graph, and sends the typed result on the caller's reply channel!
 */
static uint64_t ixos_pure_entry(void *region_ptr, uint64_t entry_addr,
                                uint64_t init_addr, uint64_t sip_id,
                                uint64_t stack_budget) {
    typedef void    *(*alloc_fn)(uint64_t);
    typedef int64_t  (*free_fn)(void *);
    typedef int64_t  (*send_fn)(uint64_t, uint64_t, uint64_t, uint64_t, const uint64_t[4]);
    typedef int64_t  (*freeze_fn)(void *, const uint64_t[4]);
    typedef int64_t  (*drop_fn)(uint64_t);

    alloc_fn  do_alloc  = (alloc_fn)ixos_trampoline_stub_1;
    free_fn   do_free   = (free_fn)ixos_trampoline_stub_2;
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
    *(int64_t *)(work_region + 48) = (int64_t)G.fuel_quantum; /* ctx - 16: fuelRemaining */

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
        } else if (*(const uint64_t *)(work_region + 56ULL) != 0ULL) {
            /* Multi-slab pure call returned a heap object: evacuate live result to 1 slab! */
            uint64_t srcs[260];
            size_t nsrc = 0;
            srcs[nsrc++] = (uint64_t)(uintptr_t)work_region;
            nsrc += actor_collect_extra_slabs(work_region, srcs + nsrc, 256);
            /* Include any FROZEN argument slabs if the pure function embedded pointers to them. */
            for (uint64_t i = 0; i < n_args && nsrc < 260; i++) {
                if (arg_kinds[i] != 0ULL && (raw_args[i] & 1ULL) == 0ULL) {
                    uint64_t ab = slab_base_of_ptr(raw_args[i]);
                    if (ab != 0ULL) srcs[nsrc++] = ab;
                }
            }
            uint8_t *dst = (uint8_t *)do_alloc(4);
            if (!dst) return 65ULL;
            uint64_t out_root = 0ULL;
            if (!ixos_evacuate_ixcc_graph(dst, raw_word, srcs, nsrc, !ret_owned, &out_root)) {
                (void)do_free(dst);
                return 73ULL;
            }
            uint64_t db = (uint64_t)(uintptr_t)dst;
            if (ret_owned) {
                int64_t rc = do_send(reply_cid, IXOS_MSG_OWNED, db, out_root - db, ret_type);
                if (rc != 0) { (void)do_free(dst); return 75ULL; }
            } else {
                int64_t aid = do_freeze(dst, ret_type);
                if (aid < 0) { (void)do_free(dst); return 76ULL; }
                int64_t rc = do_send(reply_cid, IXOS_MSG_FROZEN, (uint64_t)aid, out_root - db, ret_type);
                (void)do_drop((uint64_t)aid);
                if (rc != 0) return 75ULL;
            }
        } else {
            /* Single-slab fast path: validate containment in `work_region`, then freeze/transfer! */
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

/* ---------- Persistent-Heap Pure-Lean Actor Runner (`EntryKind.actor`) ---------- */

static uint64_t ixos_ixcc_alloc_cell(uint8_t *region, uint8_t scan, uint8_t cls,
                                     uint16_t tag, uint32_t rc) {
    typedef void *(*alloc_fn)(uint64_t);
    if (cls == 0 || cls > 32) return 0ULL;
    uint64_t *ctx = (uint64_t *)(region + 64);
    uint64_t ptr = ctx[cls]; /* free-list head for small class `cls` (1..32) */
    if (ptr != 0ULL) {
        ctx[cls] = *(const uint64_t *)(uintptr_t)ptr;
    } else {
        uint64_t bump  = ctx[-5];
        uint64_t limit = ctx[-4];
        uint64_t bytes = (uint64_t)cls * 8ULL;
        if (bump + bytes > limit) {
            /* Dynamically grow onto a fresh 64 KiB slab linked at `[r15 - 8]`! */
            alloc_fn do_alloc = (alloc_fn)ixos_trampoline_stub_1;
            uint8_t *nslab = (uint8_t *)do_alloc(4);
            if (!nslab) return 0ULL;
            uint64_t nbase = (uint64_t)(uintptr_t)nslab;
            *(uint64_t *)nslab = ctx[-1];
            ctx[-1] = nbase;
            bump  = nbase + 640ULL;
            limit = nbase + SLAB_BYTES;
            ctx[-4] = limit;
            if (bump + bytes > limit) return 0ULL;
        }
        ptr = bump;
        ctx[-5] = bump + bytes;
    }
    uint64_t hdr = (uint64_t)scan | ((uint64_t)cls << 8) |
                   ((uint64_t)tag << 16) | ((uint64_t)rc << 32);
    *(uint64_t *)(uintptr_t)ptr = hdr;
    return ptr;
}

#define ACTOR_MAX_ARENAS 64
#define ACTOR_MAX_OWNED  32

typedef struct {
    uint64_t target[4];
    uint64_t arg_type[4];
    uint64_t ret_type[4];
} ActorCallSlot;

typedef struct {
    bool     used;
    uint64_t base;
    uint64_t aid;
    uint64_t type_addr[4];
} HeldArena;

typedef struct {
    bool     used;
    uint64_t base;
    uint64_t root;
    uint64_t type_addr[4];
} HeldOwned;

static bool actor_in_writable_slab(const uint8_t *region, const HeldOwned *owned, size_t no,
                                   uint64_t ptr) {
    if (ptr == 0ULL || (ptr & 7ULL) != 0ULL) return false;
    uint64_t region_base = (uint64_t)(uintptr_t)region;
    if (ptr >= region_base + 640ULL && ptr <= region_base + SLAB_BYTES - 8ULL) return true;
    uint64_t sb = slab_base_of_ptr(ptr);
    if (sb == 0ULL) return false;
    uint64_t off = ptr - sb;
    if (off < 640ULL || off > SLAB_BYTES - 8ULL) return false;
    for (size_t i = 0; i < no; i++) {
        if (owned[i].used && owned[i].base == sb) return true;
    }
    if (G.slab_pool && G.num_slabs > 0ULL) {
        uint64_t pool_lo = (uint64_t)(uintptr_t)G.slab_pool;
        uint64_t pool_hi = pool_lo + G.num_slabs * SLAB_BYTES;
        uint64_t cur = *(const uint64_t *)(region + 56ULL);
        for (size_t steps = 0; cur != 0ULL && steps < 256; steps++) {
            if (cur == sb) return true;
            if (cur < pool_lo || cur + SLAB_BYTES > pool_hi) break;
            if (((cur - pool_lo) & (SLAB_BYTES - 1ULL)) != 0ULL) break;
            cur = *(const uint64_t *)(uintptr_t)cur;
        }
    }
    return false;
}

static void ixos_ixcc_recycle_cell_w(uint8_t *region, const HeldOwned *owned, size_t no,
                                     uint64_t ptr) {
    if (!actor_in_writable_slab(region, owned, no, ptr)) return;
    uint64_t hdr = *(const uint64_t *)(uintptr_t)ptr;
    uint64_t cls = (hdr >> 8) & 0xFFULL;
    if (cls == 0ULL || cls > 71ULL) return;
    uint64_t *ctx = (uint64_t *)(region + 64);
    *(uint64_t *)(uintptr_t)ptr = ctx[cls];
    ctx[cls] = ptr;
}

/* Exact iterative Perceus `dec` for cells inside `region`, extra slabs, or any `held_owned` slab. */
static void ixos_ixcc_dec_in_writable(uint8_t *region, const HeldOwned *owned, size_t no,
                                      uint64_t root) {
    uint64_t *ctx = (uint64_t *)(region + 64);
    uint64_t stack[1024];
    size_t sp = 0;
    stack[sp++] = root;
    while (sp > 0) {
        uint64_t w = stack[--sp];
        if (!actor_in_writable_slab(region, owned, no, w)) continue;
        uint64_t sb = slab_base_of_ptr(w);
        uint64_t hi = (sb != 0ULL) ? (sb + SLAB_BYTES)
                                   : ((uint64_t)(uintptr_t)region + SLAB_BYTES);
        int32_t rc = *(int32_t *)(uintptr_t)(w + 4ULL);
        if (rc < 0) continue; /* immortal / frozen: zero writes */
        if (rc > 0) {
            *(int32_t *)(uintptr_t)(w + 4ULL) = rc - 1;
            continue;
        }
        uint64_t hdr  = *(const uint64_t *)(uintptr_t)w;
        uint64_t scan = hdr & 0xFFULL;
        uint64_t cls  = (hdr >> 8) & 0xFFULL;
        uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
        if (scan == 0xFFULL && tag == 0x7F01ULL) {
            if (w + 24ULL <= hi) {
                uint64_t sz = *(const uint64_t *)(uintptr_t)(w + 8ULL);
                if (sz <= (hi - (w + 24ULL)) / 8ULL) {
                    for (uint64_t j = 0; j < sz && sp < 1024; j++) {
                        uint64_t cw = *(const uint64_t *)(uintptr_t)(w + 24ULL + 8ULL * j);
                        if ((cw & 1ULL) == 0ULL) stack[sp++] = cw;
                    }
                }
            }
        } else if (tag <= 0x7EFFULL) {
            if (scan <= (hi - (w + 8ULL)) / 8ULL) {
                for (uint64_t j = 0; j < scan && sp < 1024; j++) {
                    uint64_t cw = *(const uint64_t *)(uintptr_t)(w + 8ULL + 8ULL * j);
                    if ((cw & 1ULL) == 0ULL) stack[sp++] = cw;
                }
            }
        }
        if (cls >= 1ULL && cls <= 71ULL) {
            *(uint64_t *)(uintptr_t)w = ctx[cls];
            ctx[cls] = w;
        }
    }
}

/*
 * Check whether `held_owned[oi]` is still exclusively owned for zero-copy transfer/freeze
 * of `val` (matching root + typeAddr, unreferenced by `state_word`, and with zero cells
 * recycled onto `region`'s free lists). Otherwise the caller safely evacuates `val`.
 */
static bool actor_owned_is_exclusive(uint8_t *region, const HeldOwned *owned, size_t no,
                                     int oi, uint64_t val, const uint64_t cta[4],
                                     uint64_t state_word) {
    if (oi < 0 || (size_t)oi >= no || !owned[oi].used) return false;
    uint64_t target_base = owned[oi].base;
    if (val != owned[oi].root) return false;
    if (memcmp(cta, owned[oi].type_addr, 32) != 0) return false;

    /* Ensure no cell from `target_base` sits on any of `region`'s free lists. */
    uint64_t *ctx = (uint64_t *)(region + 64);
    for (size_t cls = 1; cls <= 71; cls++) {
        uint64_t p = ctx[cls];
        for (size_t steps = 0; p != 0ULL && steps < 4096; steps++) {
            if (!actor_in_writable_slab(region, owned, no, p)) return false;
            if (slab_base_of_ptr(p) == target_base) return false;
            p = *(const uint64_t *)(uintptr_t)p;
        }
        if (p != 0ULL) return false;
    }

    /* Ensure `state_word` holds no reference into `target_base`. */
    uint64_t stack[1024];
    size_t sp = 0;
    stack[sp++] = state_word;
    size_t visited = 0;
    while (sp > 0 && visited < 4096) {
        uint64_t w = stack[--sp];
        if ((w & 1ULL) != 0ULL) continue;
        if (slab_base_of_ptr(w) == target_base) return false;
        if (!actor_in_writable_slab(region, owned, no, w)) continue;
        uint64_t sb = slab_base_of_ptr(w);
        uint64_t hi = (sb != 0ULL) ? (sb + SLAB_BYTES)
                                   : ((uint64_t)(uintptr_t)region + SLAB_BYTES);
        visited++;
        uint64_t hdr  = *(const uint64_t *)(uintptr_t)w;
        uint64_t scan = hdr & 0xFFULL;
        uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
        if (scan == 0xFFULL && tag == 0x7F01ULL) {
            if (w + 24ULL > hi) return false;
            uint64_t sz = *(const uint64_t *)(uintptr_t)(w + 8ULL);
            if (sz > (hi - (w + 24ULL)) / 8ULL) return false;
            for (uint64_t j = 0; j < sz; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(w + 24ULL + 8ULL * j);
                if ((cw & 1ULL) == 0ULL) {
                    if (sp >= 1024) return false;
                    stack[sp++] = cw;
                }
            }
        } else if (tag <= 0x7EFFULL) {
            if (scan > (hi - (w + 8ULL)) / 8ULL) return false;
            for (uint64_t j = 0; j < scan; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(w + 8ULL + 8ULL * j);
                if ((cw & 1ULL) == 0ULL) {
                    if (sp >= 1024) return false;
                    stack[sp++] = cw;
                }
            }
        }
    }
    return visited < 4096;
}

static int actor_find_arena(const HeldArena *arr, size_t n, uint64_t ptr) {
    uint64_t sb = slab_base_of_ptr(ptr);
    if (sb == 0ULL) return -1;
    for (size_t i = 0; i < n; i++) {
        if (arr[i].used && arr[i].base == sb) return (int)i;
    }
    return -1;
}

static int actor_find_owned(const HeldOwned *arr, size_t n, uint64_t ptr) {
    uint64_t sb = slab_base_of_ptr(ptr);
    if (sb == 0ULL) return -1;
    for (size_t i = 0; i < n; i++) {
        if (arr[i].used && arr[i].base == sb) return (int)i;
    }
    return -1;
}

static bool actor_add_arena(HeldArena *arr, size_t n, uint64_t base, uint64_t aid,
                            const uint64_t ta[4]) {
    if (base == 0ULL) return false;
    for (size_t i = 0; i < n; i++) {
        if (!arr[i].used) {
            arr[i].used = true;
            arr[i].base = base;
            arr[i].aid  = aid;
            memcpy(arr[i].type_addr, ta, 32);
            return true;
        }
    }
    return false;
}

static bool actor_add_owned(HeldOwned *arr, size_t n, uint64_t base, uint64_t root,
                            const uint64_t ta[4]) {
    if (base == 0ULL) return false;
    for (size_t i = 0; i < n; i++) {
        if (!arr[i].used) {
            arr[i].used = true;
            arr[i].base = base;
            arr[i].root = root;
            memcpy(arr[i].type_addr, ta, 32);
            return true;
        }
    }
    return false;
}

/* Fail-closed validation for incoming `IXOS_MSG_OWNED` slabs before exposing `m->value` to IxCC.
 * Frees the rejected slab via `do_free` on validation failure so no slab is ever leaked. */
static bool actor_validate_owned_msg(const struct ixos_msg *m,
                                     int64_t (*do_free)(void *),
                                     uint64_t *out_sb) {
    uint64_t sb = slab_base_of_id(m->handle);
    if (sb == 0ULL) sb = slab_base_of_ptr(m->value);
    if (sb == 0ULL) return false;
    if ((m->value & 1ULL) != 0ULL ||
        !ixos_walk_ixcc_slab((uint8_t *)(uintptr_t)sb, m->value, false)) {
        (void)do_free((void *)(uintptr_t)sb);
        return false;
    }
    *out_sb = sb;
    return true;
}

/* Fail-closed validation for incoming `IXOS_MSG_FROZEN` slabs before exposing `m->value` to IxCC.
 * Drops the rejected arena ref via `do_drop` on validation failure. */
static bool actor_validate_frozen_msg(const struct ixos_msg *m,
                                      int64_t (*do_drop)(uint64_t),
                                      uint64_t *out_sb) {
    uint64_t sb = slab_base_of_ptr(m->value);
    if ((m->value & 1ULL) != 0ULL || sb == 0ULL ||
        !ixos_walk_ixcc_slab((uint8_t *)(uintptr_t)sb, m->value, false)) {
        (void)do_drop(m->handle);
        return false;
    }
    *out_sb = sb;
    return true;
}

static size_t actor_collect_src_slabs(const uint8_t *region,
                                      const HeldArena *arenas, size_t na,
                                      const HeldOwned *owned, size_t no,
                                      uint64_t *out, size_t cap) {
    size_t k = 0;
    if (k < cap) out[k++] = (uint64_t)(uintptr_t)region;
    if (k < cap) k += actor_collect_extra_slabs(region, out + k, cap - k);
    for (size_t i = 0; i < na && k < cap; i++) {
        if (arenas[i].used) out[k++] = arenas[i].base;
    }
    for (size_t i = 0; i < no && k < cap; i++) {
        if (owned[i].used) out[k++] = owned[i].base;
    }
    return k;
}

/*
 * Boundary compaction for persistent-heap multi-slab actors (zero tracing GC!):
 * Whenever an actor has extra slabs linked at `[r15 - 8]` and holds no mutable `held_owned`
 * slabs, compacts live `{ *state_word, *event_word }` back into `region` (preserving any
 * `held_arenas` `PF_R` pointers zero-copy) and returns every extra slab to the global pool
 * via `ixos_slab_free` so sibling SIPs can immediately reuse the exact physical slabs!
 * If both roots are immediate words, resets `region` in place with zero temporary slabs.
 * If live state genuinely exceeds 1 slab, leaves the multi-slab heap untouched and records
 * `n_extra` in `*last_failed_extra` so subsequent steps skip compaction in O(1).
 */
static void actor_try_boundary_compact(uint8_t *region, uint64_t stack_budget,
                                       const HeldArena *arenas, size_t na,
                                       const HeldOwned *owned, size_t no,
                                       uint64_t *state_word, uint64_t *event_word,
                                       size_t *last_failed_extra,
                                       void *(*do_alloc)(uint64_t),
                                       int64_t (*do_free)(void *)) {
    if (*(const uint64_t *)(region + 56ULL) == 0ULL) {
        *last_failed_extra = 0;
        return;
    }
    for (size_t i = 0; i < no; i++) {
        if (owned[i].used) return;
    }
    uint64_t extra[256];
    size_t n_extra = actor_collect_extra_slabs(region, extra, 256);
    if (n_extra == 0 || n_extra == *last_failed_extra) return;

    uint64_t region_base = (uint64_t)(uintptr_t)region;
    int64_t saved_fuel = *(const int64_t *)(region + 48ULL);

    /* Fast path: both roots are immediate tagged words -> zero live cells, zero scratch slab! */
    if (((*state_word & 1ULL) != 0ULL) && ((*event_word & 1ULL) != 0ULL)) {
        memset(region, 0, 640);
        uint64_t *rctx = (uint64_t *)(region + 64);
        rctx[-6] = stack_budget;
        rctx[-5] = region_base + 640ULL;
        rctx[-4] = region_base + SLAB_BYTES;
        rctx[-3] = region_base;
        rctx[-2] = (uint64_t)saved_fuel;
        rctx[-1] = 0ULL;
        for (size_t i = 0; i < n_extra; i++) {
            (void)do_free((void *)(uintptr_t)extra[i]);
        }
        *last_failed_extra = 0;
        return;
    }

    uint64_t copy_bases[257];
    copy_bases[0] = region_base;
    for (size_t i = 0; i < n_extra; i++) copy_bases[1 + i] = extra[i];

    uint64_t keep_bases[ACTOR_MAX_ARENAS];
    size_t n_keep = 0;
    for (size_t i = 0; i < na && n_keep < ACTOR_MAX_ARENAS; i++) {
        if (arenas[i].used) keep_bases[n_keep++] = arenas[i].base;
    }

    uint8_t *fresh = (uint8_t *)do_alloc(4);
    if (!fresh) {
        *last_failed_extra = n_extra;
        return;
    }

    uint64_t in_r[2]  = { *state_word, *event_word };
    uint64_t mid_r[2] = { 0ULL, 0ULL };
    if (!ixos_evacuate_ixcc_roots(fresh, in_r, mid_r, 2, copy_bases, 1 + n_extra,
                                  keep_bases, n_keep, false)) {
        (void)do_free(fresh);
        *last_failed_extra = n_extra;
        return;
    }

    uint64_t fresh_base = (uint64_t)(uintptr_t)fresh;
    uint64_t out_r[2]   = { 0ULL, 0ULL };
    bool ok2 = ixos_evacuate_ixcc_roots(region, mid_r, out_r, 2, &fresh_base, 1,
                                        keep_bases, n_keep, false);
    *(uint64_t *)(region + 16ULL) = stack_budget;
    *(int64_t *)(region + 48ULL)  = saved_fuel;
    *(uint64_t *)(region + 56ULL) = 0ULL;

    (void)do_free(fresh);
    for (size_t i = 0; i < n_extra; i++) {
        (void)do_free((void *)(uintptr_t)extra[i]);
    }
    if (ok2) {
        *state_word = out_r[0];
        *event_word = out_r[1];
        *last_failed_extra = 0;
    } else {
        *last_failed_extra = n_extra;
    }
}

/*
 * Reclaim held `PF_R` frozen arenas that are no longer reachable from `{ state_word, event_word }`.
 * Keeps streaming actors operating in constant O(1) slabs across unbounded chunk streams while
 * preserving every `PF_R` arena intentionally cached inside `state_word` (e.g. `AstCacheService`).
 */
static void actor_release_dead_arenas(const uint8_t *region,
                                      HeldArena *arenas, size_t na,
                                      const HeldOwned *owned, size_t no,
                                      uint64_t state_word, uint64_t event_word,
                                      int64_t (*do_drop)(uint64_t)) {
    bool any_used = false;
    for (size_t i = 0; i < na; i++) {
        if (arenas[i].used) { any_used = true; break; }
    }
    if (!any_used) return;

    bool alive[ACTOR_MAX_ARENAS];
    memset(alive, 0, sizeof(alive));
    uint64_t stack[2048];
    size_t sp = 0;
    stack[sp++] = state_word;
    stack[sp++] = event_word;
    size_t visited = 0;

    while (sp > 0) {
        if (visited >= 8192) return; /* conservative bailout: never drop if graph exceeds cap */
        uint64_t w = stack[--sp];
        if ((w & 1ULL) != 0ULL) continue;
        int ai = actor_find_arena(arenas, na, w);
        if (ai >= 0 && (size_t)ai < ACTOR_MAX_ARENAS) {
            if (!alive[ai]) alive[ai] = true;
            continue;
        }
        if ((w & 7ULL) != 0ULL) continue;
        if (!actor_in_writable_slab(region, owned, no, w)) continue;
        uint64_t sb = slab_base_of_ptr(w);
        uint64_t hi = (sb != 0ULL) ? (sb + SLAB_BYTES)
                                   : ((uint64_t)(uintptr_t)region + SLAB_BYTES);
        if (w + 8ULL > hi) return;
        visited++;
        uint64_t hdr  = *(const uint64_t *)(uintptr_t)w;
        uint64_t scan = hdr & 0xFFULL;
        uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
        if (scan == 0xFFULL && tag == 0x7F01ULL) {
            if (w + 24ULL > hi) return;
            uint64_t sz = *(const uint64_t *)(uintptr_t)(w + 8ULL);
            if (sz > (hi - (w + 24ULL)) / 8ULL) return;
            for (uint64_t j = 0; j < sz; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(w + 24ULL + 8ULL * j);
                if ((cw & 1ULL) == 0ULL) {
                    if (sp >= 2048) return;
                    stack[sp++] = cw;
                }
            }
        } else if (tag <= 0x7EFFULL) {
            if (scan > (hi - (w + 8ULL)) / 8ULL) return;
            for (uint64_t j = 0; j < scan; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(w + 8ULL + 8ULL * j);
                if ((cw & 1ULL) == 0ULL) {
                    if (sp >= 2048) return;
                    stack[sp++] = cw;
                }
            }
        }
    }

    for (size_t i = 0; i < na; i++) {
        if (arenas[i].used && !alive[i]) {
            (void)do_drop(arenas[i].aid);
            arenas[i].used = false;
        }
    }
}

/*
 * Reclaim held mutable `IXOS_MSG_OWNED` slabs that are no longer reachable from
 * `{ state_word, event_word }`. Purges any Perceus-recycled cells from those dead slabs
 * off `region`'s free lists (`ctx[1..71]`) before returning the physical slabs via `do_free`.
 */
static void actor_release_dead_owned(uint8_t *region,
                                     HeldOwned *owned, size_t no,
                                     uint64_t state_word, uint64_t event_word,
                                     int64_t (*do_free)(void *)) {
    bool any_used = false;
    for (size_t i = 0; i < no; i++) {
        if (owned[i].used) { any_used = true; break; }
    }
    if (!any_used) return;

    bool alive[ACTOR_MAX_OWNED];
    memset(alive, 0, sizeof(alive));
    uint64_t stack[2048];
    size_t sp = 0;
    stack[sp++] = state_word;
    stack[sp++] = event_word;
    size_t visited = 0;

    while (sp > 0) {
        if (visited >= 8192) return; /* conservative bailout: never free if graph exceeds cap */
        uint64_t w = stack[--sp];
        if ((w & 1ULL) != 0ULL) continue;
        int oi = actor_find_owned(owned, no, w);
        if (oi >= 0 && (size_t)oi < ACTOR_MAX_OWNED) {
            alive[oi] = true;
            /* Continue descending into `held_owned[oi]` cells since writable slabs may link others. */
        }
        if ((w & 7ULL) != 0ULL) continue;
        if (!actor_in_writable_slab(region, owned, no, w)) continue;
        uint64_t sb = slab_base_of_ptr(w);
        uint64_t hi = (sb != 0ULL) ? (sb + SLAB_BYTES)
                                   : ((uint64_t)(uintptr_t)region + SLAB_BYTES);
        if (w + 8ULL > hi) return;
        visited++;
        uint64_t hdr  = *(const uint64_t *)(uintptr_t)w;
        uint64_t scan = hdr & 0xFFULL;
        uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
        if (scan == 0xFFULL && tag == 0x7F01ULL) {
            if (w + 24ULL > hi) return;
            uint64_t sz = *(const uint64_t *)(uintptr_t)(w + 8ULL);
            if (sz > (hi - (w + 24ULL)) / 8ULL) return;
            for (uint64_t j = 0; j < sz; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(w + 24ULL + 8ULL * j);
                if ((cw & 1ULL) == 0ULL) {
                    if (sp >= 2048) return;
                    stack[sp++] = cw;
                }
            }
        } else if (tag <= 0x7EFFULL) {
            if (scan > (hi - (w + 8ULL)) / 8ULL) return;
            for (uint64_t j = 0; j < scan; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(w + 8ULL + 8ULL * j);
                if ((cw & 1ULL) == 0ULL) {
                    if (sp >= 2048) return;
                    stack[sp++] = cw;
                }
            }
        }
    }

    bool any_dead = false;
    for (size_t i = 0; i < no; i++) {
        if (owned[i].used && !alive[i]) { any_dead = true; break; }
    }
    if (!any_dead) return;

    /* Unlink Perceus-recycled cells belonging to dead owned slabs from `region`'s free lists. */
    uint64_t *ctx = (uint64_t *)(region + 64);
    for (size_t cls = 1; cls <= 71; cls++) {
        uint64_t *link = &ctx[cls];
        uint64_t p = *link;
        size_t steps = 0;
        while (p != 0ULL && steps < 65536) {
            if (!actor_in_writable_slab(region, owned, no, p)) return;
            int oi = actor_find_owned(owned, no, p);
            uint64_t next = *(const uint64_t *)(uintptr_t)p;
            if (oi >= 0 && (size_t)oi < ACTOR_MAX_OWNED && !alive[oi]) {
                *link = next;
            } else {
                link = (uint64_t *)(uintptr_t)p;
            }
            p = next;
            steps++;
        }
        if (p != 0ULL) return;
    }

    for (size_t i = 0; i < no; i++) {
        if (owned[i].used && !alive[i]) {
            (void)do_free((void *)(uintptr_t)owned[i].base);
            owned[i].used = false;
        }
    }
}

/* Return upper readable bound for an 8-aligned IxCC cell pointer (region, extra slabs,
 * held_owned, held_arenas, or code_window .rodata), or 0 if invalid/unaligned/immediate. */
static uint64_t actor_readable_hi(const uint8_t *region,
                                  const HeldArena *arenas, size_t na,
                                  const HeldOwned *owned, size_t no,
                                  uint64_t ptr) {
    if (ptr == 0ULL || (ptr & 7ULL) != 0ULL) return 0ULL;
    uint64_t region_base = (uint64_t)(uintptr_t)region;
    if (ptr >= region_base + 640ULL && ptr <= region_base + SLAB_BYTES - 8ULL) {
        return region_base + SLAB_BYTES;
    }
    if (actor_in_writable_slab(region, owned, no, ptr)) {
        uint64_t sb = slab_base_of_ptr(ptr);
        return (sb != 0ULL) ? (sb + SLAB_BYTES) : 0ULL;
    }
    int ai = actor_find_arena(arenas, na, ptr);
    if (ai >= 0) {
        uint64_t sb = arenas[ai].base;
        if (ptr >= sb + 640ULL && ptr <= sb + SLAB_BYTES - 8ULL) return sb + SLAB_BYTES;
        return 0ULL;
    }
    if (G.code_window && G.code_bump > 4096ULL) {
        uint64_t cw_lo = (uint64_t)(uintptr_t)G.code_window + 4096ULL;
        uint64_t cw_hi = (uint64_t)(uintptr_t)G.code_window + (uint64_t)G.code_bump;
        if (ptr >= cw_lo && ptr <= cw_hi - 8ULL) return cw_hi;
    }
    return 0ULL;
}

/* Read an `IxOS.Abi.Hash256` cell (`scan == 8`, 8 odd immediate 32-bit lanes) into `out[0..3]`. */
static bool actor_read_hash256(const uint8_t *region,
                               const HeldArena *arenas, size_t na,
                               const HeldOwned *owned, size_t no,
                               uint64_t ptr, uint64_t out[4]) {
    uint64_t hi_bound = actor_readable_hi(region, arenas, na, owned, no, ptr);
    if (hi_bound == 0ULL || ptr + 72ULL > hi_bound) return false;
    const uint64_t *c = (const uint64_t *)(uintptr_t)ptr;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    if (scan != 8ULL || tag != 0ULL) return false;
    for (int i = 0; i < 4; i++) {
        uint64_t w_hi = c[1 + 2 * i];
        uint64_t w_lo = c[1 + 2 * i + 1];
        if ((w_hi & 1ULL) == 0ULL || (w_lo & 1ULL) == 0ULL) return false;
        uint64_t hi = (w_hi >> 1) & 0xFFFFFFFFULL;
        uint64_t lo = (w_lo >> 1) & 0xFFFFFFFFULL;
        out[i] = (hi << 32) | lo;
    }
    return true;
}

/* Read raw bytes from a native `IxCC` `String`/`ByteArray` (`0x7F01` boxed or `0x7F02` packed). */
static bool actor_read_bytes_raw(const uint8_t *region,
                                 const HeldArena *arenas, size_t na,
                                 const HeldOwned *owned, size_t no,
                                 uint64_t ptr, uint8_t *buf, size_t cap,
                                 bool allow_trunc, size_t *out_len) {
    if (out_len) *out_len = 0;
    if (ptr == 1ULL) return true; /* canonical IxCC empty Array/ByteArray/String immediate (ctor0 0) */
    uint64_t hi = actor_readable_hi(region, arenas, na, owned, no, ptr);
    if (hi == 0ULL || ptr + 24ULL > hi) return false;
    uint64_t hdr  = *(const uint64_t *)(uintptr_t)ptr;
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    uint64_t sz   = *(const uint64_t *)(uintptr_t)(ptr + 8ULL);
    uint64_t acap = *(const uint64_t *)(uintptr_t)(ptr + 16ULL);
    if (sz > acap) return false;
    if (scan == 0xFFULL && tag == 0x7F01ULL) {
        if (sz > (hi - (ptr + 24ULL)) / 8ULL) return false;
        size_t n = (size_t)sz;
        if (n > cap) {
            if (!allow_trunc) return false;
            n = cap;
        }
        const uint64_t *words = (const uint64_t *)(uintptr_t)(ptr + 24ULL);
        for (size_t i = 0; i < n; i++) {
            buf[i] = (uint8_t)((words[i] >> 1) & 0xFFULL);
        }
        if (out_len) *out_len = n;
        return true;
    } else if (scan == 0ULL && tag == 0x7F02ULL) {
        if (sz > (hi - (ptr + 24ULL))) return false;
        size_t n = (size_t)sz;
        if (n > cap) {
            if (!allow_trunc) return false;
            n = cap;
        }
        if (n > 0) memcpy(buf, (const void *)(uintptr_t)(ptr + 24ULL), n);
        if (out_len) *out_len = n;
        return true;
    }
    return false;
}

/* Read an `IxCC` `String`/`ByteArray` into NUL-terminated `buf[0..cap-1]`. */
static bool actor_read_string(const uint8_t *region,
                              const HeldArena *arenas, size_t na,
                              const HeldOwned *owned, size_t no,
                              uint64_t ptr, char *buf, size_t cap, size_t *out_len) {
    if (!buf || cap == 0) return false;
    size_t n = 0;
    if (!actor_read_bytes_raw(region, arenas, na, owned, no, ptr,
                              (uint8_t *)buf, cap - 1, true, &n)) {
        buf[0] = '\0';
        if (out_len) *out_len = 0;
        return false;
    }
    buf[n] = '\0';
    if (out_len) *out_len = n;
    return true;
}

/* Read a NUL-free `IxCC` `String` into `buf[0..cap-1]`, failing closed on truncation or NUL. */
static bool actor_read_cstr_strict(const uint8_t *region,
                                   const HeldArena *arenas, size_t na,
                                   const HeldOwned *owned, size_t no,
                                   uint64_t ptr, char *buf, size_t cap) {
    if (!buf || cap == 0) return false;
    size_t n = 0;
    if (!actor_read_bytes_raw(region, arenas, na, owned, no, ptr,
                              (uint8_t *)buf, cap - 1, false, &n)) {
        buf[0] = '\0';
        return false;
    }
    if (n > 0 && memchr(buf, '\0', n) != NULL) {
        buf[0] = '\0';
        return false;
    }
    buf[n] = '\0';
    return true;
}

/* Allocate a `0x7F01` boxed `ByteArray` cell (`len <= 4093`, `cls <= 57`) in `region` / extra slab. */
static uint64_t actor_alloc_bytes_cell(uint8_t *region, const uint8_t *src, uint64_t len,
                                       void *(*do_alloc)(uint64_t)) {
    if (len > 4093ULL) return 0ULL;
    uint64_t cls = ixcc_class_for_bytes((3ULL + len) * 8ULL);
    if (cls < 3ULL || cls > 57ULL) return 0ULL;
    uint64_t cbytes = ixcc_class_bytes(cls);
    uint64_t cwords = cbytes >> 3;
    if (cwords < 3ULL + len) return 0ULL;

    uint64_t *ctx = (uint64_t *)(region + 64);
    uint64_t ptr = ctx[cls];
    if (ptr != 0ULL) {
        ctx[cls] = *(const uint64_t *)(uintptr_t)ptr;
    } else {
        uint64_t bump  = ctx[-5];
        uint64_t limit = ctx[-4];
        if (bump + cbytes > limit) {
            uint8_t *nslab = (uint8_t *)do_alloc(4);
            if (!nslab) return 0ULL;
            uint64_t nbase = (uint64_t)(uintptr_t)nslab;
            *(uint64_t *)nslab = ctx[-1];
            ctx[-1] = nbase;
            bump  = nbase + 640ULL;
            limit = nbase + SLAB_BYTES;
            ctx[-4] = limit;
            if (bump + cbytes > limit) return 0ULL;
        }
        ptr = bump;
        ctx[-5] = bump + cbytes;
    }

    uint64_t *cell = (uint64_t *)(uintptr_t)ptr;
    cell[0] = 0xFFULL | (cls << 8) | (0x7F01ULL << 16); /* rc = 0 */
    cell[1] = len;
    cell[2] = cwords - 3ULL;
    if (src && len > 0ULL) {
        for (uint64_t i = 0; i < len; i++) {
            cell[3ULL + i] = ((uint64_t)src[i] << 1) | 1ULL;
        }
    }
    return ptr;
}

static uint64_t actor_mk_u64_ev(uint8_t *region, uint16_t tag, uint64_t val) {
    uint64_t ev = ixos_ixcc_alloc_cell(region, 1, 2, tag, 0);
    if (!ev) return 0ULL;
    *(uint64_t *)(uintptr_t)(ev + 8ULL) = ((val & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
    return ev;
}

typedef struct {
    char   buf[1024];
    size_t pos;
    size_t end;
    bool   eof;
} ActorLineReader;

static uint64_t __attribute__((noinline))
actor_step_read_line(uint8_t *region, ActorLineReader *lr,
                     int64_t (*do_io)(uint64_t, uint64_t, const void *, uint64_t),
                     void (*do_yield)(void),
                     void *(*do_alloc)(uint64_t),
                     bool *out_eof, uint64_t *out_len) {
    uint8_t out_line[4093];
    size_t len = 0;
    bool got_line = false;
    for (;;) {
        while (lr->pos < lr->end) {
            uint8_t ch = (uint8_t)lr->buf[lr->pos++];
            if (ch == '\n') {
                got_line = true;
                break;
            }
            if (ch == '\r') continue;
            if (len < sizeof(out_line)) out_line[len++] = ch;
        }
        if (got_line) break;
        if (lr->eof) {
            if (len > 0) got_line = true;
            break;
        }
        lr->pos = 0;
        lr->end = 0;
        int64_t rn = do_io(IXOS_IO_READ, 0, lr->buf, sizeof(lr->buf));
        if (rn == -11LL || rn == -4LL) { /* -EAGAIN / -EINTR */
            do_yield();
            continue;
        }
        if (rn <= 0) {
            lr->eof = true;
            if (len > 0) got_line = true;
            break;
        }
        lr->end = (size_t)rn;
    }
    if (!got_line) {
        *out_eof = true;
        *out_len = 0;
        return 0ULL;
    }
    *out_eof = false;
    *out_len = (uint64_t)len;
    return actor_alloc_bytes_cell(region, out_line, (uint64_t)len, do_alloc);
}

static uint64_t __attribute__((noinline))
actor_step_host_fs_read(uint8_t *region, const char *hpath,
                        uint64_t offset, uint64_t want,
                        int64_t (*do_io)(uint64_t, uint64_t, const void *, uint64_t),
                        void *(*do_alloc)(uint64_t),
                        int64_t *out_rc) {
    if (want > 4093ULL) want = 4093ULL;
    uint8_t rbuf[4096];
    memset(rbuf, 0, sizeof(rbuf));
    struct ixos_fs_io_req ior;
    ior.path   = hpath;
    ior.offset = offset;
    ior.len    = want;
    ior.flags  = 0ULL;
    int64_t n = do_io(IXOS_IO_FS_READ, (uint64_t)(uintptr_t)&ior, rbuf, want);
    *out_rc = n;
    if (n < 0) return 0ULL;
    return actor_alloc_bytes_cell(region, rbuf, (uint64_t)n, do_alloc);
}

static int64_t __attribute__((noinline))
actor_step_host_fs_write(uint8_t *region,
                         const HeldArena *arenas, size_t na,
                         const HeldOwned *owned, size_t no,
                         const char *hpath, uint64_t offset, uint64_t flags,
                         uint64_t data_ptr,
                         int64_t (*do_io)(uint64_t, uint64_t, const void *, uint64_t)) {
    uint8_t wbuf[4096];
    size_t wlen = 0;
    bool data_ok = actor_read_bytes_raw(region, arenas, na, owned, no,
                                        data_ptr, wbuf, 4093, false, &wlen);
    ixos_ixcc_dec_in_writable(region, owned, no, data_ptr);
    if (!data_ok) return -22LL;
    struct ixos_fs_io_req ior;
    ior.path   = hpath;
    ior.offset = offset;
    ior.len    = (uint64_t)wlen;
    ior.flags  = flags;
    return do_io(IXOS_IO_FS_WRITE, (uint64_t)(uintptr_t)&ior, wbuf, (uint64_t)wlen);
}

static uint64_t __attribute__((noinline))
actor_step_host_fs_readdir(uint8_t *region, const char *hpath,
                           int64_t (*do_io)(uint64_t, uint64_t, const void *, uint64_t),
                           void *(*do_alloc)(uint64_t),
                           int64_t *out_rc) {
    uint8_t dbuf[4096];
    memset(dbuf, 0, sizeof(dbuf));
    int64_t n = do_io(IXOS_IO_FS_READDIR, (uint64_t)(uintptr_t)hpath, dbuf, 4093ULL);
    *out_rc = n;
    if (n < 0) return 0ULL;
    return actor_alloc_bytes_cell(region, dbuf, (uint64_t)n, do_alloc);
}

/*
 * Native `EntryKind.actor` runner for persistent-heap pure-Ix typed actors:
 *   `step (st : S) (ev : ActorEvent A B) : ActorStep S Out`
 *
 * Calls `cx_init` ONCE at SIP startup so `st : S` (including live Lean inductives and
 * held `FROZEN` `PF_R` pointers) persists across every IPC message and isolated `.pure`
 * call. Passes held `FROZEN` arenas and `OWNED` slabs zero-copy, and evacuates newly
 * constructed Lean values into fresh isolated slabs when crossing SIP boundaries.
 */
static uint64_t ixos_actor_entry(void *region_ptr, uint64_t entry_addr,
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
    typedef int64_t  (*open_chan_fn)(uint64_t, const uint64_t[4], uint64_t);
    typedef int64_t  (*spawn_typed_fn)(uint64_t, const uint64_t[4],
                                       const struct ixos_spawn_arg *, uint64_t);
    typedef int64_t  (*recv_any_fn)(const uint64_t *, uint64_t, uint64_t,
                                    uint64_t *, struct ixos_msg *);
    typedef int64_t  (*open_peer_fn)(uint64_t, uint64_t, const uint64_t[4], uint64_t);

    yield_fn       do_yield       = (yield_fn)ixos_trampoline_stub_0;
    alloc_fn       do_alloc       = (alloc_fn)ixos_trampoline_stub_1;
    free_fn        do_free        = (free_fn)ixos_trampoline_stub_2;
    send_fn        do_send        = (send_fn)ixos_trampoline_stub_3;
    recv_fn        do_recv        = (recv_fn)ixos_trampoline_stub_4;
    freeze_fn      do_freeze      = (freeze_fn)ixos_trampoline_stub_5;
    drop_fn        do_drop        = (drop_fn)ixos_trampoline_stub_6;
    io_fn          do_io          = (io_fn)ixos_trampoline_stub_7;
    lookup_fn      do_lookup      = (lookup_fn)ixos_trampoline_stub_9;
    spawn_fn       do_spawn       = (spawn_fn)ixos_trampoline_stub_10;
    kill_fn        do_kill        = (kill_fn)ixos_trampoline_stub_11;
    load_fn        do_load        = (load_fn)ixos_trampoline_stub_12;
    open_chan_fn   do_open_chan   = (open_chan_fn)ixos_trampoline_stub_13;
    spawn_typed_fn do_spawn_typed = (spawn_typed_fn)ixos_trampoline_stub_14;
    recv_any_fn    do_recv_any    = (recv_any_fn)ixos_trampoline_stub_15;
    open_peer_fn   do_open_peer   = (open_peer_fn)ixos_trampoline_stub_16;

    uint8_t *region = (uint8_t *)region_ptr;
    uint64_t region_base = (uint64_t)(uintptr_t)region;

    /* Initialize persistent IxCC heap ONCE at actor startup! */
    if (init_addr != 0ULL) {
        uint64_t ist = ixos_call_ixcc_init(init_addr, region_base, SLAB_BYTES, stack_budget);
        if (ist != 0ULL) return (ist <= 4ULL) ? (64ULL + ist) : 70ULL;
    } else {
        *(uint64_t *)(region + 16) = stack_budget;
    }
    *(int64_t *)(region + 48) = (int64_t)G.fuel_quantum; /* ctx - 16: fuelRemaining */

    /* Copy spawn metadata & capability call slots onto coroutine stack. */
    char arg_storage[2048];
    arg_storage[0] = '\0';
    uint64_t chans[4] = {0, 0, 0, 0};
    uint64_t ch_set_mask = 0ULL;
    uint64_t chan_types[4][4];
    memset(chan_types, 0, sizeof(chan_types));
    uint64_t account = 0, done_cid = 0;
    pthread_mutex_lock(&G.sip_lock);
    if (sip_id < MAX_SIPS) {
        if (G.sips[sip_id].arg_blob) {
            snprintf(arg_storage, sizeof(arg_storage), "%s", G.sips[sip_id].arg_blob);
        }
        chans[0] = G.sips[sip_id].step_a0;
        chans[1] = G.sips[sip_id].step_a1;
        account  = G.sips[sip_id].step_a2;
        done_cid = G.sips[sip_id].step_a3;
    }
    pthread_mutex_unlock(&G.sip_lock);

    uint64_t done_type[4] = {0, 0, 0, 0};
    bool     has_done     = false;
    bool     has_cfg      = false;
    uint64_t cfg_aid      = 0ULL;
    uint64_t cfg_ptr      = 0ULL;
    uint64_t cfg_type[4]  = {0, 0, 0, 0};
    ActorCallSlot slots[16];
    size_t n_slots = 0;
    memset(slots, 0, sizeof(slots));

    char *line = arg_storage;
    size_t line_idx = 0;
    while (*line != '\0') {
        char *nl = strchr(line, '\n');
        if (nl) *nl = '\0';
        if (line[0] == 'c' && line[1] == 'h' && line[2] >= '0' && line[2] <= '3' && line[3] == '=') {
            /* New multi-channel format: `ch<k>=<cid>:<typeHex64>` */
            size_t ci = (size_t)(line[2] - '0');
            const char *col = strchr(line + 4, ':');
            if (col && step_parse_hex64(col + 1, chan_types[ci])) {
                chans[ci] = step_parse_u64(line + 4);
                ch_set_mask |= (1ULL << ci);
            }
        } else if (strncmp(line, "cfg=", 4) == 0) {
            /* Startup frozen config: `cfg=<aid>:<ptrHex16>:<typeHex64>` */
            const char *c1 = strchr(line + 4, ':');
            if (c1) {
                const char *c2 = strchr(c1 + 1, ':');
                if (c2 && (size_t)(c2 - (c1 + 1)) == 16 &&
                    step_parse_hex16(c1 + 1, &cfg_ptr) &&
                    step_parse_hex64(c2 + 1, cfg_type)) {
                    cfg_aid = step_parse_u64(line + 4);
                    if (slab_base_of_ptr(cfg_ptr) != 0ULL) {
                        has_cfg = true;
                    }
                }
            }
        } else if (strncmp(line, "acc=", 4) == 0) {
            account = step_parse_u64(line + 4);
        } else if (strncmp(line, "done=", 5) == 0) {
            const char *col = strchr(line + 5, ':');
            if (col) {
                done_cid = step_parse_u64(line + 5);
                if (step_parse_hex64(col + 1, done_type)) has_done = true;
            } else if (step_parse_hex64(line + 5, done_type)) {
                has_done = true;
            }
        } else if (strncmp(line, "slot=", 5) == 0 && n_slots < 16) {
            const char *s = line + 5;
            if (strlen(s) >= 64 + 1 + 64 + 1 + 64 && s[64] == ':' && s[129] == ':') {
                if (step_parse_hex64(s, slots[n_slots].target) &&
                    step_parse_hex64(s + 65, slots[n_slots].arg_type) &&
                    step_parse_hex64(s + 130, slots[n_slots].ret_type)) {
                    n_slots++;
                }
            }
        } else if (line_idx == 0) {
            if (step_parse_hex64(line, chan_types[0])) ch_set_mask |= (1ULL << 0);
        } else if (line_idx == 1) {
            if (step_parse_hex64(line, chan_types[1])) ch_set_mask |= (1ULL << 1);
        }
        line_idx++;
        if (!nl) break;
        line = nl + 1;
    }

    HeldArena held_arenas[ACTOR_MAX_ARENAS];
    HeldOwned held_owned[ACTOR_MAX_OWNED];
    memset(held_arenas, 0, sizeof(held_arenas));
    memset(held_owned, 0, sizeof(held_owned));

    ActorLineReader line_reader;
    memset(&line_reader, 0, sizeof(line_reader));

    /* Initial state = ctor0Word(0) = 1; initial event = init (1) or okCfg (tag=5) if `cfg=` passed. */
    uint64_t state_word = 1ULL;
    uint64_t event_word = 1ULL;
    if (has_cfg) {
        uint64_t cfg_sb = slab_base_of_ptr(cfg_ptr);
        if ((cfg_ptr & 1ULL) != 0ULL || cfg_sb == 0ULL ||
            !ixos_walk_ixcc_slab((uint8_t *)(uintptr_t)cfg_sb, cfg_ptr, false) ||
            !actor_add_arena(held_arenas, ACTOR_MAX_ARENAS, cfg_sb, cfg_aid, cfg_type)) {
            (void)do_drop(cfg_aid);
            if (has_done) {
                (void)do_send(done_cid, IXOS_MSG_INLINE_WORD, 73ULL, 0, done_type);
            }
            return 73ULL;
        }
        uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, 5, 0);
        if (!ev) {
            (void)do_drop(cfg_aid);
            if (has_done) {
                (void)do_send(done_cid, IXOS_MSG_INLINE_WORD, 65ULL, 0, done_type);
            }
            return 65ULL;
        }
        *(uint64_t *)(uintptr_t)(ev + 8ULL)  = cfg_ptr;
        *(uint64_t *)(uintptr_t)(ev + 16ULL) = 1ULL;
        event_word = ev;
    }
    uint64_t exit_code  = 0ULL;
    size_t   last_failed_compact_extra = 0;

    for (;;) {
        *(uint64_t *)(region + 16) = stack_budget;
        uint64_t call_args[4] = { state_word, event_word, 0ULL, 0ULL };
        uint64_t res_word = 0ULL;
        uint64_t st = ixos_call_ixcc_pure(entry_addr, region_base, call_args, &res_word);
        if (st != 0ULL) { exit_code = (st <= 4ULL) ? (64ULL + st) : 70ULL; break; }

        if (!actor_in_writable_slab(region, held_owned, ACTOR_MAX_OWNED, res_word)) {
            exit_code = 77ULL;
            break;
        }
        uint64_t res_sb = slab_base_of_ptr(res_word);
        uint64_t res_hi = (res_sb != 0ULL) ? (res_sb + SLAB_BYTES) : (region_base + SLAB_BYTES);
        uint64_t hdr  = *(const uint64_t *)(uintptr_t)res_word;
        uint64_t scan = hdr & 0xFFULL;
        uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
        if (scan > (res_hi - (res_word + 8ULL)) / 8ULL) {
            exit_code = 77ULL;
            break;
        }

        uint64_t f0 = (scan >= 1) ? *(const uint64_t *)(uintptr_t)(res_word + 8ULL)  : 0ULL;
        uint64_t f1 = (scan >= 2) ? *(const uint64_t *)(uintptr_t)(res_word + 16ULL) : 0ULL;
        uint64_t f2 = (scan >= 3) ? *(const uint64_t *)(uintptr_t)(res_word + 24ULL) : 0ULL;
        uint64_t f3 = (scan >= 4) ? *(const uint64_t *)(uintptr_t)(res_word + 32ULL) : 0ULL;
        uint64_t f4 = (scan >= 5) ? *(const uint64_t *)(uintptr_t)(res_word + 40ULL) : 0ULL;

        /* Recycle the consumed 1-cell `ActorStep` wrapper back onto `region`'s free list. */
        ixos_ixcc_recycle_cell_w(region, held_owned, ACTOR_MAX_OWNED, res_word);

        if (tag == 0ULL) { /* exit(code) */
            exit_code = (f0 >> 1) & 0xFFULL;
            break;
        } else if (tag == 1ULL) { /* yield(next) */
            state_word = f0;
            event_word = 1ULL; /* ActorEvent.init */
            /* Compact dead extra slabs BEFORE yielding so sibling SIPs can reuse them immediately! */
            actor_try_boundary_compact(region, stack_budget,
                                       held_arenas, ACTOR_MAX_ARENAS,
                                       held_owned, ACTOR_MAX_OWNED,
                                       &state_word, &event_word, &last_failed_compact_extra,
                                       do_alloc, do_free);
            do_yield();
        } else if (tag == 2ULL) { /* log(code, v0, v1, next) */
            uint64_t lc = f0 >> 1;
            uint64_t v0 = f1 >> 1;
            uint64_t v1 = f2 >> 1;
            state_word  = f3;
            char lbuf[160];
            int ln = snprintf(lbuf, sizeof(lbuf), "actor-log tag=%llu v0=%llu v1=%llu\n",
                              (unsigned long long)lc, (unsigned long long)v0,
                              (unsigned long long)v1);
            if (ln > 0) (void)do_io(IXOS_IO_WRITE, 1, lbuf, (uint64_t)ln);
            event_word = 1ULL;
        } else if (tag == 3ULL || tag == 4ULL || tag == 9ULL) {
            /* sendFrozen(3) / sendOwned(4) / sendFrozenAlt(9)(chanIdx, val, next) */
            bool want_owned = (tag == 4ULL);
            uint64_t ch_idx = f0 >> 1;
            uint64_t val    = f1;
            state_word      = f2;
            uint64_t ci     = (ch_idx < 4ULL) ? ch_idx : 0ULL;
            uint64_t ch     = chans[ci];
            const uint64_t *cta = chan_types[ci];
            int64_t rc = -1;

            int ai = actor_find_arena(held_arenas, ACTOR_MAX_ARENAS, val);
            int oi = actor_find_owned(held_owned, ACTOR_MAX_OWNED, val);
            bool oi_excl = actor_owned_is_exclusive(region, held_owned, ACTOR_MAX_OWNED,
                                                    oi, val, cta, state_word);
            #define ACTOR_SEND_BACKPRESSURE(CH, KIND, A0, OFF, TA) do { \
                do { \
                    rc = do_send((CH), (KIND), (A0), (OFF), (TA)); \
                    if (rc == -11LL) do_yield(); \
                } while (rc == -11LL); \
            } while (0)
            if (!want_owned && ai >= 0 && memcmp(held_arenas[ai].type_addr, cta, 32) == 0) {
                /* 100% ZERO-COPY forwarding of an already-frozen `PF_R` arena! */
                ACTOR_SEND_BACKPRESSURE(ch, IXOS_MSG_FROZEN, held_arenas[ai].aid,
                                        val - held_arenas[ai].base, cta);
            } else if (want_owned && oi_excl) {
                /* 100% ZERO-COPY forwarding of an exclusive unique `!` `OWNED` slab! */
                uint8_t *ob = (uint8_t *)(uintptr_t)held_owned[oi].base;
                if (ixos_walk_ixcc_slab(ob, val, false)) {
                    ACTOR_SEND_BACKPRESSURE(ch, IXOS_MSG_OWNED, held_owned[oi].base,
                                            val - held_owned[oi].base, cta);
                    if (rc == 0) held_owned[oi].used = false;
                }
            } else if (!want_owned && oi_excl) {
                /* Seal & freeze an exclusive held `OWNED` slab in place and send zero-copy `PF_R`! */
                uint8_t *ob = (uint8_t *)(uintptr_t)held_owned[oi].base;
                if (ixos_walk_ixcc_slab(ob, val, true)) {
                    int64_t aid = do_freeze(ob, cta);
                    if (aid >= 0) {
                        ACTOR_SEND_BACKPRESSURE(ch, IXOS_MSG_FROZEN, (uint64_t)aid,
                                                val - held_owned[oi].base, cta);
                        (void)do_drop((uint64_t)aid);
                        held_owned[oi].used = false;
                    }
                }
            } else if ((val & 1ULL) != 0ULL) {
                ACTOR_SEND_BACKPRESSURE(ch, IXOS_MSG_INLINE_WORD, val >> 1, 0, cta);
            } else {
                /* Evacuate newly constructed Lean object from `region` + extra slabs into 1 slab! */
                uint8_t *dst = (uint8_t *)do_alloc(4);
                if (dst) {
                    uint64_t srcs[356];
                    size_t nsrc = actor_collect_src_slabs(region,
                                                          held_arenas, ACTOR_MAX_ARENAS,
                                                          held_owned, ACTOR_MAX_OWNED, srcs, 356);
                    uint64_t out_root = 0ULL;
                    if (ixos_evacuate_ixcc_graph(dst, val, srcs, nsrc, !want_owned, &out_root)) {
                        uint64_t db = (uint64_t)(uintptr_t)dst;
                        if (want_owned) {
                            ACTOR_SEND_BACKPRESSURE(ch, IXOS_MSG_OWNED, db, out_root - db, cta);
                            if (rc != 0) (void)do_free(dst);
                        } else {
                            int64_t aid = do_freeze(dst, cta);
                            if (aid >= 0) {
                                ACTOR_SEND_BACKPRESSURE(ch, IXOS_MSG_FROZEN, (uint64_t)aid,
                                                        out_root - db, cta);
                                (void)do_drop((uint64_t)aid);
                            } else {
                                (void)do_free(dst);
                            }
                        }
                    } else {
                        (void)do_free(dst);
                    }
                }
                ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, val);
            }
            #undef ACTOR_SEND_BACKPRESSURE

            if (rc == 0) {
                uint64_t ev = ixos_ixcc_alloc_cell(region, 1, 2, 1, 0); /* okWord 0 */
                if (!ev) { exit_code = 65ULL; break; }
                *(uint64_t *)(uintptr_t)(ev + 8ULL) = 1ULL;
                event_word = ev;
            } else {
                uint64_t ev = ixos_ixcc_alloc_cell(region, 1, 2, 3, 0); /* err 1 */
                if (!ev) { exit_code = 65ULL; break; }
                *(uint64_t *)(uintptr_t)(ev + 8ULL) = 3ULL;
                event_word = ev;
            }
        } else if (tag == 5ULL) { /* recv(chanIdx, next) */
            uint64_t ch_idx = f0 >> 1;
            state_word      = f1;
            uint64_t ci     = (ch_idx < 4ULL) ? ch_idx : 0ULL;
            uint64_t ch     = chans[ci];
            const uint64_t *cta = chan_types[ci];
            uint16_t ev_tag = (ci == 1ULL || ci == 3ULL) ? 4 : 2; /* okReply(4) on chan1/3, okObj(2) on chan0/2 */

            /* Reclaim dead PF_R arenas, dead owned slabs & compact extra slabs BEFORE blocking! */
            uint64_t dummy_ev = 1ULL;
            actor_release_dead_arenas(region, held_arenas, ACTOR_MAX_ARENAS,
                                      held_owned, ACTOR_MAX_OWNED,
                                      state_word, dummy_ev, do_drop);
            actor_release_dead_owned(region, held_owned, ACTOR_MAX_OWNED,
                                     state_word, dummy_ev, do_free);
            actor_try_boundary_compact(region, stack_budget,
                                       held_arenas, ACTOR_MAX_ARENAS,
                                       held_owned, ACTOR_MAX_OWNED,
                                       &state_word, &dummy_ev, &last_failed_compact_extra,
                                       do_alloc, do_free);

            struct ixos_msg m = {0, 0, 0};
            int64_t rc = do_recv(ch, 4, &m);
            if (rc != 0) {
                uint64_t ev = ixos_ixcc_alloc_cell(region, 1, 2, 3, 0); /* err 1 */
                if (!ev) { exit_code = 65ULL; break; }
                *(uint64_t *)(uintptr_t)(ev + 8ULL) = 3ULL;
                event_word = ev;
            } else if (m.kind == IXOS_MSG_INLINE_WORD) {
                uint64_t ev = ixos_ixcc_alloc_cell(region, 1, 2, 1, 0); /* okWord */
                if (!ev) { exit_code = 65ULL; break; }
                *(uint64_t *)(uintptr_t)(ev + 8ULL) = (m.value << 1) | 1ULL;
                event_word = ev;
            } else if (m.kind == IXOS_MSG_FROZEN) {
                uint64_t sb = 0ULL;
                if (!actor_validate_frozen_msg(&m, do_drop, &sb)) {
                    uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else if (!actor_add_arena(held_arenas, ACTOR_MAX_ARENAS, sb, m.handle, cta)) {
                    (void)do_drop(m.handle);
                    uint64_t ev = actor_mk_u64_ev(region, 3, 12ULL); /* ENOMEM */
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else {
                    uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, ev_tag, 0); /* okObj / okReply */
                    if (!ev) { exit_code = 65ULL; break; }
                    *(uint64_t *)(uintptr_t)(ev + 8ULL)  = m.value;
                    *(uint64_t *)(uintptr_t)(ev + 16ULL) = ((m.kind) << 1) | 1ULL;
                    event_word = ev;
                }
            } else if (m.kind == IXOS_MSG_OWNED) {
                uint64_t sb = 0ULL;
                if (!actor_validate_owned_msg(&m, do_free, &sb)) {
                    uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else if (!actor_add_owned(held_owned, ACTOR_MAX_OWNED, sb, m.value, cta)) {
                    (void)do_free((void *)(uintptr_t)sb);
                    uint64_t ev = actor_mk_u64_ev(region, 3, 12ULL); /* ENOMEM */
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else {
                    uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, ev_tag, 0); /* okObj / okReply */
                    if (!ev) { exit_code = 65ULL; break; }
                    *(uint64_t *)(uintptr_t)(ev + 8ULL)  = m.value;
                    *(uint64_t *)(uintptr_t)(ev + 16ULL) = ((m.kind) << 1) | 1ULL;
                    event_word = ev;
                }
            } else {
                uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL);
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            }
        } else if (tag == 6ULL || tag == 7ULL || tag == 8ULL) {
            /* callWord(6) / callFrozen(7) / callOwned(8)(slotIdx, arg, retOwned, next) */
            uint64_t sidx      = f0 >> 1;
            uint64_t arg_raw   = f1;
            uint64_t ret_owned = f2 >> 1;
            state_word         = f3;

            bool call_ok = false;
            struct ixos_msg m = {0, 0, 0};
            uint64_t fbip_meta = 0ULL;

            if (sidx < n_slots) {
                const ActorCallSlot *sl = &slots[sidx];
                int64_t reply_cid = do_open_chan(IXOS_SELF_SIP, sl->ret_type, 1);
                if (reply_cid >= 0) {
                    struct ixos_spawn_arg sa[2];
                    memset(sa, 0, sizeof(sa));
                    sa[1].kind   = IXOS_SPAWN_ARG_CHAN_SEND;
                    sa[1].arg0   = (uint64_t)reply_cid;
                    sa[1].offset = ret_owned;
                    sa[1].cls    = 0;
                    memcpy(sa[1].type_addr, sl->ret_type, 32);

                    bool arg_ready = false;
                    uint64_t in_ptr = 0ULL, bump_before = 0ULL;
                    int oi_transfer = -1;
                    int64_t tmp_aid = -1;

                    if (tag == 6ULL) { /* callWord */
                        sa[0].kind = IXOS_SPAWN_ARG_WORD;
                        sa[0].arg0 = arg_raw >> 1;
                        memcpy(sa[0].type_addr, sl->arg_type, 32);
                        arg_ready = true;
                    } else if (tag == 7ULL) { /* callFrozen */
                        int ai = actor_find_arena(held_arenas, ACTOR_MAX_ARENAS, arg_raw);
                        if (ai >= 0) {
                            sa[0].kind   = IXOS_SPAWN_ARG_FROZEN;
                            sa[0].arg0   = held_arenas[ai].aid;
                            sa[0].offset = arg_raw - held_arenas[ai].base;
                            /* Pass the arena's true typeAddr so Monitor rejects mismatches! */
                            memcpy(sa[0].type_addr, held_arenas[ai].type_addr, 32);
                            arg_ready = true;
                        } else {
                            uint8_t *dst = (uint8_t *)do_alloc(4);
                            if (dst) {
                                uint64_t srcs[356];
                                size_t nsrc = actor_collect_src_slabs(region,
                                                                      held_arenas, ACTOR_MAX_ARENAS,
                                                                      held_owned, ACTOR_MAX_OWNED,
                                                                      srcs, 356);
                                uint64_t out_root = 0ULL;
                                if (ixos_evacuate_ixcc_graph(dst, arg_raw, srcs, nsrc, true, &out_root)) {
                                    tmp_aid = do_freeze(dst, sl->arg_type);
                                    if (tmp_aid >= 0) {
                                        sa[0].kind   = IXOS_SPAWN_ARG_FROZEN;
                                        sa[0].arg0   = (uint64_t)tmp_aid;
                                        sa[0].offset = out_root - (uint64_t)(uintptr_t)dst;
                                        memcpy(sa[0].type_addr, sl->arg_type, 32);
                                        arg_ready = true;
                                    } else {
                                        (void)do_free(dst);
                                    }
                                } else {
                                    (void)do_free(dst);
                                }
                            }
                            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, arg_raw);
                        }
                    } else { /* callOwned (8) */
                        int oi = actor_find_owned(held_owned, ACTOR_MAX_OWNED, arg_raw);
                        if (oi >= 0 && actor_owned_is_exclusive(region, held_owned, ACTOR_MAX_OWNED, oi,
                                                                arg_raw, held_owned[oi].type_addr,
                                                                state_word)) {
                            uint64_t sb = held_owned[oi].base;
                            in_ptr = arg_raw;
                            bump_before = *(const uint64_t *)(uintptr_t)(sb + 24ULL);
                            sa[0].kind   = IXOS_SPAWN_ARG_OWNED;
                            sa[0].arg0   = sb;
                            sa[0].offset = arg_raw - sb;
                            sa[0].cls    = 4;
                            memcpy(sa[0].type_addr, held_owned[oi].type_addr, 32);
                            oi_transfer = oi;
                            arg_ready = true;
                        } else if ((arg_raw & 1ULL) == 0ULL) {
                            uint8_t *dst = (uint8_t *)do_alloc(4);
                            if (dst) {
                                uint64_t srcs[356];
                                size_t nsrc = actor_collect_src_slabs(region,
                                                                      held_arenas, ACTOR_MAX_ARENAS,
                                                                      held_owned, ACTOR_MAX_OWNED,
                                                                      srcs, 356);
                                uint64_t out_root = 0ULL;
                                if (ixos_evacuate_ixcc_graph(dst, arg_raw, srcs, nsrc, false, &out_root)) {
                                    uint64_t db = (uint64_t)(uintptr_t)dst;
                                    in_ptr = out_root;
                                    bump_before = *(const uint64_t *)(uintptr_t)(db + 24ULL);
                                    sa[0].kind   = IXOS_SPAWN_ARG_OWNED;
                                    sa[0].arg0   = db;
                                    sa[0].offset = out_root - db;
                                    sa[0].cls    = 4;
                                    memcpy(sa[0].type_addr, sl->arg_type, 32);
                                    arg_ready = true;
                                } else {
                                    (void)do_free(dst);
                                }
                            }
                            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, arg_raw);
                        }
                    }

                    if (arg_ready) {
                        int64_t child = do_spawn_typed(account, sl->target, sa, 2);
                        if (tmp_aid >= 0) (void)do_drop((uint64_t)tmp_aid);
                        if (child < 0 && tag == 8ULL && oi_transfer < 0) {
                            (void)do_free((void *)(uintptr_t)sa[0].arg0);
                        }
                        if (child >= 0) {
                            if (oi_transfer >= 0) held_owned[oi_transfer].used = false;
                            if (do_recv((uint64_t)reply_cid, 4, &m) == 0) {
                                if (m.kind == IXOS_MSG_INLINE_WORD) {
                                    call_ok = true;
                                } else if (m.kind == IXOS_MSG_FROZEN) {
                                    uint64_t sb2 = 0ULL;
                                    if (actor_validate_frozen_msg(&m, do_drop, &sb2)) {
                                        if (actor_add_arena(held_arenas, ACTOR_MAX_ARENAS,
                                                            sb2, m.handle, sl->ret_type)) {
                                            call_ok = true;
                                        } else {
                                            (void)do_drop(m.handle);
                                        }
                                    }
                                } else if (m.kind == IXOS_MSG_OWNED) {
                                    uint64_t sb2 = 0ULL;
                                    if (actor_validate_owned_msg(&m, do_free, &sb2)) {
                                        if (actor_add_owned(held_owned, ACTOR_MAX_OWNED,
                                                            sb2, m.value, sl->ret_type)) {
                                            call_ok = true;
                                            if (tag == 8ULL && in_ptr != 0ULL) {
                                                uint64_t bump_after =
                                                    *(const uint64_t *)(uintptr_t)(sb2 + 24ULL);
                                                fbip_meta = (m.value == in_ptr &&
                                                             bump_after == bump_before) ? 1ULL : 0ULL;
                                            }
                                        } else {
                                            (void)do_free((void *)(uintptr_t)sb2);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if (!call_ok) {
                uint64_t ev = ixos_ixcc_alloc_cell(region, 1, 2, 3, 0); /* err 1 */
                if (!ev) { exit_code = 65ULL; break; }
                *(uint64_t *)(uintptr_t)(ev + 8ULL) = 3ULL;
                event_word = ev;
            } else if (m.kind == IXOS_MSG_INLINE_WORD) {
                uint64_t ev = ixos_ixcc_alloc_cell(region, 1, 2, 1, 0); /* okWord */
                if (!ev) { exit_code = 65ULL; break; }
                *(uint64_t *)(uintptr_t)(ev + 8ULL) = (m.value << 1) | 1ULL;
                event_word = ev;
            } else {
                uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, 2, 0); /* okObj */
                if (!ev) { exit_code = 65ULL; break; }
                *(uint64_t *)(uintptr_t)(ev + 8ULL)  = m.value;
                *(uint64_t *)(uintptr_t)(ev + 16ULL) = (fbip_meta << 1) | 1ULL;
                event_word = ev;
            }
        } else if (tag == 10ULL) { /* consoleReadLine(next) */
            state_word = f0;
            uint64_t dummy_ev = 1ULL;
            actor_release_dead_arenas(region, held_arenas, ACTOR_MAX_ARENAS,
                                      held_owned, ACTOR_MAX_OWNED,
                                      state_word, dummy_ev, do_drop);
            actor_release_dead_owned(region, held_owned, ACTOR_MAX_OWNED,
                                     state_word, dummy_ev, do_free);
            actor_try_boundary_compact(region, stack_budget,
                                       held_arenas, ACTOR_MAX_ARENAS,
                                       held_owned, ACTOR_MAX_OWNED,
                                       &state_word, &dummy_ev, &last_failed_compact_extra,
                                       do_alloc, do_free);
            bool got_eof = false;
            uint64_t line_len = 0ULL;
            uint64_t ba = actor_step_read_line(region, &line_reader, do_io, do_yield, do_alloc,
                                               &got_eof, &line_len);
            if (got_eof) {
                uint64_t ev = actor_mk_u64_ev(region, 3, 0ULL); /* err 0 */
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            } else {
                if (!ba) { exit_code = 65ULL; break; }
                uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, 6, 0); /* okBytes(ba, len) */
                if (!ev) { exit_code = 65ULL; break; }
                *(uint64_t *)(uintptr_t)(ev + 8ULL)  = ba;
                *(uint64_t *)(uintptr_t)(ev + 16ULL) = (line_len << 1) | 1ULL;
                event_word = ev;
            }
        } else if (tag == 11ULL) { /* consoleWrite(text, next) */
            uint64_t text_ptr = f0;
            state_word        = f1;
            char *wbuf = (char *)malloc(8193);
            bool ok = false;
            if (wbuf) {
                size_t wlen = 0;
                ok = actor_read_string(region, held_arenas, ACTOR_MAX_ARENAS,
                                       held_owned, ACTOR_MAX_OWNED,
                                       text_ptr, wbuf, 8193, &wlen);
                if (ok && wlen > 0) {
                    (void)do_io(IXOS_IO_WRITE_RAW, 1, wbuf, (uint64_t)wlen);
                }
                free(wbuf);
            }
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, text_ptr);
            uint64_t ev = actor_mk_u64_ev(region, ok ? 1 : 3, ok ? 0ULL : 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 12ULL) { /* lookupEntry(target, next) */
            uint64_t target_ptr = f0;
            state_word          = f1;
            uint64_t ta[4];
            int64_t cid = -1;
            if (actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                   held_owned, ACTOR_MAX_OWNED, target_ptr, ta)) {
                cid = do_lookup(ta);
            }
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, target_ptr);
            uint64_t ev = (cid >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)cid)
                                     : actor_mk_u64_ev(region, 3, 2ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 13ULL) { /* readStoreChunk(name, offset, next) */
            uint64_t name_ptr = f0;
            uint64_t offset   = f1 >> 1;
            state_word        = f2;
            char name_buf[256];
            size_t nlen = 0;
            bool name_ok = actor_read_string(region, held_arenas, ACTOR_MAX_ARENAS,
                                             held_owned, ACTOR_MAX_OWNED,
                                             name_ptr, name_buf, sizeof(name_buf), &nlen) &&
                           nlen > 0 && memchr(name_buf, '\0', nlen) == NULL;
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, name_ptr);
            if (!name_ok) {
                uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            } else {
                uint8_t *tmp = (uint8_t *)malloc(4096);
                if (!tmp) {
                    uint64_t ev = actor_mk_u64_ev(region, 3, 12ULL); /* ENOMEM */
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else {
                    struct ixos_store_read_req sreq;
                    sreq.name   = name_buf;
                    sreq.offset = offset;
                    int64_t got = do_io(IXOS_IO_READ_STORE_AT,
                                        (uint64_t)(uintptr_t)&sreq, tmp, 4093ULL);
                    if (got < 0) {
                        free(tmp);
                        uint64_t ev = actor_mk_u64_ev(region, 3, (uint64_t)(-got));
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    } else {
                        uint64_t got_u = (uint64_t)got;
                        uint64_t ba = actor_alloc_bytes_cell(region, tmp, got_u, do_alloc);
                        free(tmp);
                        if (!ba) { exit_code = 65ULL; break; }
                        uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, 6, 0); /* okBytes */
                        if (!ev) { exit_code = 65ULL; break; }
                        *(uint64_t *)(uintptr_t)(ev + 8ULL)  = ba;
                        *(uint64_t *)(uintptr_t)(ev + 16ULL) = (got_u << 1) | 1ULL;
                        event_word = ev;
                    }
                }
            }
        } else if (tag == 14ULL) { /* loadCodeChunks(chunks, next) */
            uint64_t chunks_ptr = f0;
            state_word          = f1;
            const size_t MAX_IMG = 2U * 1024U * 1024U;
            uint8_t *buf = (uint8_t *)malloc(MAX_IMG);
            bool ok = (buf != NULL);
            size_t total_len = 0;
            size_t nchunks = 0;
            uint64_t cur = chunks_ptr;
            while (ok && (cur & 1ULL) == 0ULL) {
                if (nchunks >= 512) { ok = false; break; }
                uint64_t hi = actor_readable_hi(region, held_arenas, ACTOR_MAX_ARENAS,
                                                held_owned, ACTOR_MAX_OWNED, cur);
                if (hi == 0ULL || cur + 24ULL > hi) { ok = false; break; }
                uint64_t chdr = *(const uint64_t *)(uintptr_t)cur;
                if ((chdr & 0xFFULL) != 2ULL || ((chdr >> 16) & 0xFFFFULL) != 1ULL) {
                    ok = false; break;
                }
                uint64_t head = *(const uint64_t *)(uintptr_t)(cur + 8ULL);
                uint64_t tail = *(const uint64_t *)(uintptr_t)(cur + 16ULL);
                size_t clen = 0;
                if (!actor_read_bytes_raw(region, held_arenas, ACTOR_MAX_ARENAS,
                                          held_owned, ACTOR_MAX_OWNED,
                                          head, buf + total_len, MAX_IMG - total_len,
                                          false, &clen)) {
                    ok = false; break;
                }
                total_len += clen;
                nchunks++;
                cur = tail;
            }
            if (ok && (cur != 1ULL || total_len == 0)) ok = false;
            int64_t cid = -1;
            if (ok) cid = do_load(buf, (uint64_t)total_len);
            if (buf) free(buf);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, chunks_ptr);
            uint64_t ev = (cid >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)cid)
                                     : actor_mk_u64_ev(region, 3, 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 15ULL) { /* openChan(typeHash, cap, next) */
            uint64_t ta_ptr = f0;
            uint64_t cap    = f1 >> 1;
            state_word      = f2;
            uint64_t ta[4];
            int64_t cid = -1;
            if (actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                   held_owned, ACTOR_MAX_OWNED, ta_ptr, ta)) {
                cid = do_open_chan(IXOS_SELF_SIP, ta, cap);
            }
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, ta_ptr);
            uint64_t ev = (cid >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)cid)
                                     : actor_mk_u64_ev(region, 3, 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 16ULL) { /* killSip(sid, next) */
            uint64_t target_sid = f0 >> 1;
            state_word          = f1;
            int64_t rc = do_kill(target_sid);
            uint64_t ev = (rc == 0) ? actor_mk_u64_ev(region, 1, 0ULL)
                                    : actor_mk_u64_ev(region, 3, 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 17ULL || tag == 27ULL) {
            /* spawnTyped(17)(target, args, next) / spawnTypedCaps(27)(target, capMask, args, next) */
            uint64_t target_ptr = f0;
            uint64_t cap_mask   = (tag == 27ULL) ? (f1 >> 1) : 0ULL;
            uint64_t args_ptr   = (tag == 27ULL) ? f2 : f1;
            state_word          = (tag == 27ULL) ? f3 : f2;
            uint64_t target_ta[4];
            struct ixos_spawn_arg sa[5];
            memset(sa, 0, sizeof(sa));
            uint64_t tmp_aids[5];
            size_t n_tmp_aids = 0;
            size_t nsa = 0;
            bool ok = actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                         held_owned, ACTOR_MAX_OWNED,
                                         target_ptr, target_ta);
            uint64_t cur = args_ptr;
            while (ok && (cur & 1ULL) == 0ULL) {
                if (nsa >= 5) { ok = false; break; }
                uint64_t hi = actor_readable_hi(region, held_arenas, ACTOR_MAX_ARENAS,
                                                held_owned, ACTOR_MAX_OWNED, cur);
                if (hi == 0ULL || cur + 24ULL > hi) { ok = false; break; }
                uint64_t chdr = *(const uint64_t *)(uintptr_t)cur;
                if ((chdr & 0xFFULL) != 2ULL || ((chdr >> 16) & 0xFFFFULL) != 1ULL) {
                    ok = false; break;
                }
                uint64_t a    = *(const uint64_t *)(uintptr_t)(cur + 8ULL);
                uint64_t tail = *(const uint64_t *)(uintptr_t)(cur + 16ULL);
                uint64_t ahi = actor_readable_hi(region, held_arenas, ACTOR_MAX_ARENAS,
                                                 held_owned, ACTOR_MAX_OWNED, a);
                if (ahi == 0ULL || a + 24ULL > ahi) { ok = false; break; }
                uint64_t ahdr  = *(const uint64_t *)(uintptr_t)a;
                uint64_t ascan = ahdr & 0xFFULL;
                uint64_t atag  = (ahdr >> 16) & 0xFFFFULL;
                if (ascan != 2ULL) { ok = false; break; }
                uint64_t af0 = *(const uint64_t *)(uintptr_t)(a + 8ULL);
                uint64_t af1 = *(const uint64_t *)(uintptr_t)(a + 16ULL);
                uint64_t arg_ta[4];
                if (!actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                        held_owned, ACTOR_MAX_OWNED, af1, arg_ta)) {
                    ok = false; break;
                }
                if (atag == 0ULL) { /* word */
                    if ((af0 & 1ULL) == 0ULL) { ok = false; break; }
                    sa[nsa].kind = IXOS_SPAWN_ARG_WORD;
                    sa[nsa].arg0 = af0 >> 1;
                    memcpy(sa[nsa].type_addr, arg_ta, 32);
                } else if (atag == 1ULL) { /* frozen */
                    if ((af0 & 1ULL) != 0ULL) { ok = false; break; }
                    uint8_t *dst = (uint8_t *)do_alloc(4);
                    if (!dst) { ok = false; break; }
                    uint64_t srcs[356];
                    size_t nsrc = actor_collect_src_slabs(region,
                                                          held_arenas, ACTOR_MAX_ARENAS,
                                                          held_owned, ACTOR_MAX_OWNED, srcs, 356);
                    uint64_t out_root = 0ULL;
                    if (!ixos_evacuate_ixcc_graph(dst, af0, srcs, nsrc, true, &out_root)) {
                        (void)do_free(dst);
                        ok = false; break;
                    }
                    int64_t aid = do_freeze(dst, arg_ta);
                    if (aid < 0) {
                        (void)do_free(dst);
                        ok = false; break;
                    }
                    tmp_aids[n_tmp_aids++] = (uint64_t)aid;
                    uint64_t db = (uint64_t)(uintptr_t)dst;
                    sa[nsa].kind   = IXOS_SPAWN_ARG_FROZEN;
                    sa[nsa].arg0   = (uint64_t)aid;
                    sa[nsa].offset = out_root - db;
                    sa[nsa].cls    = 0ULL;
                    memcpy(sa[nsa].type_addr, arg_ta, 32);
                } else if (atag == 2ULL) { /* chanSend */
                    if ((af0 & 1ULL) == 0ULL) { ok = false; break; }
                    sa[nsa].kind = IXOS_SPAWN_ARG_CHAN_SEND;
                    sa[nsa].arg0 = af0 >> 1;
                    memcpy(sa[nsa].type_addr, arg_ta, 32);
                } else if (atag == 3ULL) { /* chanRecv */
                    if ((af0 & 1ULL) == 0ULL) { ok = false; break; }
                    sa[nsa].kind = IXOS_SPAWN_ARG_CHAN_RECV;
                    sa[nsa].arg0 = af0 >> 1;
                    memcpy(sa[nsa].type_addr, arg_ta, 32);
                } else {
                    ok = false; break;
                }
                nsa++;
                cur = tail;
            }
            if (ok && cur != 1ULL) ok = false;
            int64_t child = -1;
            if (ok) {
                if (tag == 27ULL) {
                    pthread_mutex_lock(&G.sip_lock);
                    if (sip_id < MAX_SIPS) G.sips[sip_id].pending_spawn_cap_mask = cap_mask;
                    pthread_mutex_unlock(&G.sip_lock);
                }
                child = do_spawn_typed(account, target_ta, sa, (uint64_t)nsa);
            }
            for (size_t i = 0; i < n_tmp_aids; i++) {
                (void)do_drop(tmp_aids[i]);
            }
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, target_ptr);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, args_ptr);
            uint64_t ev = (child >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)child)
                                       : actor_mk_u64_ev(region, 3, 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 18ULL) { /* callPureFrozen(target, argType, retType, val, next) */
            uint64_t target_ptr = f0;
            uint64_t arg_ta_ptr = f1;
            uint64_t ret_ta_ptr = f2;
            uint64_t val        = f3;
            state_word          = f4;
            uint64_t target_ta[4], arg_ta[4], ret_ta[4];
            bool call_ok = false;
            struct ixos_msg m = {0, 0, 0};
            if (actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                   held_owned, ACTOR_MAX_OWNED, target_ptr, target_ta) &&
                actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                   held_owned, ACTOR_MAX_OWNED, arg_ta_ptr, arg_ta) &&
                actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                   held_owned, ACTOR_MAX_OWNED, ret_ta_ptr, ret_ta)) {
                int64_t reply_cid = do_open_chan(IXOS_SELF_SIP, ret_ta, 1);
                if (reply_cid >= 0) {
                    struct ixos_spawn_arg sa[2];
                    memset(sa, 0, sizeof(sa));
                    sa[1].kind   = IXOS_SPAWN_ARG_CHAN_SEND;
                    sa[1].arg0   = (uint64_t)reply_cid;
                    sa[1].offset = 0ULL;
                    sa[1].cls    = 0ULL;
                    memcpy(sa[1].type_addr, ret_ta, 32);

                    bool arg_ready = false;
                    int64_t tmp_aid = -1;
                    int ai = actor_find_arena(held_arenas, ACTOR_MAX_ARENAS, val);
                    if (ai >= 0) {
                        sa[0].kind   = IXOS_SPAWN_ARG_FROZEN;
                        sa[0].arg0   = held_arenas[ai].aid;
                        sa[0].offset = val - held_arenas[ai].base;
                        memcpy(sa[0].type_addr, held_arenas[ai].type_addr, 32);
                        arg_ready = true;
                    } else if ((val & 1ULL) == 0ULL) {
                        uint8_t *dst = (uint8_t *)do_alloc(4);
                        if (dst) {
                            uint64_t srcs[356];
                            size_t nsrc = actor_collect_src_slabs(region,
                                                                  held_arenas, ACTOR_MAX_ARENAS,
                                                                  held_owned, ACTOR_MAX_OWNED,
                                                                  srcs, 356);
                            uint64_t out_root = 0ULL;
                            if (ixos_evacuate_ixcc_graph(dst, val, srcs, nsrc, true, &out_root)) {
                                tmp_aid = do_freeze(dst, arg_ta);
                                if (tmp_aid >= 0) {
                                    sa[0].kind   = IXOS_SPAWN_ARG_FROZEN;
                                    sa[0].arg0   = (uint64_t)tmp_aid;
                                    sa[0].offset = out_root - (uint64_t)(uintptr_t)dst;
                                    memcpy(sa[0].type_addr, arg_ta, 32);
                                    arg_ready = true;
                                } else {
                                    (void)do_free(dst);
                                }
                            } else {
                                (void)do_free(dst);
                            }
                        }
                    }

                    if (arg_ready) {
                        int64_t child = do_spawn_typed(account, target_ta, sa, 2);
                        if (tmp_aid >= 0) (void)do_drop((uint64_t)tmp_aid);
                        if (child >= 0 && do_recv((uint64_t)reply_cid, 4, &m) == 0) {
                            if (m.kind == IXOS_MSG_INLINE_WORD) {
                                call_ok = true;
                            } else if (m.kind == IXOS_MSG_FROZEN) {
                                (void)do_drop(m.handle);
                            } else if (m.kind == IXOS_MSG_OWNED) {
                                uint64_t sb = slab_base_of_id(m.handle);
                                if (sb == 0ULL) sb = slab_base_of_ptr(m.value);
                                if (sb != 0ULL) (void)do_free((void *)(uintptr_t)sb);
                            }
                        }
                    }
                }
            }
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, target_ptr);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, arg_ta_ptr);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, ret_ta_ptr);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, val);
            uint64_t ev = call_ok ? actor_mk_u64_ev(region, 1, m.value)
                                  : actor_mk_u64_ev(region, 3, 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 19ULL || tag == 22ULL) {
            /* sendChan(19) / sendCatChan(22)(cid, typeHash, val, next) */
            uint64_t ch      = f0 >> 1;
            uint64_t cta_ptr = f1;
            uint64_t val     = f2;
            state_word       = f3;
            uint64_t cta[4];
            int64_t rc = -1;
            bool cta_ok = actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                             held_owned, ACTOR_MAX_OWNED,
                                             cta_ptr, cta);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, cta_ptr);
            if (cta_ok) {
                int ai = actor_find_arena(held_arenas, ACTOR_MAX_ARENAS, val);
                int oi = actor_find_owned(held_owned, ACTOR_MAX_OWNED, val);
                bool oi_excl = actor_owned_is_exclusive(region, held_owned, ACTOR_MAX_OWNED, oi, val,
                                                        cta, state_word);
                #define ACTOR_SEND_CHAN_BP(CH, KIND, A0, OFF, TA) do { \
                    do { \
                        rc = do_send((CH), (KIND), (A0), (OFF), (TA)); \
                        if (rc == -11LL) do_yield(); \
                    } while (rc == -11LL); \
                } while (0)
                if (ai >= 0 && memcmp(held_arenas[ai].type_addr, cta, 32) == 0) {
                    ACTOR_SEND_CHAN_BP(ch, IXOS_MSG_FROZEN, held_arenas[ai].aid,
                                       val - held_arenas[ai].base, cta);
                } else if (oi_excl) {
                    uint8_t *ob = (uint8_t *)(uintptr_t)held_owned[oi].base;
                    if (ixos_walk_ixcc_slab(ob, val, true)) {
                        int64_t aid = do_freeze(ob, cta);
                        if (aid >= 0) {
                            ACTOR_SEND_CHAN_BP(ch, IXOS_MSG_FROZEN, (uint64_t)aid,
                                               val - held_owned[oi].base, cta);
                            (void)do_drop((uint64_t)aid);
                            held_owned[oi].used = false;
                        }
                    }
                } else if ((val & 1ULL) != 0ULL) {
                    ACTOR_SEND_CHAN_BP(ch, IXOS_MSG_INLINE_WORD, val >> 1, 0, cta);
                } else {
                    uint8_t *dst = (uint8_t *)do_alloc(4);
                    if (dst) {
                        uint64_t srcs[356];
                        size_t nsrc = actor_collect_src_slabs(region,
                                                              held_arenas, ACTOR_MAX_ARENAS,
                                                              held_owned, ACTOR_MAX_OWNED,
                                                              srcs, 356);
                        uint64_t out_root = 0ULL;
                        if (ixos_evacuate_ixcc_graph(dst, val, srcs, nsrc, true, &out_root)) {
                            uint64_t db = (uint64_t)(uintptr_t)dst;
                            int64_t aid = do_freeze(dst, cta);
                            if (aid >= 0) {
                                ACTOR_SEND_CHAN_BP(ch, IXOS_MSG_FROZEN, (uint64_t)aid,
                                                   out_root - db, cta);
                                (void)do_drop((uint64_t)aid);
                            } else {
                                (void)do_free(dst);
                            }
                        } else {
                            (void)do_free(dst);
                        }
                    }
                    ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, val);
                }
                #undef ACTOR_SEND_CHAN_BP
            } else {
                ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, val);
            }
            uint64_t ev = (rc == 0) ? actor_mk_u64_ev(region, 1, 0ULL)
                                    : actor_mk_u64_ev(region, 3, 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 20ULL) { /* recvChan(cid, typeHash, evTag, next) */
            uint64_t ch      = f0 >> 1;
            uint64_t cta_ptr = f1;
            uint16_t ev_tag  = (uint16_t)(f2 >> 1);
            state_word       = f3;
            uint64_t cta[4];
            bool cta_ok = actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                             held_owned, ACTOR_MAX_OWNED,
                                             cta_ptr, cta);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, cta_ptr);
            if (!cta_ok || ev_tag > 0x7EFFU) {
                uint64_t ev = actor_mk_u64_ev(region, 3, 1ULL);
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            } else {
                uint64_t dummy_ev = 1ULL;
                actor_release_dead_arenas(region, held_arenas, ACTOR_MAX_ARENAS,
                                          held_owned, ACTOR_MAX_OWNED,
                                          state_word, dummy_ev, do_drop);
                actor_release_dead_owned(region, held_owned, ACTOR_MAX_OWNED,
                                         state_word, dummy_ev, do_free);
                actor_try_boundary_compact(region, stack_budget,
                                           held_arenas, ACTOR_MAX_ARENAS,
                                           held_owned, ACTOR_MAX_OWNED,
                                           &state_word, &dummy_ev, &last_failed_compact_extra,
                                           do_alloc, do_free);
                struct ixos_msg m = {0, 0, 0};
                int64_t rc = do_recv(ch, 4, &m);
                if (rc != 0) {
                    uint64_t ev = actor_mk_u64_ev(region, 3, 1ULL);
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else if (m.kind == IXOS_MSG_INLINE_WORD) {
                    uint64_t ev = actor_mk_u64_ev(region, 1, m.value);
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else if (m.kind == IXOS_MSG_FROZEN) {
                    uint64_t sb = 0ULL;
                    if (!actor_validate_frozen_msg(&m, do_drop, &sb)) {
                        uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    } else if (!actor_add_arena(held_arenas, ACTOR_MAX_ARENAS, sb, m.handle, cta)) {
                        (void)do_drop(m.handle);
                        uint64_t ev = actor_mk_u64_ev(region, 3, 12ULL); /* ENOMEM */
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    } else {
                        uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, ev_tag, 0);
                        if (!ev) { exit_code = 65ULL; break; }
                        *(uint64_t *)(uintptr_t)(ev + 8ULL)  = m.value;
                        *(uint64_t *)(uintptr_t)(ev + 16ULL) =
                            ((m.value & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                        event_word = ev;
                    }
                } else if (m.kind == IXOS_MSG_OWNED) {
                    uint64_t sb = 0ULL;
                    if (!actor_validate_owned_msg(&m, do_free, &sb)) {
                        uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    } else if (!actor_add_owned(held_owned, ACTOR_MAX_OWNED, sb, m.value, cta)) {
                        (void)do_free((void *)(uintptr_t)sb);
                        uint64_t ev = actor_mk_u64_ev(region, 3, 12ULL); /* ENOMEM */
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    } else {
                        uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, ev_tag, 0);
                        if (!ev) { exit_code = 65ULL; break; }
                        *(uint64_t *)(uintptr_t)(ev + 8ULL)  = m.value;
                        *(uint64_t *)(uintptr_t)(ev + 16ULL) = (m.kind << 1) | 1ULL;
                        event_word = ev;
                    }
                } else {
                    uint64_t ev = actor_mk_u64_ev(region, 3, 1ULL);
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                }
            }
        } else if (tag == 21ULL) { /* spawnRaw(target, a0, a1, a2, next) */
            uint64_t target_ptr = f0;
            uint64_t sa0        = f1 >> 1;
            uint64_t sa1        = f2 >> 1;
            uint64_t sa2        = f3 >> 1;
            state_word          = f4;
            uint64_t target_ta[4];
            int64_t child = -1;
            if (actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                   held_owned, ACTOR_MAX_OWNED,
                                   target_ptr, target_ta)) {
                child = do_spawn(account, target_ta, sa0, sa1, sa2);
            }
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, target_ptr);
            uint64_t ev = (child >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)child)
                                       : actor_mk_u64_ev(region, 3, 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 23ULL) { /* getBootInfo(next) */
            state_word = f0;
            uint64_t packed = ((chans[0] & 0xFFFFULL) << 32) |
                              ((chans[1] & 0xFFFFULL) << 16) |
                              (account & 0xFFFFULL);
            uint64_t ev = actor_mk_u64_ev(region, 1, packed);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 24ULL) { /* stageCodeChunk(chunk : ByteArray, flags : u64, next) */
            uint64_t chunk_ptr = f0;
            uint64_t flags     = f1 >> 1; /* 0 = append, 1 = append+load, 2 = abort/reset */
            state_word         = f2;
            const size_t MAX_IMG = 2U * 1024U * 1024U;
            uint64_t ev = 0ULL;
            if (flags == 2ULL) {
                pthread_mutex_lock(&G.sip_lock);
                if (sip_id < MAX_SIPS && G.sips[sip_id].code_stage_buf) {
                    free(G.sips[sip_id].code_stage_buf);
                    G.sips[sip_id].code_stage_buf = NULL;
                    G.sips[sip_id].code_stage_len = 0;
                    G.sips[sip_id].code_stage_cap = 0;
                }
                pthread_mutex_unlock(&G.sip_lock);
                ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, chunk_ptr);
                ev = actor_mk_u64_ev(region, 1, 0ULL);
            } else {
                uint8_t tmp[4096];
                size_t clen = 0;
                bool ok = actor_read_bytes_raw(region, held_arenas, ACTOR_MAX_ARENAS,
                                               held_owned, ACTOR_MAX_OWNED,
                                               chunk_ptr, tmp, sizeof(tmp), false, &clen);
                ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, chunk_ptr);
                uint8_t *load_copy = NULL;
                size_t   load_len  = 0;
                pthread_mutex_lock(&G.sip_lock);
                if (ok && sip_id < MAX_SIPS) {
                    SipExecSlot *sl = &G.sips[sip_id];
                    if (sl->code_stage_len + clen > MAX_IMG) {
                        ok = false;
                    } else if (clen > 0) {
                        if (sl->code_stage_len + clen > sl->code_stage_cap) {
                            size_t ncap = (sl->code_stage_cap == 0) ? 65536U : sl->code_stage_cap * 2U;
                            while (ncap < sl->code_stage_len + clen) ncap *= 2U;
                            if (ncap > MAX_IMG) ncap = MAX_IMG;
                            uint8_t *nb = (uint8_t *)realloc(sl->code_stage_buf, ncap);
                            if (!nb) { ok = false; }
                            else { sl->code_stage_buf = nb; sl->code_stage_cap = ncap; }
                        }
                        if (ok) {
                            memcpy(sl->code_stage_buf + sl->code_stage_len, tmp, clen);
                            sl->code_stage_len += clen;
                        }
                    }
                    if (!ok || flags == 1ULL) {
                        load_copy = sl->code_stage_buf;
                        load_len  = sl->code_stage_len;
                        sl->code_stage_buf = NULL;
                        sl->code_stage_len = 0;
                        sl->code_stage_cap = 0;
                    } else {
                        load_len = sl->code_stage_len;
                    }
                } else {
                    ok = false;
                }
                pthread_mutex_unlock(&G.sip_lock);
                if (!ok) {
                    if (load_copy) free(load_copy);
                    ev = actor_mk_u64_ev(region, 3, 1ULL);
                } else if (flags == 1ULL) {
                    int64_t cid = (load_copy && load_len > 0)
                        ? do_load(load_copy, (uint64_t)load_len) : -22;
                    if (load_copy) free(load_copy);
                    ev = (cid >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)cid)
                                    : actor_mk_u64_ev(region, 3, 1ULL);
                } else {
                    ev = actor_mk_u64_ev(region, 1, (uint64_t)load_len);
                }
            }
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 25ULL) { /* dropCaps(mask : UInt64, next) */
            uint64_t mask = f0 >> 1;
            state_word    = f1;
            int64_t rc = do_io(IXOS_IO_DROP_CAPS, mask, NULL, 0);
            uint64_t ev = (rc >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)rc)
                                    : actor_mk_u64_ev(region, 3, 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 26ULL) { /* queryMonitorStats(next) */
            state_word = f0;
            int64_t rc = do_io(IXOS_IO_MONITOR_STATS, 0, NULL, 0);
            uint64_t ev = (rc >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)rc)
                                    : actor_mk_u64_ev(region, 3, 1ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 28ULL) { /* recvAnyChan(cids : List UInt64, typeHash, evTag, next) */
            uint64_t cids_ptr = f0;
            uint64_t cta_ptr  = f1;
            uint64_t ev_tag   = f2 >> 1;
            state_word        = f3;
            uint64_t watch[32];
            size_t ncids = 0;
            uint64_t cta[4];
            bool ok = actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                         held_owned, ACTOR_MAX_OWNED, cta_ptr, cta);
            uint64_t cur = cids_ptr;
            while (ok && (cur & 1ULL) == 0ULL) {
                if (ncids >= 32) { ok = false; break; }
                uint64_t hi = actor_readable_hi(region, held_arenas, ACTOR_MAX_ARENAS,
                                                held_owned, ACTOR_MAX_OWNED, cur);
                if (hi == 0ULL || cur + 24ULL > hi) { ok = false; break; }
                uint64_t chdr = *(const uint64_t *)(uintptr_t)cur;
                if ((chdr & 0xFFULL) != 2ULL || ((chdr >> 16) & 0xFFFFULL) != 1ULL) {
                    ok = false; break;
                }
                uint64_t head = *(const uint64_t *)(uintptr_t)(cur + 8ULL);
                uint64_t tail = *(const uint64_t *)(uintptr_t)(cur + 16ULL);
                if ((head & 1ULL) == 0ULL) { ok = false; break; }
                watch[ncids++] = head >> 1;
                cur = tail;
            }
            if (ok && cur != 1ULL) ok = false;
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, cids_ptr);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, cta_ptr);

            uint64_t dummy_ev = 1ULL;
            actor_release_dead_arenas(region, held_arenas, ACTOR_MAX_ARENAS,
                                      held_owned, ACTOR_MAX_OWNED,
                                      state_word, dummy_ev, do_drop);
            actor_release_dead_owned(region, held_owned, ACTOR_MAX_OWNED,
                                     state_word, dummy_ev, do_free);
            actor_try_boundary_compact(region, stack_budget,
                                       held_arenas, ACTOR_MAX_ARENAS,
                                       held_owned, ACTOR_MAX_OWNED,
                                       &state_word, &dummy_ev, &last_failed_compact_extra,
                                       do_alloc, do_free);

            if (!ok || ncids == 0 || ev_tag > 0x7EFFULL) {
                uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            } else {
                uint64_t ready_cid = 0ULL;
                struct ixos_msg m = {0, 0, 0};
                int64_t rc = do_recv_any(watch, (uint64_t)ncids, 4, &ready_cid, &m);
                if (rc == -104LL) {
                    uint64_t code = (1ULL << 32) | (ready_cid & 0xFFFFFFFFULL);
                    uint64_t ev = actor_mk_u64_ev(region, 3, code);
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else if (rc != 0) {
                    uint64_t code = (rc < 0) ? (uint64_t)(-rc) : 1ULL;
                    uint64_t ev = actor_mk_u64_ev(region, 3, code);
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else if (m.kind == IXOS_MSG_INLINE_WORD) {
                    uint64_t ev = actor_mk_u64_ev(region, 1, m.value);
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else if (m.kind == IXOS_MSG_FROZEN) {
                    uint64_t sb = 0ULL;
                    if (!actor_validate_frozen_msg(&m, do_drop, &sb)) {
                        uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    } else if (!actor_add_arena(held_arenas, ACTOR_MAX_ARENAS, sb, m.handle, cta)) {
                        (void)do_drop(m.handle);
                        uint64_t ev = actor_mk_u64_ev(region, 3, 12ULL); /* ENOMEM */
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    } else {
                        uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, (uint16_t)ev_tag, 0);
                        if (!ev) { exit_code = 65ULL; break; }
                        *(uint64_t *)(uintptr_t)(ev + 8ULL)  = m.value;
                        *(uint64_t *)(uintptr_t)(ev + 16ULL) =
                            ((ready_cid & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                        event_word = ev;
                    }
                } else if (m.kind == IXOS_MSG_OWNED) {
                    uint64_t sb = 0ULL;
                    if (!actor_validate_owned_msg(&m, do_free, &sb)) {
                        uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    } else if (!actor_add_owned(held_owned, ACTOR_MAX_OWNED, sb, m.value, cta)) {
                        (void)do_free((void *)(uintptr_t)sb);
                        uint64_t ev = actor_mk_u64_ev(region, 3, 12ULL); /* ENOMEM */
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    } else {
                        uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, (uint16_t)ev_tag, 0);
                        if (!ev) { exit_code = 65ULL; break; }
                        *(uint64_t *)(uintptr_t)(ev + 8ULL)  = m.value;
                        *(uint64_t *)(uintptr_t)(ev + 16ULL) =
                            ((ready_cid & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                        event_word = ev;
                    }
                } else {
                    uint64_t ev = actor_mk_u64_ev(region, 3, 1ULL);
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                }
            }
        } else if (tag == 29ULL) { /* openChanPeer(viaCid, senderIsCaller, typeHash, cap, next) */
            uint64_t via_cid          = f0 >> 1;
            uint64_t sender_is_caller = f1 >> 1;
            uint64_t cta_ptr          = f2;
            uint64_t cap              = f3 >> 1;
            state_word                = f4;
            uint64_t cta[4];
            int64_t cid = -22;
            if (actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                   held_owned, ACTOR_MAX_OWNED, cta_ptr, cta)) {
                cid = do_open_peer(via_cid, sender_is_caller, cta, cap);
            }
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, cta_ptr);
            uint64_t ev = (cid >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)cid)
                                     : actor_mk_u64_ev(region, 3, (uint64_t)(-cid));
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 30ULL) { /* freezeVal(typeHash, val, next) */
            uint64_t cta_ptr = f0;
            uint64_t val     = f1;
            state_word       = f2;
            uint64_t cta[4];
            bool cta_ok = actor_read_hash256(region, held_arenas, ACTOR_MAX_ARENAS,
                                             held_owned, ACTOR_MAX_OWNED, cta_ptr, cta);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, cta_ptr);
            if (!cta_ok || (val & 1ULL) != 0ULL) {
                ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, val);
                uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            } else {
                int ai = actor_find_arena(held_arenas, ACTOR_MAX_ARENAS, val);
                if (ai >= 0 && memcmp(held_arenas[ai].type_addr, cta, 32) == 0) {
                    uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, 4, 0); /* okReply */
                    if (!ev) { exit_code = 65ULL; break; }
                    *(uint64_t *)(uintptr_t)(ev + 8ULL)  = val;
                    *(uint64_t *)(uintptr_t)(ev + 16ULL) =
                        ((val & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                    event_word = ev;
                } else {
                    bool has_slot = false;
                    for (size_t si = 0; si < ACTOR_MAX_ARENAS; si++) {
                        if (!held_arenas[si].used) { has_slot = true; break; }
                    }
                    if (!has_slot) {
                        actor_release_dead_arenas(region, held_arenas, ACTOR_MAX_ARENAS,
                                                  held_owned, ACTOR_MAX_OWNED,
                                                  state_word, val, do_drop);
                        for (size_t si = 0; si < ACTOR_MAX_ARENAS; si++) {
                            if (!held_arenas[si].used) { has_slot = true; break; }
                        }
                    }
                    uint8_t *dst = has_slot ? (uint8_t *)do_alloc(4) : NULL;
                    uint64_t out_root = 0ULL;
                    int64_t aid = -1;
                    if (dst) {
                        uint64_t srcs[356];
                        size_t nsrc = actor_collect_src_slabs(region,
                                                              held_arenas, ACTOR_MAX_ARENAS,
                                                              held_owned, ACTOR_MAX_OWNED,
                                                              srcs, 356);
                        if (ixos_evacuate_ixcc_graph(dst, val, srcs, nsrc, true, &out_root)) {
                            aid = do_freeze(dst, cta);
                        }
                        if (aid < 0) {
                            (void)do_free(dst);
                        }
                    }
                    ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, val);
                    if (aid >= 0 && actor_add_arena(held_arenas, ACTOR_MAX_ARENAS,
                                                    (uint64_t)(uintptr_t)dst,
                                                    (uint64_t)aid, cta)) {
                        uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, 4, 0); /* okReply */
                        if (!ev) { exit_code = 65ULL; break; }
                        *(uint64_t *)(uintptr_t)(ev + 8ULL)  = out_root;
                        *(uint64_t *)(uintptr_t)(ev + 16ULL) =
                            ((out_root & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                        event_word = ev;
                    } else {
                        if (aid >= 0) (void)do_drop((uint64_t)aid);
                        uint64_t ev = actor_mk_u64_ev(region, 3, 12ULL); /* ENOMEM */
                        if (!ev) { exit_code = 65ULL; break; }
                        event_word = ev;
                    }
                }
            }
        } else if (tag == 31ULL) { /* hostFsStat(path, next) */
            uint64_t path_ptr = f0;
            state_word        = f1;
            char hpath[512];
            bool path_ok = actor_read_cstr_strict(region, held_arenas, ACTOR_MAX_ARENAS,
                                                  held_owned, ACTOR_MAX_OWNED,
                                                  path_ptr, hpath, sizeof(hpath));
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, path_ptr);
            if (!path_ok) {
                uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            } else {
                struct ixos_fs_stat fst;
                memset(&fst, 0, sizeof(fst));
                int64_t rc = do_io(IXOS_IO_FS_STAT, (uint64_t)(uintptr_t)hpath, &fst, 0);
                if (rc == 0) {
                    /* FsResp.okStat (kind size mtime : UInt64): scan=3, cls=4, tag=0 */
                    uint64_t stat_cell = ixos_ixcc_alloc_cell(region, 3, 4, 0, 0);
                    if (!stat_cell) { exit_code = 65ULL; break; }
                    *(uint64_t *)(uintptr_t)(stat_cell + 8ULL) =
                        ((fst.kind & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                    *(uint64_t *)(uintptr_t)(stat_cell + 16ULL) =
                        ((fst.size & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                    *(uint64_t *)(uintptr_t)(stat_cell + 24ULL) =
                        ((fst.mtime_ns & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                    uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, 4, 0); /* okReply */
                    if (!ev) { exit_code = 65ULL; break; }
                    *(uint64_t *)(uintptr_t)(ev + 8ULL)  = stat_cell;
                    *(uint64_t *)(uintptr_t)(ev + 16ULL) = 1ULL;
                    event_word = ev;
                } else {
                    uint64_t code = (rc < 0) ? (uint64_t)(-rc) : 1ULL;
                    uint64_t ev = actor_mk_u64_ev(region, 3, code);
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                }
            }
        } else if (tag == 32ULL) { /* hostFsRead(path, offset, len, next) */
            uint64_t path_ptr = f0;
            uint64_t offset   = f1 >> 1;
            uint64_t want     = f2 >> 1;
            state_word        = f3;
            char hpath[512];
            bool path_ok = actor_read_cstr_strict(region, held_arenas, ACTOR_MAX_ARENAS,
                                                  held_owned, ACTOR_MAX_OWNED,
                                                  path_ptr, hpath, sizeof(hpath));
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, path_ptr);
            if (!path_ok) {
                uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            } else {
                int64_t n = -1;
                uint64_t ba = actor_step_host_fs_read(region, hpath, offset, want,
                                                      do_io, do_alloc, &n);
                if (n < 0) {
                    uint64_t ev = actor_mk_u64_ev(region, 3, (uint64_t)(-n));
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else {
                    if (!ba) { exit_code = 65ULL; break; }
                    uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, 6, 0); /* okBytes */
                    if (!ev) { exit_code = 65ULL; break; }
                    *(uint64_t *)(uintptr_t)(ev + 8ULL)  = ba;
                    *(uint64_t *)(uintptr_t)(ev + 16ULL) =
                        (((uint64_t)n & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                    event_word = ev;
                }
            }
        } else if (tag == 33ULL) { /* hostFsWrite(path, offset, flags, data, next) */
            uint64_t path_ptr = f0;
            uint64_t offset   = f1 >> 1;
            uint64_t flags    = f2 >> 1;
            uint64_t data_ptr = f3;
            state_word        = f4;
            char hpath[512];
            bool path_ok = actor_read_cstr_strict(region, held_arenas, ACTOR_MAX_ARENAS,
                                                  held_owned, ACTOR_MAX_OWNED,
                                                  path_ptr, hpath, sizeof(hpath));
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, path_ptr);
            if (!path_ok) {
                ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, data_ptr);
                uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            } else {
                int64_t n = actor_step_host_fs_write(region, held_arenas, ACTOR_MAX_ARENAS,
                                                     held_owned, ACTOR_MAX_OWNED,
                                                     hpath, offset, flags, data_ptr, do_io);
                uint64_t ev = (n >= 0) ? actor_mk_u64_ev(region, 1, (uint64_t)n)
                                       : actor_mk_u64_ev(region, 3, (uint64_t)(-n));
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            }
        } else if (tag == 34ULL) { /* hostFsReaddir(path, next) */
            uint64_t path_ptr = f0;
            state_word        = f1;
            char hpath[512];
            bool path_ok = actor_read_cstr_strict(region, held_arenas, ACTOR_MAX_ARENAS,
                                                  held_owned, ACTOR_MAX_OWNED,
                                                  path_ptr, hpath, sizeof(hpath));
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, path_ptr);
            if (!path_ok) {
                uint64_t ev = actor_mk_u64_ev(region, 3, 22ULL); /* EINVAL */
                if (!ev) { exit_code = 65ULL; break; }
                event_word = ev;
            } else {
                int64_t n = -1;
                uint64_t ba = actor_step_host_fs_readdir(region, hpath, do_io, do_alloc, &n);
                if (n < 0) {
                    uint64_t ev = actor_mk_u64_ev(region, 3, (uint64_t)(-n));
                    if (!ev) { exit_code = 65ULL; break; }
                    event_word = ev;
                } else {
                    if (!ba) { exit_code = 65ULL; break; }
                    uint64_t ev = ixos_ixcc_alloc_cell(region, 2, 3, 6, 0); /* okBytes */
                    if (!ev) { exit_code = 65ULL; break; }
                    *(uint64_t *)(uintptr_t)(ev + 8ULL)  = ba;
                    *(uint64_t *)(uintptr_t)(ev + 16ULL) =
                        (((uint64_t)n & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
                    event_word = ev;
                }
            }
        } else if (tag == 35ULL) { /* hostFsMkdir(path, next) */
            uint64_t path_ptr = f0;
            state_word        = f1;
            char hpath[512];
            bool path_ok = actor_read_cstr_strict(region, held_arenas, ACTOR_MAX_ARENAS,
                                                  held_owned, ACTOR_MAX_OWNED,
                                                  path_ptr, hpath, sizeof(hpath));
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, path_ptr);
            int64_t rc = path_ok ? do_io(IXOS_IO_FS_MKDIR, (uint64_t)(uintptr_t)hpath, NULL, 0)
                                 : -22LL;
            uint64_t ev = (rc >= 0) ? actor_mk_u64_ev(region, 1, 0ULL)
                                    : actor_mk_u64_ev(region, 3, (uint64_t)(-rc));
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 36ULL) { /* hostFsUnlink(path, isDir, next) */
            uint64_t path_ptr = f0;
            uint64_t is_dir   = f1 >> 1;
            state_word        = f2;
            char hpath[512];
            bool path_ok = actor_read_cstr_strict(region, held_arenas, ACTOR_MAX_ARENAS,
                                                  held_owned, ACTOR_MAX_OWNED,
                                                  path_ptr, hpath, sizeof(hpath));
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, path_ptr);
            int64_t rc = path_ok
                ? do_io(IXOS_IO_FS_UNLINK, (uint64_t)(uintptr_t)hpath,
                        (const void *)(uintptr_t)is_dir, 0)
                : -22LL;
            uint64_t ev = (rc >= 0) ? actor_mk_u64_ev(region, 1, 0ULL)
                                    : actor_mk_u64_ev(region, 3, (uint64_t)(-rc));
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 37ULL) { /* hostFsRename(oldPath, newPath, next) */
            uint64_t p1_ptr = f0;
            uint64_t p2_ptr = f1;
            state_word      = f2;
            char h1[512], h2[512];
            bool ok1 = actor_read_cstr_strict(region, held_arenas, ACTOR_MAX_ARENAS,
                                              held_owned, ACTOR_MAX_OWNED,
                                              p1_ptr, h1, sizeof(h1));
            bool ok2 = actor_read_cstr_strict(region, held_arenas, ACTOR_MAX_ARENAS,
                                              held_owned, ACTOR_MAX_OWNED,
                                              p2_ptr, h2, sizeof(h2));
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, p1_ptr);
            ixos_ixcc_dec_in_writable(region, held_owned, ACTOR_MAX_OWNED, p2_ptr);
            int64_t rc = (ok1 && ok2)
                ? do_io(IXOS_IO_FS_RENAME, (uint64_t)(uintptr_t)h1, h2, 0)
                : -22LL;
            uint64_t ev = (rc >= 0) ? actor_mk_u64_ev(region, 1, 0ULL)
                                    : actor_mk_u64_ev(region, 3, (uint64_t)(-rc));
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 38ULL) { /* getChanId(idx, next) */
            uint64_t idx = f0 >> 1;
            state_word   = f1;
            uint64_t ev = (idx < 4ULL) ? actor_mk_u64_ev(region, 1, chans[idx])
                                       : actor_mk_u64_ev(region, 3, 22ULL);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else if (tag == 39ULL) { /* getExtChans(next) */
            state_word = f0;
            uint64_t packed = ((chans[2] & 0xFFFFULL) << 32) |
                              ((chans[3] & 0xFFFFULL) << 16) |
                              (ch_set_mask & 0xFFFFULL);
            uint64_t ev = actor_mk_u64_ev(region, 1, packed);
            if (!ev) { exit_code = 65ULL; break; }
            event_word = ev;
        } else {
            exit_code = 78ULL;
            break;
        }

        /* Boundary reclamation & compaction between steps: O(1) slabs across unbounded streams! */
        actor_release_dead_arenas(region, held_arenas, ACTOR_MAX_ARENAS,
                                  held_owned, ACTOR_MAX_OWNED,
                                  state_word, event_word, do_drop);
        actor_release_dead_owned(region, held_owned, ACTOR_MAX_OWNED,
                                 state_word, event_word, do_free);
        actor_try_boundary_compact(region, stack_budget,
                                   held_arenas, ACTOR_MAX_ARENAS,
                                   held_owned, ACTOR_MAX_OWNED,
                                   &state_word, &event_word, &last_failed_compact_extra,
                                   do_alloc, do_free);
    }

    /* Cleanly drop all held FROZEN arenas and free all held OWNED slabs on actor exit! */
    pthread_mutex_lock(&G.sip_lock);
    if (sip_id < MAX_SIPS) {
        if (G.sips[sip_id].code_stage_buf) {
            free(G.sips[sip_id].code_stage_buf);
            G.sips[sip_id].code_stage_buf = NULL;
            G.sips[sip_id].code_stage_len = 0;
            G.sips[sip_id].code_stage_cap = 0;
        }
        G.sips[sip_id].pending_spawn_cap_mask = 0ULL;
    }
    pthread_mutex_unlock(&G.sip_lock);
    for (size_t i = 0; i < ACTOR_MAX_ARENAS; i++) {
        if (held_arenas[i].used) (void)do_drop(held_arenas[i].aid);
    }
    for (size_t i = 0; i < ACTOR_MAX_OWNED; i++) {
        if (held_owned[i].used) (void)do_free((void *)(uintptr_t)held_owned[i].base);
    }
    if (has_done) {
        (void)do_send(done_cid, IXOS_MSG_INLINE_WORD, exit_code, 0, done_type);
    }
    return exit_code;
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
        *((int64_t *)(uintptr_t)(region_base + 48)) = (int64_t)G.fuel_quantum;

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

uint64_t ixos_tender_prepare_sip_c(uint64_t sip_id, uint64_t entry_addr,
                                   uint64_t init_addr, uint64_t region_base,
                                   uint64_t stack_size,
                                   uint64_t a0, uint64_t a1, uint64_t a2,
                                   uint64_t a3, uint64_t a4,
                                   uint64_t entry_kind, const char *arg_blob) {
    if (sip_id >= MAX_SIPS) return 0;
    size_t ssz = align_up_sz((size_t)(stack_size < 16384 ? 16384 : stack_size), 4096);
    size_t total = ssz + 4096; /* bottom 4 KiB PROT_NONE guard page */
    uint8_t *mem = (uint8_t *)mmap(NULL, total, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) return 0;
    (void)mprotect(mem, 4096, PROT_NONE);

    /* Initialize IxCC.Rt.Layout ctx block at `region_base + 64`. */
    uint64_t stack_budget = (ssz > 16384) ? (uint64_t)(ssz - 16384) : 8192ULL;
    if (region_base != 0) {
        uint64_t *ctx = (uint64_t *)(uintptr_t)(region_base + 64);
        ctx[-6] = stack_budget;          /* ctx - 48: stackBudget */
        ctx[-5] = region_base + 640;     /* ctx - 40: bump */
        ctx[-4] = region_base + SLAB_BYTES; /* ctx - 32: limit */
        ctx[-3] = region_base;           /* ctx - 24: regionBase */
        ctx[-2] = G.fuel_quantum;        /* ctx - 16: fuelRemaining */
    }

    char *blob_dup = (arg_blob && arg_blob[0] != '\0') ? strdup(arg_blob) : NULL;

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
    } else if (entry_kind == 3ULL) {
        /* `.actor`: persistent-heap pure-Lean typed actor (`cx_init` once at startup)! */
        f->rdi = region_base;
        f->rsi = entry_addr;
        f->rdx = init_addr;
        f->rcx = sip_id;
        f->r8  = stack_budget;
        f->r9  = 0;
        f->r12 = (uint64_t)(uintptr_t)ixos_actor_entry;
        f->r13 = 0;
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

    slab_owner_set_base(region_base, sip_id);

    pthread_mutex_lock(&G.sip_lock);
    SipExecSlot *slot = &G.sips[sip_id];
    if (slot->arg_blob) free(slot->arg_blob);
    slot->active = true;
    slot->is_ixcc = (entry_kind != 0ULL);
    slot->entry_kind = entry_kind;
    slot->region_base = region_base;
    slot->pending_recv = false;
    slot->pending_recv_any = false;
    slot->fuel_debt_pending = false;
    slot->pending_spawn_cap_mask = 0ULL;
    slot->saved_rsp = (uint64_t)(uintptr_t)f;
    slot->stack_mmap = mem;
    slot->stack_mmap_len = total;
    slot->arg_blob = blob_dup;
    slot->step_a0 = a0;
    slot->step_a1 = a1;
    slot->step_a2 = a2;
    slot->step_a3 = a3;
    pthread_mutex_unlock(&G.sip_lock);

    return (uint64_t)(uintptr_t)(mem + 4096);
}

void ixos_tender_destroy_sip_c(uint64_t sip_id) {
    slab_owner_clear_all_for_sip(sip_id);
    if (sip_id < MAX_SIPS) {
        pthread_mutex_lock(&G.sip_lock);
        G.sips[sip_id].active = false;
        G.sips[sip_id].pending_recv = false;
        G.sips[sip_id].pending_recv_any = false;
        G.sips[sip_id].fuel_debt_pending = false;
        G.sips[sip_id].pending_spawn_cap_mask = 0ULL;
        pthread_mutex_unlock(&G.sip_lock);
    }
}

void ixos_tender_stop_c(void) {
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
        if (G.sips[i].code_stage_buf) {
            free(G.sips[i].code_stage_buf);
            G.sips[i].code_stage_buf = NULL;
            G.sips[i].code_stage_len = 0;
            G.sips[i].code_stage_cap = 0;
        }
        G.sips[i].pending_spawn_cap_mask = 0ULL;
    }
    if (G.mount_root_fd >= 0) {
        close(G.mount_root_fd);
        G.mount_root_fd = -1;
    }
    __atomic_store_n(&G.fs_holder_sip, UINT64_MAX, __ATOMIC_RELEASE);
    pthread_mutex_lock(&G.net_mu);
    __atomic_store_n(&G.net_enabled, false, __ATOMIC_RELEASE);
    __atomic_store_n(&G.net_holder_sip, UINT64_MAX, __ATOMIC_RELEASE);
    net_close_all_fds_locked();
    pthread_mutex_unlock(&G.net_mu);
    __atomic_store_n(&G.gpu_holder_sip, UINT64_MAX, __ATOMIC_RELEASE);
    gpu_unmap_all_bos();
    if (G.gpu_dev_fd >= 0) {
        close(G.gpu_dev_fd);
        G.gpu_dev_fd = -1;
    }
    free(G.slab_rw_owner);
    G.slab_rw_owner = NULL;
    if (G.socket_path[0] != '\0') unlink(G.socket_path);
}

#ifndef IXOS_TENDER_NO_LEAN
LEAN_EXPORT lean_obj_res ixos_tender_prepare_sip(uint64_t sip_id, uint64_t entry_addr,
                                                 uint64_t init_addr, uint64_t region_base,
                                                 uint64_t stack_size,
                                                 uint64_t a0, uint64_t a1, uint64_t a2,
                                                 uint64_t a3, uint64_t a4,
                                                 uint64_t entry_kind,
                                                 b_lean_obj_arg arg_blob_obj) {
    uint64_t stack_base = ixos_tender_prepare_sip_c(sip_id, entry_addr, init_addr,
                                                    region_base, stack_size,
                                                    a0, a1, a2, a3, a4, entry_kind,
                                                    lean_string_cstr(arg_blob_obj));
    return lean_io_result_mk_ok(lean_box_uint64(stack_base));
}

LEAN_EXPORT lean_obj_res ixos_tender_destroy_sip(uint64_t sip_id) {
    ixos_tender_destroy_sip_c(sip_id);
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
    ixos_tender_stop_c();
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
    if (write(fd, line, len) < 0 || write(fd, "\n", 1) < 0) {
        /* Proceed to shutdown/read so caller gets any error/EOF cleanly. */
    }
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
#endif /* IXOS_TENDER_NO_LEAN */

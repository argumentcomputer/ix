#ifndef IXOS_ABI_H
#define IXOS_ABI_H

#include <stdint.h>

/*
 * IxOS Living-Runtime SIP ABI (Stage 1)
 *
 * Every SIP executes with:
 *   - rdi = region_base (initial 64 KiB ctx slab)
 *   - r15 = ctx = region_base + 64 (exact IxCC.Rt.Layout compatibility)
 *   - rsi..r9 = up to 5 initial u64 spawn arguments
 *   - zero `syscall` instructions and zero indirect calls inside SIP `.text`;
 *     all runtime interactions go through direct `call rel32` to the 15 stubs below.
 */

#define IXOS_MSG_INLINE_WORD 0ULL
#define IXOS_MSG_FROZEN      1ULL
#define IXOS_MSG_OWNED       2ULL

#define IXOS_IO_READ          0ULL
#define IXOS_IO_WRITE         1ULL
#define IXOS_IO_CLOCK         2ULL
#define IXOS_IO_WRITE_RAW     3ULL
#define IXOS_IO_READ_STORE    4ULL
#define IXOS_IO_READ_STORE_AT 5ULL

struct ixos_store_read_req {
    const char *name;
    uint64_t    offset;
};

/* Scatter-gather descriptor for loading `.ixsip` binaries larger than a single 64 KiB slab. */
#define IXOS_CODE_MAX_CHUNKS 32ULL

struct ixos_code_chunk {
    const void *ptr;
    uint64_t    len;
};

struct ixos_code_iovec {
    uint64_t               count;
    uint64_t               total_len;
    struct ixos_code_chunk chunks[IXOS_CODE_MAX_CHUNKS];
};

/* Stage 1 Linux host-mount FS I/O ops (callable ONLY by the unique Monitor `fsMountHolder` SIP!). */
#define IXOS_IO_FS_STAT    10ULL
#define IXOS_IO_FS_READ    11ULL
#define IXOS_IO_FS_WRITE   12ULL
#define IXOS_IO_FS_READDIR 13ULL
#define IXOS_IO_FS_MKDIR   14ULL
#define IXOS_IO_FS_UNLINK  15ULL
#define IXOS_IO_FS_RENAME  16ULL

#define IXOS_FS_KIND_FILE  1ULL
#define IXOS_FS_KIND_DIR   2ULL

#define IXOS_FS_O_CREATE   1ULL
#define IXOS_FS_O_TRUNC    2ULL
#define IXOS_FS_O_ATOMIC   4ULL

struct ixos_fs_stat {
    uint64_t size;
    uint64_t kind;     /* IXOS_FS_KIND_FILE (1) / IXOS_FS_KIND_DIR (2) */
    uint64_t mtime_ns;
    uint64_t mode;
};

struct ixos_fs_io_req {
    const char *path;
    uint64_t    offset;
    uint64_t    len;
    uint64_t    flags;
};

/* Monitor-enforced capability & telemetry ops via `ixos_io`. */
#define IXOS_IO_DROP_CAPS     30ULL /* arg0 = dropMask -> returns remaining capMask (>=0) or <0 */
#define IXOS_IO_MONITOR_STATS 31ULL /* returns packed (free<<32)|(live<<16)|mods (>=0) or -EPERM */

/* Stage 1 GPU device I/O ops (callable ONLY by the unique Monitor `gpuHolder` SIP!). */
#define IXOS_IO_GPU_INFO        40ULL /* buf = struct ixos_gpu_dev_info *, len = sizeof(...) */
#define IXOS_IO_GPU_DRM_GET_CAP 41ULL /* fd = cap_id, buf = uint64_t *out_val, len = 8 */
#define IXOS_IO_GPU_DRM_IOCTL   42ULL /* fd = ioctl_cmd, buf = void *arg, len = arg_len (allowlisted) */
#define IXOS_IO_GPU_PIN_SLAB    43ULL /* Monitor-routed: fd = job_id, buf = slab_base -> 0 or <0 */
#define IXOS_IO_GPU_UNPIN_SLAB  44ULL /* Monitor-routed: fd = job_id, buf = slab_base -> 0 or <0 */
#define IXOS_IO_GPU_MMAP_BO     45ULL /* buf = struct ixos_gpu_mmap_req *, len = sizeof(...) */
#define IXOS_IO_GPU_MUNMAP_BO   46ULL /* fd = mapped_addr, len = 0 */

/* Stage 1 Linux host-network I/O ops (callable ONLY by the unique Monitor `netHolder` SIP!). */
#define IXOS_IO_NET_INFO         50ULL /* buf = struct ixos_net_host_info *, len = sizeof(...) */
#define IXOS_IO_NET_TCP_LISTEN   51ULL /* fd = (uintptr_t)const struct ixos_net_addr_req *, buf = struct ixos_net_bind_out *, len = sizeof(...) */
#define IXOS_IO_NET_TCP_ACCEPT   52ULL /* fd = sock_handle, buf = struct ixos_net_accept_out *, len = sizeof(...) */
#define IXOS_IO_NET_TCP_CONNECT  53ULL /* fd = (uintptr_t)const struct ixos_net_addr_req *, buf = struct ixos_net_bind_out *, len = sizeof(...) */
#define IXOS_IO_NET_SEND         54ULL /* fd = sock_handle, buf = const void *data, len = len */
#define IXOS_IO_NET_RECV         55ULL /* fd = sock_handle, buf = void *dst, len = max_len */
#define IXOS_IO_NET_UDP_BIND     56ULL /* fd = (uintptr_t)const struct ixos_net_addr_req *, buf = struct ixos_net_bind_out *, len = sizeof(...) */
#define IXOS_IO_NET_UDP_SENDTO   57ULL /* fd = (uintptr_t)const struct ixos_net_dgram_req *, buf = const void *data, len = len */
#define IXOS_IO_NET_UDP_RECVFROM 58ULL /* fd = (uintptr_t)struct ixos_net_dgram_req * (in: sock_handle; out: ip4, port), buf = void *dst, len = max_len */
#define IXOS_IO_NET_POLL         59ULL /* fd = timeout_ms (clamped <= 25), buf = struct ixos_net_poll_entry *, len = count */
#define IXOS_IO_NET_CLOSE        60ULL /* fd = sock_handle */
#define IXOS_IO_NET_PIN_SLAB     61ULL /* Monitor-routed: fd = ring_id, buf = slab_base -> 0 or <0 */
#define IXOS_IO_NET_UNPIN_SLAB   62ULL /* Monitor-routed: fd = ring_id, buf = slab_base -> 0 or <0 */

/* Stage 2A Linux host-network I/O ops (callable ONLY by the unique Monitor `netHolder` SIP!). */
#define IXOS_IO_NET_EPOLL_WAIT    63ULL /* fd = timeout_ms (clamped <= 20), buf = struct ixos_net_poll_entry *, len = max_entries -> ready count or <0 */
#define IXOS_IO_NET_TCP6_LISTEN   64ULL /* fd = (uintptr_t)const struct ixos_net6_addr_req *, buf = struct ixos_net6_bind_out *, len = sizeof(...) */
#define IXOS_IO_NET_TCP6_CONNECT  65ULL /* fd = (uintptr_t)const struct ixos_net6_addr_req *, buf = struct ixos_net6_bind_out *, len = sizeof(...) */
#define IXOS_IO_NET_UDP6_BIND     66ULL /* fd = (uintptr_t)const struct ixos_net6_addr_req *, buf = struct ixos_net6_bind_out *, len = sizeof(...) */
#define IXOS_IO_NET_UDP6_SENDTO   67ULL /* fd = (uintptr_t)const struct ixos_net6_dgram_req *, buf = const void *data, len = len */
#define IXOS_IO_NET_UDP6_RECVFROM 68ULL /* fd = (uintptr_t)struct ixos_net6_dgram_req *, buf = void *dst, len = max_len */
#define IXOS_IO_NET_RX_DMA_RECV   69ULL /* fd = sock_handle, buf = void *slab_dst (inside slab pool!), len = max_len -> bytes read or <0 */

#define IXOS_SPAWN_ARG_WORD      0ULL
#define IXOS_SPAWN_ARG_FROZEN    1ULL
#define IXOS_SPAWN_ARG_OWNED     2ULL
#define IXOS_SPAWN_ARG_CHAN_SEND 3ULL
#define IXOS_SPAWN_ARG_CHAN_RECV 4ULL

/* Sentinel passed as `receiver_sip` to `ixos_open_chan` to open a self-channel to caller. */
#define IXOS_SELF_SIP (~0ULL)

struct ixos_msg {
    uint64_t kind;   /* IXOS_MSG_INLINE_WORD / FROZEN / OWNED */
    uint64_t value;  /* inline word OR zero-copy pointer (base + offset) */
    uint64_t handle; /* 0 for inline, arena_id for frozen, slab_id for owned */
};

/* Flat 64-byte typed spawn argument matching IxOS.SpawnArg (MonitorState.step .spawnEntry). */
struct ixos_spawn_arg {
    uint64_t kind;         /* IXOS_SPAWN_ARG_* (0..4) */
    uint64_t arg0;         /* value / arena_id / slab_base / chan_id */
    uint64_t offset;       /* byte offset (frozen / owned) */
    uint64_t cls;          /* receiver size class (owned) */
    uint64_t type_addr[4]; /* 256-bit Ixon typeAddr */
};

/* The 17 fixed runtime service stubs (StubId 0..16 in IxOS.Format). */
extern void    ixos_yield(void);
extern void   *ixos_slab_alloc(uint64_t size_class);
extern int64_t ixos_slab_free(void *slab_base);
extern int64_t ixos_ipc_send(uint64_t chan_id, uint64_t kind, uint64_t arg0,
                             uint64_t offset, const uint64_t type_addr[4]);
extern int64_t ixos_ipc_recv(uint64_t chan_id, uint64_t recv_cls,
                             struct ixos_msg *out_msg);
extern int64_t ixos_freeze_arena(void *slab_base, const uint64_t type_addr[4]);
extern int64_t ixos_drop_arena(uint64_t arena_id);
extern int64_t ixos_io(uint64_t op, uint64_t fd, const void *buf, uint64_t len);
extern void    ixos_exit(uint64_t code) __attribute__((noreturn));
extern int64_t ixos_lookup_entry(const uint64_t target_addr[4]);
extern int64_t ixos_spawn(uint64_t account, const uint64_t target_addr[4],
                          uint64_t a0, uint64_t a1, uint64_t a2);
extern int64_t ixos_kill(uint64_t target_sip_id);
extern int64_t ixos_load_code(const void *ixsip_bytes, uint64_t len);

/* Cooperative backpressure send for bounded channels: yields on -EAGAIN (-11), fails on -EPIPE. */
static inline int64_t ixos_ipc_send_blocking(uint64_t chan_id, uint64_t kind, uint64_t arg0,
                                             uint64_t offset, const uint64_t type_addr[4]) {
    for (;;) {
        int64_t rc = ixos_ipc_send(chan_id, kind, arg0, offset, type_addr);
        if (rc == -11LL) {
            ixos_yield();
            continue;
        }
        return rc;
    }
}

/* Load a multi-chunk `.ixsip` image (> 64 KiB, up to 2 MiB across 32 slabs) via scatter-gather. */
static inline int64_t ixos_load_code_chunks(const struct ixos_code_iovec *iov) {
    return ixos_load_code((const void *)iov, 0ULL);
}
extern int64_t ixos_open_chan(uint64_t receiver_sip, const uint64_t type_addr[4], uint64_t cap);
extern int64_t ixos_spawn_typed(uint64_t account, const uint64_t target_addr[4],
                                const struct ixos_spawn_arg *args, uint64_t nargs);
extern int64_t ixos_ipc_recv_any(const uint64_t *cids, uint64_t ncids, uint64_t recv_cls,
                                 uint64_t *out_cid, struct ixos_msg *out_msg);
extern int64_t ixos_open_chan_peer(uint64_t via_chan, uint64_t sender_is_caller,
                                   const uint64_t type_addr[4], uint64_t cap);

/*
 * Direct isolated typed call helper: opens a self-typed reply channel (`IXOS_SELF_SIP`),
 * atomically delegates its send endpoint to the spawned `.pure` SIP via verified
 * `MonitorState.step (.spawnEntry ...)`, and blocks until the typed `WORD`/`FROZEN`/`OWNED`
 * result arrives. Fails closed (< 0) without blocking if admission/typecheck rejects.
 */
static inline int64_t ixos_call_typed(uint64_t account, const uint64_t target_addr[4],
                                      const struct ixos_spawn_arg *in_args, uint64_t n_in,
                                      const uint64_t ret_type[4], uint64_t ret_owned,
                                      struct ixos_msg *out_msg) {
    if (n_in > 4) return -22;
    int64_t reply_cid = ixos_open_chan(IXOS_SELF_SIP, ret_type, 1);
    if (reply_cid < 0) return reply_cid;

    struct ixos_spawn_arg full[5];
    for (uint64_t i = 0; i < n_in; i++) full[i] = in_args[i];
    full[n_in].kind   = IXOS_SPAWN_ARG_CHAN_SEND;
    full[n_in].arg0   = (uint64_t)reply_cid;
    full[n_in].offset = ret_owned; /* 0 = seal & freeze PF_R, 1 = transfer OWNED (!) */
    full[n_in].cls    = 0;
    for (int w = 0; w < 4; w++) full[n_in].type_addr[w] = ret_type[w];

    int64_t child = ixos_spawn_typed(account, target_addr, full, n_in + 1);
    if (child < 0) return child;

    return ixos_ipc_recv((uint64_t)reply_cid, 4, out_msg);
}

#endif /* IXOS_ABI_H */

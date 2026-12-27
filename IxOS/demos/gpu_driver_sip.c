/*
 * Stage 3 Isolated GPU Driver & Multi-Core SIMT Worker SIP (`gpu_driver_sip.c`)
 *
 * A zero-libc, zero-syscall, zero-global-mutable-state x86-64 `.ixsip` module exporting
 * TWO entrypoints:
 *
 *   1. `gpu_driver_main(void *region_base, uint64_t root_req_cid,
 *                       uint64_t root_resp_cid, uint64_t account)`:
 *      Holds the Monitor's unique `gpuHolder` `IoCap`. Speaks the canonical native `IxCC`
 *      heap ABI (`GpuReq` tags `0..16` / `GpuResp` tags `0..5` pinned in `ixos_gpu_abi.h`),
 *      serving both pure Ix SIPs (`ix` -> `ixcc --ixos`) and freestanding C SIPs:
 *        - Hardware probing on startup via `IXOS_IO_GPU_INFO` + `IXOS_IO_GPU_DRM_GET_CAP`
 *          (fails closed with exit code 1 without `gpuHolder`; advertises
 *          `IXOS_GPU_CAP_MULTI_CORE | IXOS_GPU_CAP_BULK_DMA`);
 *        - Multi-client multiplexing via `ixos_ipc_recv_any` across up to 16 isolated GPU
 *          contexts, monotonic attenuated sub-context minting (`mintSubCtx`), and automatic
 *          resource scrubbing + reclamation on peer EOF (`-104`);
 *        - Per-buffer 64 KiB private slabs with ownership, quota accounting, RO enforcement,
 *          `copyBuf` / `fillBuf`, and **zero-copy 64 KiB bulk DMA** (`dmaOpen=13`,
 *          `dmaUpload=14`, `dmaDownload=15`) using `IXOS_GPU_DMA_SLAB_TYPE` `OWNED` slab
 *          swaps + hardware Monitor `IXOS_IO_GPU_PIN_SLAB`/`UNPIN_SLAB` protection;
 *        - Full `"IXGP"` v1 (16B header, 22 ops) + v2 (20B header, LDS, `barrier`,
 *          bounded structured `forBegin`/`forEnd` loops) validator and lockstep workgroup
 *          executor;
 *        - True multi-core parallel SIMT worker pool (`setWorkers=16`, 1..4 workers):
 *          shares `PF_R` frozen input arenas zero-copy across `K` zero-cap
 *          `gpu_simt_worker_main` SIPs spawned via verified `ixos_spawn_typed`, collects
 *          dirty-bitmap `OWNED` output shards via `ixos_ipc_recv_any`, and merges with
 *          zero leaks.
 *
 *   2. `gpu_simt_worker_main(void *region_base, uint64_t job_cid, uint64_t done_cid)`:
 *      Zero-capability leaf SIMT worker SIP packed at `IXOS_GPU_SIMT_WORKER_ENTRY` with
 *      typed params `[chan-recv:IXOS_GPU_WORKER_JOB_TYPE, chan-send:IXOS_GPU_WORKER_DONE_TYPE]`.
 *      Executes its assigned `[wg_start, wg_end)` workgroup slice across CPU cores using
 *      zero-copy `PF_R` frozen input buffers, tracks modified output `u32` words in a
 *      256×64-bit dirty bitmap, returns `(shard_slab, done_slab)` via `IXOS_MSG_OWNED`,
 *      drops all frozen arenas, and exits cleanly.
 */

#include "ixos_gpu_abi.h"

#define MAX_GPU_CTXS         16U
#define MAX_GPU_BUFS         32U
#define MAX_GPU_PROGS        16U
#define MAX_GPU_FENCES       128U
#define MAX_DISPATCH_GRID_X  65536ULL
#define MAX_DISPATCH_BINDS   4U
#define MAX_SIMT_WORKERS     4U
#define GPU_V2_MAX_WG_SIZE_X 256U
#define GPU_DEFAULT_MAX_VRAM 1048576ULL /* 1 MiB default VRAM quota */
#define GPU_MAX_TAGGED_U64   0x7FFFFFFFFFFFFFFFULL
#define GPU_IPC_MAX_RETRIES  100000ULL  /* Bounded client IPC retry budget (fail-closed DoS guard) */

/* Layout of the 64 KiB `job_slab` inside `gpu_simt_worker_main` (zero extra scratch slabs). */
#define WORKER_OFF_JOB     0U
#define WORKER_OFF_PROG    8192U
#define WORKER_OFF_SCRATCH 16384U
#define WORKER_OFF_DIRTY   57344U

struct gpu_ctx {
    uint64_t req_cid;
    uint64_t resp_cid;
    uint64_t quota_bytes;
    uint64_t used_bytes;
    uint64_t flags;
    uint64_t dma_in_cid;
    uint64_t dma_out_cid;
    uint32_t has_dma_chans;
    uint32_t active;
    uint32_t is_root;
    int32_t  parent_ctx; /* -1 for root, else 0..MAX_GPU_CTXS-1 */
};

struct gpu_buf {
    uint64_t id;
    uint64_t size_bytes;
    uint64_t flags; /* IXOS_GPU_BUF_RW (0) or IXOS_GPU_BUF_RO (1) */
    void    *slab_ptr;
    uint32_t in_use;
    uint32_t owner_ctx;
};

struct gpu_prog_instr {
    uint8_t  op;
    uint8_t  dst;
    uint8_t  a;
    uint8_t  b;
    uint32_t imm;
};

struct gpu_prog_decoded {
    uint32_t              binding_rw_mask;
    uint32_t              reads_rw_mask; /* bit bi set iff any LOAD_U32 reads RW binding bi */
    uint16_t              wg_size_x;
    uint16_t              num_instrs;
    uint16_t              lds_words;
    uint8_t               version;
    uint8_t               num_regs;
    uint8_t               num_bindings;
    uint8_t               num_push_consts;
    uint8_t               uses_lockstep; /* 1 if any ldsLoad/ldsStore/barrier */
    uint8_t               uses_loops;    /* 1 if any forBegin/forEnd */
    struct gpu_prog_instr instrs[IXGP_MAX_INSTRS];
    uint16_t              match_end[IXGP_MAX_INSTRS];
    uint16_t              match_begin[IXGP_MAX_INSTRS];
};

_Static_assert(sizeof(struct gpu_prog_decoded) <= 8192U,
               "gpu_prog_decoded must fit inside 8 KiB");

struct gpu_prog_slab {
    struct gpu_prog_decoded dec;
    uint32_t                raw_len;
    uint8_t                 raw_bytes[IXOS_GPU_WORKER_MAX_PROG_BYTES];
};

_Static_assert(sizeof(struct gpu_prog_slab) <= IXOS_IXCC_SLAB_BYTES,
               "gpu_prog_slab must fit inside one 64 KiB slab");

/* Lockstep workgroup scratch state for `"IXGP"` v2 LDS/barrier/loop execution (37,120 bytes). */
struct gpu_wg_scratch {
    uint32_t regs[GPU_V2_MAX_WG_SIZE_X][IXGP_MAX_REGS];
    uint32_t lds[IXGP_MAX_LDS_WORDS];
    uint8_t  active[GPU_V2_MAX_WG_SIZE_X];
};

_Static_assert(sizeof(struct gpu_wg_scratch) <= (WORKER_OFF_DIRTY - WORKER_OFF_SCRATCH),
               "gpu_wg_scratch must fit inside worker job_slab scratch window");
_Static_assert(WORKER_OFF_DIRTY + (IXOS_GPU_WORKER_DIRTY_WORDS * 8U) <= IXOS_IXCC_SLAB_BYTES,
               "worker dirty bitmap must fit inside 64 KiB job_slab");
_Static_assert(sizeof(struct ixos_gpu_worker_done) <= WORKER_OFF_DIRTY,
               "ixos_gpu_worker_done must not overlap dirty scratch window during in-place reuse");

struct gpu_prog {
    uint64_t              id;
    struct gpu_prog_slab *slab_ptr;
    uint32_t              in_use;
    uint32_t              owner_ctx;
};

struct gpu_fence {
    uint64_t id;
    uint32_t in_use;
    uint32_t owner_ctx;
};

struct gpu_driver_state {
    struct ixos_gpu_dev_info dev_info;
    uint64_t                 account;
    uint64_t                 total_used_bytes;
    uint64_t                 next_buf_id;
    uint64_t                 next_prog_id;
    uint64_t                 next_fence_id;
    uint64_t                 fence_cursor;
    uint64_t                 next_dma_job_id;
    uint32_t                 simt_workers;
    uint32_t                 _pad;
    struct gpu_ctx           ctxs[MAX_GPU_CTXS];
    struct gpu_buf           bufs[MAX_GPU_BUFS];
    struct gpu_prog          progs[MAX_GPU_PROGS];
    struct gpu_fence         fences[MAX_GPU_FENCES];
};

_Static_assert(sizeof(struct gpu_driver_state) <= IXOS_IXCC_SLAB_BYTES,
               "gpu_driver_state must fit inside one 64 KiB slab");

/* ===================== Memory Hygiene & Scrubbing Helpers ===================== */

/*
 * Volatile byte/word zero-scrub: guarantees the compiler neither eliminates
 * security scrubs before `ixos_slab_free` nor synthesizes external `memset` calls.
 */
static void gpu_scrub_bytes(void *ptr, uint64_t len) {
    if (!ptr || len == 0ULL) return;
    uint64_t offset = 0ULL;
    if ((((uintptr_t)ptr) & 7ULL) == 0ULL) {
        uint64_t n64 = len / 8ULL;
        volatile uint64_t *p64 = (volatile uint64_t *)ptr;
        for (uint64_t i = 0ULL; i < n64; i++) {
            p64[i] = 0ULL;
        }
        offset = n64 * 8ULL;
    }
    volatile uint8_t *p8 = (volatile uint8_t *)ptr;
    for (uint64_t i = offset; i < len; i++) {
        p8[i] = 0U;
    }
}

/*
 * Volatile byte/word non-overlapping copy: prevents compiler synthesis of external `memcpy`.
 */
static void gpu_copy_bytes(void *dst, const void *src, uint64_t len) {
    if (!dst || !src || len == 0ULL) return;
    uint64_t offset = 0ULL;
    if (((((uintptr_t)dst) | ((uintptr_t)src)) & 7ULL) == 0ULL) {
        uint64_t n64 = len / 8ULL;
        volatile uint64_t *d64 = (volatile uint64_t *)dst;
        const volatile uint64_t *s64 = (const volatile uint64_t *)src;
        for (uint64_t i = 0ULL; i < n64; i++) {
            d64[i] = s64[i];
        }
        offset = n64 * 8ULL;
    }
    volatile uint8_t *d8 = (volatile uint8_t *)dst;
    const volatile uint8_t *s8 = (const volatile uint8_t *)src;
    for (uint64_t i = offset; i < len; i++) {
        d8[i] = s8[i];
    }
}

static void gpu_release_msg(struct ixos_msg *m) {
    if (m->kind == IXOS_MSG_OWNED && m->value != 0ULL) {
        (void)ixos_slab_free((void *)(uintptr_t)(m->value & ~(IXOS_IXCC_SLAB_BYTES - 1ULL)));
    } else if (m->kind == IXOS_MSG_FROZEN) {
        (void)ixos_drop_arena(m->handle);
    }
    m->kind   = IXOS_MSG_INLINE_WORD;
    m->value  = 0ULL;
    m->handle = 0ULL;
}

/* ===================== Bounded Cooperative IPC Helpers ===================== */

/*
 * Bounded IPC send/recv on untrusted client/sub-context and worker channels:
 * yields cooperatively on `-EAGAIN` (`-11`) up to `GPU_IPC_MAX_RETRIES`, then fails
 * closed with `-11` so a stalled or malicious tenant cannot hang the GPU driver SIP
 * for other contexts.
 */
static int64_t gpu_ipc_send_bounded(uint64_t chan_id, uint64_t kind, uint64_t arg0,
                                    uint64_t offset, const uint64_t type_addr[4]) {
    for (uint64_t attempt = 0ULL; attempt < GPU_IPC_MAX_RETRIES; attempt++) {
        int64_t rc = ixos_ipc_send(chan_id, kind, arg0, offset, type_addr);
        if (rc == -11LL) {
            ixos_yield();
            continue;
        }
        return rc;
    }
    return -11LL;
}

static int64_t gpu_ipc_recv_bounded(uint64_t chan_id, uint64_t recv_cls,
                                    struct ixos_msg *out_msg) {
    for (uint64_t attempt = 0ULL; attempt < GPU_IPC_MAX_RETRIES; attempt++) {
        int64_t rc = ixos_ipc_recv(chan_id, recv_cls, out_msg);
        if (rc == -11LL) {
            ixos_yield();
            continue;
        }
        return rc;
    }
    return -11LL;
}

/* ===================== Native `IxCC` `GpuResp` Senders ===================== */

static int64_t gpu_send_frozen_slab(uint64_t resp_cid, void *slab) {
    int64_t aid = ixos_freeze_arena(slab, IXOS_GPU_RESP_TYPE);
    if (aid < 0) {
        (void)ixos_slab_free(slab);
        return aid;
    }
    int64_t rc = gpu_ipc_send_bounded(resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
                                      IXOS_IXCC_ROOT_OFFSET, IXOS_GPU_RESP_TYPE);
    (void)ixos_drop_arena((uint64_t)aid);
    return rc;
}

static void gpu_send_err(uint64_t resp_cid, uint64_t code) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    if (code == 0ULL) code = IXOS_GPU_EPERM;
    if (ixos_gpu_build_resp_err(slab, 1, code) == 0ULL) {
        (void)ixos_slab_free(slab);
        return;
    }
    (void)gpu_send_frozen_slab(resp_cid, slab);
}

static void gpu_send_info(uint64_t resp_cid, uint64_t backend_kind,
                          uint64_t max_mem, uint64_t used_mem,
                          uint64_t caps, const char *driver_name) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    if (ixos_gpu_build_resp_info(slab, 1, backend_kind, max_mem, used_mem,
                                 caps, driver_name) == 0ULL) {
        (void)ixos_slab_free(slab);
        return;
    }
    (void)gpu_send_frozen_slab(resp_cid, slab);
}

static void gpu_send_handle(uint64_t resp_cid, uint64_t id) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    if (ixos_gpu_build_resp_handle(slab, 1, id) == 0ULL) {
        (void)ixos_slab_free(slab);
        return;
    }
    (void)gpu_send_frozen_slab(resp_cid, slab);
}

static void gpu_send_bytes(uint64_t resp_cid, const void *data, uint64_t len) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    if (ixos_gpu_build_resp_bytes(slab, 1, data, len) == 0ULL) {
        (void)ixos_slab_free(slab);
        gpu_send_err(resp_cid, IXOS_GPU_ENOMEM);
        return;
    }
    (void)gpu_send_frozen_slab(resp_cid, slab);
}

static void gpu_send_subctx(uint64_t resp_cid, uint64_t sub_req, uint64_t sub_resp) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    if (ixos_gpu_build_resp_subctx(slab, 1, sub_req, sub_resp) == 0ULL) {
        (void)ixos_slab_free(slab);
        return;
    }
    (void)gpu_send_frozen_slab(resp_cid, slab);
}

static void gpu_send_unit(uint64_t resp_cid, uint64_t val) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    if (ixos_gpu_build_resp_unit(slab, 1, val) == 0ULL) {
        (void)ixos_slab_free(slab);
        return;
    }
    (void)gpu_send_frozen_slab(resp_cid, slab);
}

/* ===================== Table Lookup & Reclamation Helpers ===================== */

static int gpu_find_ctx_by_req(const struct gpu_driver_state *st, uint64_t req_cid) {
    for (uint32_t i = 0; i < MAX_GPU_CTXS; i++) {
        if (st->ctxs[i].active && st->ctxs[i].req_cid == req_cid) return (int)i;
    }
    return -1;
}

static int gpu_alloc_ctx_slot(const struct gpu_driver_state *st) {
    for (uint32_t i = 0; i < MAX_GPU_CTXS; i++) {
        if (!st->ctxs[i].active) return (int)i;
    }
    return -1;
}

static int gpu_find_buf_by_id(const struct gpu_driver_state *st, uint64_t buf_id) {
    if (buf_id == 0ULL) return -1;
    for (uint32_t i = 0; i < MAX_GPU_BUFS; i++) {
        if (st->bufs[i].in_use && st->bufs[i].id == buf_id) return (int)i;
    }
    return -1;
}

static int gpu_alloc_buf_slot(const struct gpu_driver_state *st) {
    for (uint32_t i = 0; i < MAX_GPU_BUFS; i++) {
        if (!st->bufs[i].in_use) return (int)i;
    }
    return -1;
}

static int gpu_find_prog_by_id(const struct gpu_driver_state *st, uint64_t prog_id) {
    if (prog_id == 0ULL) return -1;
    for (uint32_t i = 0; i < MAX_GPU_PROGS; i++) {
        if (st->progs[i].in_use && st->progs[i].id == prog_id) return (int)i;
    }
    return -1;
}

static int gpu_alloc_prog_slot(const struct gpu_driver_state *st) {
    for (uint32_t i = 0; i < MAX_GPU_PROGS; i++) {
        if (!st->progs[i].in_use) return (int)i;
    }
    return -1;
}

static void gpu_record_fence(struct gpu_driver_state *st, uint32_t owner_ctx, uint64_t fence_id) {
    uint32_t slot = MAX_GPU_FENCES;
    for (uint32_t i = 0; i < MAX_GPU_FENCES; i++) {
        if (!st->fences[i].in_use) {
            slot = i;
            break;
        }
    }
    if (slot == MAX_GPU_FENCES) {
        slot = (uint32_t)(st->fence_cursor % MAX_GPU_FENCES);
        st->fence_cursor++;
    }
    st->fences[slot].in_use    = 1U;
    st->fences[slot].owner_ctx = owner_ctx;
    st->fences[slot].id        = fence_id;
}

static int gpu_has_signaled_fence(const struct gpu_driver_state *st,
                                  uint32_t owner_ctx, uint64_t fence_id) {
    if (fence_id == 0ULL || fence_id >= st->next_fence_id) return 0;
    for (uint32_t i = 0; i < MAX_GPU_FENCES; i++) {
        if (st->fences[i].in_use &&
            st->fences[i].id == fence_id &&
            st->fences[i].owner_ctx == owner_ctx) {
            return 1;
        }
    }
    return 0;
}

static void gpu_free_buf_slot(struct gpu_driver_state *st, uint32_t bi) {
    struct gpu_buf *buf = &st->bufs[bi];
    if (!buf->in_use) return;
    if (buf->slab_ptr) {
        gpu_scrub_bytes(buf->slab_ptr, buf->size_bytes);
        (void)ixos_slab_free(buf->slab_ptr);
    }
    uint32_t owner = buf->owner_ctx;
    if (owner < MAX_GPU_CTXS) {
        if (st->ctxs[owner].used_bytes >= buf->size_bytes) {
            st->ctxs[owner].used_bytes -= buf->size_bytes;
        } else {
            st->ctxs[owner].used_bytes = 0ULL;
        }
    }
    if (st->total_used_bytes >= buf->size_bytes) {
        st->total_used_bytes -= buf->size_bytes;
    } else {
        st->total_used_bytes = 0ULL;
    }
    buf->in_use     = 0U;
    buf->owner_ctx  = 0U;
    buf->id         = 0ULL;
    buf->size_bytes = 0ULL;
    buf->flags      = 0ULL;
    buf->slab_ptr   = 0;
}

static void gpu_free_prog_slot(struct gpu_driver_state *st, uint32_t pi) {
    struct gpu_prog *prog = &st->progs[pi];
    if (!prog->in_use) return;
    if (prog->slab_ptr) {
        gpu_scrub_bytes(prog->slab_ptr, sizeof(struct gpu_prog_slab));
        (void)ixos_slab_free(prog->slab_ptr);
    }
    prog->in_use    = 0U;
    prog->owner_ctx = 0U;
    prog->id        = 0ULL;
    prog->slab_ptr  = 0;
}

static void gpu_cleanup_ctx(struct gpu_driver_state *st, uint32_t ctx_idx) {
    if (ctx_idx >= MAX_GPU_CTXS) return;
    for (uint32_t i = 0; i < MAX_GPU_BUFS; i++) {
        if (st->bufs[i].in_use && st->bufs[i].owner_ctx == ctx_idx) {
            gpu_free_buf_slot(st, i);
        }
    }
    for (uint32_t i = 0; i < MAX_GPU_PROGS; i++) {
        if (st->progs[i].in_use && st->progs[i].owner_ctx == ctx_idx) {
            gpu_free_prog_slot(st, i);
        }
    }
    for (uint32_t i = 0; i < MAX_GPU_FENCES; i++) {
        if (st->fences[i].in_use && st->fences[i].owner_ctx == ctx_idx) {
            st->fences[i].in_use    = 0U;
            st->fences[i].owner_ctx = 0U;
            st->fences[i].id        = 0ULL;
        }
    }
    int32_t  parent_idx   = st->ctxs[ctx_idx].parent_ctx;
    uint64_t return_quota = st->ctxs[ctx_idx].quota_bytes;
    int32_t  new_parent   =
        (parent_idx >= 0 && (uint32_t)parent_idx < MAX_GPU_CTXS &&
         (uint32_t)parent_idx != ctx_idx && st->ctxs[parent_idx].active)
        ? parent_idx
        : ((ctx_idx != 0U && st->ctxs[0].active) ? 0 : -1);
    for (uint32_t i = 0; i < MAX_GPU_CTXS; i++) {
        if (i != ctx_idx && st->ctxs[i].active &&
            st->ctxs[i].parent_ctx == (int32_t)ctx_idx) {
            st->ctxs[i].parent_ctx = new_parent;
        }
    }
    if (new_parent >= 0 && return_quota > 0ULL) {
        st->ctxs[new_parent].quota_bytes += return_quota;
    }
    st->ctxs[ctx_idx].active        = 0U;
    st->ctxs[ctx_idx].is_root       = 0U;
    st->ctxs[ctx_idx].parent_ctx    = -1;
    st->ctxs[ctx_idx].has_dma_chans = 0U;
    st->ctxs[ctx_idx].dma_in_cid    = 0ULL;
    st->ctxs[ctx_idx].dma_out_cid   = 0ULL;
    st->ctxs[ctx_idx].req_cid       = 0ULL;
    st->ctxs[ctx_idx].resp_cid      = 0ULL;
    st->ctxs[ctx_idx].quota_bytes   = 0ULL;
    st->ctxs[ctx_idx].used_bytes    = 0ULL;
    st->ctxs[ctx_idx].flags         = 0ULL;
}

static void gpu_cleanup_all(struct gpu_driver_state *st) {
    for (uint32_t i = 0; i < MAX_GPU_CTXS; i++) {
        if (st->ctxs[i].active) {
            gpu_cleanup_ctx(st, i);
        }
    }
    for (uint32_t i = 0; i < MAX_GPU_BUFS; i++) {
        if (st->bufs[i].in_use) {
            gpu_free_buf_slot(st, i);
        }
    }
    for (uint32_t i = 0; i < MAX_GPU_PROGS; i++) {
        if (st->progs[i].in_use) {
            gpu_free_prog_slot(st, i);
        }
    }
}

/* ===================== "IXGP" v1 + v2 Validator & SIMT Executor ===================== */

static inline uint8_t gpu_src_byte(const struct ixos_ixcc_bytes_ref *br,
                                   const uint8_t *raw, uint64_t off) {
    return br ? ixos_ixcc_byte_at(br, off) : raw[off];
}

static uint16_t gpu_src_u16_le(const struct ixos_ixcc_bytes_ref *br,
                               const uint8_t *raw, uint64_t off) {
    uint16_t b0 = (uint16_t)gpu_src_byte(br, raw, off);
    uint16_t b1 = (uint16_t)gpu_src_byte(br, raw, off + 1ULL);
    return (uint16_t)(b0 | (uint16_t)(b1 << 8));
}

static uint32_t gpu_src_u32_le(const struct ixos_ixcc_bytes_ref *br,
                               const uint8_t *raw, uint64_t off) {
    uint32_t b0 = (uint32_t)gpu_src_byte(br, raw, off);
    uint32_t b1 = (uint32_t)gpu_src_byte(br, raw, off + 1ULL);
    uint32_t b2 = (uint32_t)gpu_src_byte(br, raw, off + 2ULL);
    uint32_t b3 = (uint32_t)gpu_src_byte(br, raw, off + 3ULL);
    return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
}

/*
 * Single canonical `"IXGP"` v1 + v2 validator & decoder shared by `gpu_driver_main`
 * (decoding `ixos_ixcc_bytes_ref`) and `gpu_simt_worker_main` (decoding raw `prog_bytes`).
 *
 * Accepts:
 *   - `version == 1`: 16-byte header, `lds_words = 0`, 22 v1 opcodes;
 *   - `version == 2`: 20-byte header (`0 <= lds_words <= 1024`, reserved bytes 18..19 == 0,
 *     `lds_words >= 1` required whenever `ldsLoadU32`/`ldsStoreU32` is present), all 27
 *     opcodes, balanced loop nesting (`depth <= 4`, `1 <= tripCount <= 1024`, expanded ops
 *     `<= 65536`), precomputing `match_end[pc]` / `match_begin[pc]`.
 *
 * Returns `1` on valid kernel, `0` on any violation.
 */
static int gpu_validate_and_decode_ixgp_src(const struct ixos_ixcc_bytes_ref *br,
                                            const uint8_t *raw, uint64_t raw_len,
                                            struct gpu_prog_decoded *out_prog) {
    uint64_t total_len = br ? br->len : raw_len;
    if ((!br && !raw) || total_len < (uint64_t)IXGP_HEADER_SIZE) return 0;

    uint32_t magic           = gpu_src_u32_le(br, raw, 0ULL);
    uint8_t  version         = gpu_src_byte(br, raw, 4ULL);
    uint8_t  num_regs        = gpu_src_byte(br, raw, 5ULL);
    uint8_t  num_bindings    = gpu_src_byte(br, raw, 6ULL);
    uint8_t  num_push_consts = gpu_src_byte(br, raw, 7ULL);
    uint16_t wg_size_x       = gpu_src_u16_le(br, raw, 8ULL);
    uint16_t num_instrs      = gpu_src_u16_le(br, raw, 10ULL);
    uint32_t binding_rw_mask = gpu_src_u32_le(br, raw, 12ULL);

    if (magic != IXGP_MAGIC) return 0;

    uint64_t hdr_size  = 0ULL;
    uint16_t lds_words = 0U;
    if (version == (uint8_t)IXGP_VERSION) {
        hdr_size  = (uint64_t)IXGP_HEADER_SIZE;
        lds_words = 0U;
    } else if (version == (uint8_t)IXGP_VERSION_2) {
        if (total_len < (uint64_t)IXGP_HEADER_V2_SIZE) return 0;
        hdr_size          = (uint64_t)IXGP_HEADER_V2_SIZE;
        lds_words         = gpu_src_u16_le(br, raw, 16ULL);
        uint16_t reserved = gpu_src_u16_le(br, raw, 18ULL);
        if (reserved != 0U) return 0;
        if (lds_words == 0U || lds_words > (uint16_t)IXGP_MAX_LDS_WORDS) return 0;
    } else {
        return 0;
    }

    if (num_regs < 1U || num_regs > (uint8_t)IXGP_MAX_REGS) return 0;
    if (num_bindings < 1U || num_bindings > (uint8_t)IXGP_MAX_BINDINGS) return 0;
    if (num_push_consts > (uint8_t)IXGP_MAX_PUSH_CONSTS) return 0;
    if (wg_size_x < 1U || wg_size_x > (uint16_t)IXGP_MAX_WG_SIZE_X) return 0;
    if (num_instrs > (uint16_t)IXGP_MAX_INSTRS) return 0;

    uint64_t expected_len = hdr_size + (uint64_t)IXGP_INSTR_SIZE * (uint64_t)num_instrs;
    if (total_len != expected_len) return 0;

    if (num_bindings >= 32U || (binding_rw_mask >> num_bindings) != 0U) return 0;

    uint64_t frame_ops[IXGP_MAX_LOOP_DEPTH + 1U];
    uint32_t frame_trip[IXGP_MAX_LOOP_DEPTH + 1U];
    uint16_t frame_begin[IXGP_MAX_LOOP_DEPTH + 1U];
    for (uint32_t d = 0U; d <= IXGP_MAX_LOOP_DEPTH; d++) {
        frame_ops[d]   = 0ULL;
        frame_trip[d]  = 0U;
        frame_begin[d] = 0U;
    }
    uint32_t depth         = 0U;
    uint8_t  uses_lockstep = 0U;
    uint8_t  uses_loops    = 0U;
    uint32_t reads_rw_mask = 0U;

    if (out_prog) {
        for (uint32_t i = 0U; i < (uint32_t)num_instrs; i++) {
            out_prog->match_end[i]   = 0U;
            out_prog->match_begin[i] = 0U;
        }
    }

    for (uint32_t i = 0U; i < (uint32_t)num_instrs; i++) {
        uint64_t off = hdr_size + (uint64_t)IXGP_INSTR_SIZE * (uint64_t)i;
        uint8_t  op  = gpu_src_byte(br, raw, off);
        uint8_t  dst = gpu_src_byte(br, raw, off + 1ULL);
        uint8_t  a   = gpu_src_byte(br, raw, off + 2ULL);
        uint8_t  b   = gpu_src_byte(br, raw, off + 3ULL);
        uint32_t imm = gpu_src_u32_le(br, raw, off + 4ULL);

        int is_loop_ctrl = 0;

        if (op == IXGP_OP_NOP) {
            if (dst != 0U || a != 0U || b != 0U || imm != 0U) return 0;
        } else if (op == IXGP_OP_CONST_U32) {
            if (a != 0U || b != 0U || dst >= num_regs) return 0;
        } else if (op == IXGP_OP_GET_GID_X || op == IXGP_OP_GET_LID_X ||
                   op == IXGP_OP_GET_GRP_X || op == IXGP_OP_GET_GRID_X) {
            if (a != 0U || b != 0U || imm != 0U || dst >= num_regs) return 0;
        } else if (op == IXGP_OP_LOAD_PUSH) {
            if (b != 0U || imm != 0U || dst >= num_regs || a >= num_push_consts) return 0;
        } else if (op == IXGP_OP_ADD_U32 || op == IXGP_OP_SUB_U32 ||
                   op == IXGP_OP_MULLO_U32 || op == IXGP_OP_MULHI_U32 ||
                   op == IXGP_OP_AND_U32 || op == IXGP_OP_OR_U32 ||
                   op == IXGP_OP_XOR_U32 || op == IXGP_OP_SHL_U32 ||
                   op == IXGP_OP_SHR_U32 || op == IXGP_OP_CMPLT_U32 ||
                   op == IXGP_OP_CMPEQ_U32) {
            if (imm != 0U || dst >= num_regs || a >= num_regs || b >= num_regs) return 0;
        } else if (op == IXGP_OP_SELECT_U32) {
            if (imm >= 256U || dst >= num_regs || a >= num_regs ||
                b >= num_regs || imm >= (uint32_t)num_regs) {
                return 0;
            }
        } else if (op == IXGP_OP_LOAD_U32) {
            /* dst = dest reg, a = binding, b = idxReg */
            if (imm != 0U || dst >= num_regs || a >= num_bindings || b >= num_regs) return 0;
            if (a < 32U && (((binding_rw_mask >> a) & 1U) != 0U)) {
                reads_rw_mask |= (1U << a);
            }
        } else if (op == IXGP_OP_STORE_U32) {
            /* dst = binding, a = idxReg, b = valReg; binding MUST be RW in mask! */
            if (imm != 0U || dst >= num_bindings || dst >= 32U ||
                ((binding_rw_mask >> dst) & 1U) == 0U ||
                a >= num_regs || b >= num_regs) {
                return 0;
            }
        } else if (op == IXGP_OP_GUARD_LT) {
            if (dst != 0U || imm != 0U || a >= num_regs || b >= num_regs) return 0;
        } else if (op == IXGP_OP_LDS_LOAD_U32) {
            /* [0x22, dst, idxReg, 0, 0] */
            if (version != (uint8_t)IXGP_VERSION_2 || lds_words == 0U ||
                b != 0U || imm != 0U || dst >= num_regs || a >= num_regs) {
                return 0;
            }
            uses_lockstep = 1U;
        } else if (op == IXGP_OP_LDS_STORE_U32) {
            /* [0x23, 0, idxReg, valReg, 0] */
            if (version != (uint8_t)IXGP_VERSION_2 || lds_words == 0U ||
                dst != 0U || imm != 0U || a >= num_regs || b >= num_regs) {
                return 0;
            }
            uses_lockstep = 1U;
        } else if (op == IXGP_OP_BARRIER) {
            /* [0x31, 0, 0, 0, 0] */
            if (dst != 0U || a != 0U || b != 0U || imm != 0U) {
                return 0;
            }
            uses_lockstep = 1U;
        } else if (op == IXGP_OP_FOR_BEGIN) {
            /* [0x32, idxReg, 0, 0, tripCount] */
            if (a != 0U || b != 0U || dst >= num_regs ||
                imm < 1U || imm > IXGP_MAX_LOOP_TRIP) {
                return 0;
            }
            if (depth >= IXGP_MAX_LOOP_DEPTH) return 0;
            depth++;
            frame_begin[depth] = (uint16_t)i;
            frame_trip[depth]  = imm;
            frame_ops[depth]   = 0ULL;
            uses_loops         = 1U;
            is_loop_ctrl       = 1;
        } else if (op == IXGP_OP_FOR_END) {
            /* [0x33, 0, 0, 0, 0] */
            if (dst != 0U || a != 0U || b != 0U || imm != 0U) {
                return 0;
            }
            if (depth == 0U) return 0;
            uint16_t bpc      = frame_begin[depth];
            uint64_t body_ops = frame_ops[depth];
            uint64_t per_iter = body_ops + 1ULL;
            uint64_t trip     = (uint64_t)frame_trip[depth];
            if (per_iter > ((uint64_t)IXGP_MAX_EXPANDED_OPS / trip)) return 0;
            uint64_t loop_total = per_iter * trip;
            depth--;
            if (loop_total > (uint64_t)IXGP_MAX_EXPANDED_OPS ||
                frame_ops[depth] > ((uint64_t)IXGP_MAX_EXPANDED_OPS - loop_total)) {
                return 0;
            }
            frame_ops[depth] += loop_total;
            if (out_prog) {
                out_prog->match_end[bpc] = (uint16_t)i;
                out_prog->match_begin[i] = bpc;
            }
            is_loop_ctrl = 1;
        } else {
            return 0;
        }

        if (!is_loop_ctrl) {
            if (frame_ops[depth] >= (uint64_t)IXGP_MAX_EXPANDED_OPS) return 0;
            frame_ops[depth] += 1ULL;
        }

        if (out_prog) {
            out_prog->instrs[i].op  = op;
            out_prog->instrs[i].dst = dst;
            out_prog->instrs[i].a   = a;
            out_prog->instrs[i].b   = b;
            out_prog->instrs[i].imm = imm;
        }
    }

    if (depth != 0U) return 0;
    if (frame_ops[0] > (uint64_t)IXGP_MAX_EXPANDED_OPS) return 0;
    if (uses_lockstep && wg_size_x > (uint16_t)GPU_V2_MAX_WG_SIZE_X) return 0;

    if (out_prog) {
        out_prog->binding_rw_mask = binding_rw_mask;
        out_prog->reads_rw_mask   = reads_rw_mask;
        out_prog->wg_size_x       = wg_size_x;
        out_prog->num_instrs      = num_instrs;
        out_prog->lds_words       = lds_words;
        out_prog->version         = version;
        out_prog->num_regs        = num_regs;
        out_prog->num_bindings    = num_bindings;
        out_prog->num_push_consts = num_push_consts;
        out_prog->uses_lockstep   = uses_lockstep;
        out_prog->uses_loops      = uses_loops;
    }
    return 1;
}

static inline void gpu_exec_scalar_op(const struct gpu_prog_instr *ins,
                                      uint32_t *regs,
                                      uint32_t grid_x, uint32_t gid_x,
                                      uint32_t lid_x, uint32_t grp_x,
                                      const uint32_t push[IXGP_MAX_PUSH_CONSTS],
                                      const uint32_t *const bound_ro[MAX_DISPATCH_BINDS],
                                      uint32_t *const bound_rw[MAX_DISPATCH_BINDS],
                                      const uint32_t bound_len[MAX_DISPATCH_BINDS],
                                      uint32_t *lds_or_null, uint32_t lds_words,
                                      uint32_t rw_slot, uint64_t *rw_dirty_bits) {
    uint8_t op = ins->op;
    if (op == IXGP_OP_NOP) {
        /* no-op */
    } else if (op == IXGP_OP_CONST_U32) {
        regs[ins->dst] = ins->imm;
    } else if (op == IXGP_OP_GET_GID_X) {
        regs[ins->dst] = gid_x;
    } else if (op == IXGP_OP_GET_LID_X) {
        regs[ins->dst] = lid_x;
    } else if (op == IXGP_OP_GET_GRP_X) {
        regs[ins->dst] = grp_x;
    } else if (op == IXGP_OP_GET_GRID_X) {
        regs[ins->dst] = grid_x;
    } else if (op == IXGP_OP_LOAD_PUSH) {
        regs[ins->dst] = push[ins->a];
    } else if (op == IXGP_OP_ADD_U32) {
        regs[ins->dst] = regs[ins->a] + regs[ins->b];
    } else if (op == IXGP_OP_SUB_U32) {
        regs[ins->dst] = regs[ins->a] - regs[ins->b];
    } else if (op == IXGP_OP_MULLO_U32) {
        regs[ins->dst] = regs[ins->a] * regs[ins->b];
    } else if (op == IXGP_OP_MULHI_U32) {
        uint64_t prod = (uint64_t)regs[ins->a] * (uint64_t)regs[ins->b];
        regs[ins->dst] = (uint32_t)(prod >> 32);
    } else if (op == IXGP_OP_AND_U32) {
        regs[ins->dst] = regs[ins->a] & regs[ins->b];
    } else if (op == IXGP_OP_OR_U32) {
        regs[ins->dst] = regs[ins->a] | regs[ins->b];
    } else if (op == IXGP_OP_XOR_U32) {
        regs[ins->dst] = regs[ins->a] ^ regs[ins->b];
    } else if (op == IXGP_OP_SHL_U32) {
        regs[ins->dst] = regs[ins->a] << (regs[ins->b] & 31U);
    } else if (op == IXGP_OP_SHR_U32) {
        regs[ins->dst] = regs[ins->a] >> (regs[ins->b] & 31U);
    } else if (op == IXGP_OP_CMPLT_U32) {
        regs[ins->dst] = (regs[ins->a] < regs[ins->b]) ? 1U : 0U;
    } else if (op == IXGP_OP_CMPEQ_U32) {
        regs[ins->dst] = (regs[ins->a] == regs[ins->b]) ? 1U : 0U;
    } else if (op == IXGP_OP_SELECT_U32) {
        regs[ins->dst] = (regs[ins->imm] != 0U) ? regs[ins->a] : regs[ins->b];
    } else if (op == IXGP_OP_LOAD_U32) {
        uint32_t idx = regs[ins->b];
        uint8_t  bi  = ins->a;
        if (bi < MAX_DISPATCH_BINDS && idx < bound_len[bi] && bound_ro[bi]) {
            regs[ins->dst] = bound_ro[bi][idx];
        } else {
            regs[ins->dst] = 0U;
        }
    } else if (op == IXGP_OP_STORE_U32) {
        uint32_t idx = regs[ins->a];
        uint8_t  bi  = ins->dst;
        if (bi < MAX_DISPATCH_BINDS && idx < bound_len[bi] && bound_rw[bi]) {
            bound_rw[bi][idx] = regs[ins->b];
            if (rw_dirty_bits && (uint32_t)bi == rw_slot && idx < 16384U) {
                rw_dirty_bits[idx >> 6] |= (1ULL << (idx & 63U));
            }
        }
    } else if (op == IXGP_OP_LDS_LOAD_U32) {
        uint32_t idx = regs[ins->a];
        if (lds_or_null && idx < lds_words) {
            regs[ins->dst] = lds_or_null[idx];
        } else {
            regs[ins->dst] = 0U;
        }
    } else if (op == IXGP_OP_LDS_STORE_U32) {
        uint32_t idx = regs[ins->a];
        if (lds_or_null && idx < lds_words) {
            lds_or_null[idx] = regs[ins->b];
        }
    }
}

struct gpu_loop_frame {
    uint16_t begin_pc;
    uint8_t  idx_reg;
    uint8_t  _pad;
    uint32_t cur;
    uint32_t trip;
};

/*
 * Lockstep workgroup executor for `"IXGP"` v2 kernels (`ldsLoadU32`, `ldsStoreU32`,
 * `barrier`, `forBegin`/`forEnd`, `guardLt`). Executes workgroups `[wg_start, wg_end)`
 * deterministically instruction-by-instruction across all lanes in each workgroup.
 */
static void gpu_exec_workgroup_v2(const struct gpu_prog_decoded *prog,
                                  uint32_t wg_start, uint32_t wg_end, uint32_t grid_x,
                                  const uint32_t push[IXGP_MAX_PUSH_CONSTS],
                                  const uint32_t *const bound_ro[MAX_DISPATCH_BINDS],
                                  uint32_t *const bound_rw[MAX_DISPATCH_BINDS],
                                  const uint32_t bound_len[MAX_DISPATCH_BINDS],
                                  struct gpu_wg_scratch *scratch,
                                  uint32_t rw_slot, uint64_t *rw_dirty_bits) {
    const uint32_t wg_x       = (uint32_t)prog->wg_size_x;
    const uint32_t num_regs   = (uint32_t)prog->num_regs;
    const uint32_t num_instrs = (uint32_t)prog->num_instrs;
    const uint32_t lds_words  = (uint32_t)prog->lds_words;

    for (uint32_t grp_x = wg_start; grp_x < wg_end; grp_x++) {
        uint64_t base_gid64 = (uint64_t)grp_x * (uint64_t)wg_x;
        if (base_gid64 >= (uint64_t)grid_x) break;
        uint32_t base_gid = (uint32_t)base_gid64;
        uint32_t wg_lanes = grid_x - base_gid;
        if (wg_lanes > wg_x) wg_lanes = wg_x;

        for (uint32_t i = 0U; i < lds_words; i++) {
            scratch->lds[i] = 0U;
        }
        for (uint32_t lid = 0U; lid < wg_lanes; lid++) {
            scratch->active[lid] = 1U;
            for (uint32_t r = 0U; r < num_regs; r++) {
                scratch->regs[lid][r] = 0U;
            }
        }

        struct gpu_loop_frame lstack[IXGP_MAX_LOOP_DEPTH];
        uint32_t ldepth = 0U;
        uint32_t pc     = 0U;

        while (pc < num_instrs) {
            const struct gpu_prog_instr *ins = &prog->instrs[pc];
            uint8_t op = ins->op;

            if (op == IXGP_OP_FOR_BEGIN) {
                lstack[ldepth].begin_pc = (uint16_t)pc;
                lstack[ldepth].idx_reg  = ins->dst;
                lstack[ldepth]._pad     = 0U;
                lstack[ldepth].cur      = 0U;
                lstack[ldepth].trip     = ins->imm;
                ldepth++;
                for (uint32_t lid = 0U; lid < wg_lanes; lid++) {
                    if (scratch->active[lid]) {
                        scratch->regs[lid][ins->dst] = 0U;
                    }
                }
                pc++;
            } else if (op == IXGP_OP_FOR_END) {
                uint32_t top = ldepth - 1U;
                lstack[top].cur++;
                if (lstack[top].cur < lstack[top].trip) {
                    uint32_t iter = lstack[top].cur;
                    uint8_t  ireg = lstack[top].idx_reg;
                    for (uint32_t lid = 0U; lid < wg_lanes; lid++) {
                        if (scratch->active[lid]) {
                            scratch->regs[lid][ireg] = iter;
                        }
                    }
                    pc = (uint32_t)lstack[top].begin_pc + 1U;
                } else {
                    ldepth--;
                    pc++;
                }
            } else if (op == IXGP_OP_BARRIER || op == IXGP_OP_NOP) {
                /* All lanes step lockstep; barrier visibility is guaranteed here. */
                pc++;
            } else if (op == IXGP_OP_GUARD_LT) {
                for (uint32_t lid = 0U; lid < wg_lanes; lid++) {
                    if (scratch->active[lid]) {
                        if (!(scratch->regs[lid][ins->a] < scratch->regs[lid][ins->b])) {
                            scratch->active[lid] = 0U;
                        }
                    }
                }
                pc++;
            } else {
                for (uint32_t lid = 0U; lid < wg_lanes; lid++) {
                    if (!scratch->active[lid]) continue;
                    gpu_exec_scalar_op(ins, scratch->regs[lid],
                                       grid_x, base_gid + lid, lid, grp_x,
                                       push, bound_ro, bound_rw, bound_len,
                                       scratch->lds, lds_words,
                                       rw_slot, rw_dirty_bits);
                }
                pc++;
            }
        }
    }
}

/*
 * Fast lane-by-lane executor for `"IXGP"` v1 kernels (and loop-only v2 kernels with
 * `wg_size_x > 256`) across workgroup range `[wg_start, wg_end)`.
 */
static void gpu_exec_workgroup_lanes(const struct gpu_prog_decoded *prog,
                                     uint32_t wg_start, uint32_t wg_end, uint32_t grid_x,
                                     const uint32_t push[IXGP_MAX_PUSH_CONSTS],
                                     const uint32_t *const bound_ro[MAX_DISPATCH_BINDS],
                                     uint32_t *const bound_rw[MAX_DISPATCH_BINDS],
                                     const uint32_t bound_len[MAX_DISPATCH_BINDS],
                                     uint32_t rw_slot, uint64_t *rw_dirty_bits) {
    const uint32_t wg_x       = (uint32_t)prog->wg_size_x;
    const uint32_t num_regs   = (uint32_t)prog->num_regs;
    const uint32_t num_instrs = (uint32_t)prog->num_instrs;

    uint64_t start_gid64 = (uint64_t)wg_start * (uint64_t)wg_x;
    uint64_t end_gid64   = (uint64_t)wg_end * (uint64_t)wg_x;
    if (start_gid64 >= (uint64_t)grid_x) return;
    if (end_gid64 > (uint64_t)grid_x) end_gid64 = (uint64_t)grid_x;

    uint32_t start_gid = (uint32_t)start_gid64;
    uint32_t end_gid   = (uint32_t)end_gid64;

    for (uint32_t gid_x = start_gid; gid_x < end_gid; gid_x++) {
        uint32_t regs[IXGP_MAX_REGS];
        for (uint32_t r = 0U; r < num_regs; r++) regs[r] = 0U;

        const uint32_t lid_x = gid_x % wg_x;
        const uint32_t grp_x = gid_x / wg_x;

        struct gpu_loop_frame lstack[IXGP_MAX_LOOP_DEPTH];
        uint32_t ldepth = 0U;
        uint32_t pc     = 0U;

        while (pc < num_instrs) {
            const struct gpu_prog_instr *ins = &prog->instrs[pc];
            uint8_t op = ins->op;

            if (op == IXGP_OP_GUARD_LT) {
                if (!(regs[ins->a] < regs[ins->b])) {
                    break; /* halt lane immediately */
                }
                pc++;
            } else if (op == IXGP_OP_FOR_BEGIN) {
                lstack[ldepth].begin_pc = (uint16_t)pc;
                lstack[ldepth].idx_reg  = ins->dst;
                lstack[ldepth]._pad     = 0U;
                lstack[ldepth].cur      = 0U;
                lstack[ldepth].trip     = ins->imm;
                ldepth++;
                regs[ins->dst] = 0U;
                pc++;
            } else if (op == IXGP_OP_FOR_END) {
                uint32_t top = ldepth - 1U;
                lstack[top].cur++;
                if (lstack[top].cur < lstack[top].trip) {
                    regs[lstack[top].idx_reg] = lstack[top].cur;
                    pc = (uint32_t)lstack[top].begin_pc + 1U;
                } else {
                    ldepth--;
                    pc++;
                }
            } else {
                gpu_exec_scalar_op(ins, regs, grid_x, gid_x, lid_x, grp_x,
                                   push, bound_ro, bound_rw, bound_len,
                                   0, 0U, rw_slot, rw_dirty_bits);
                pc++;
            }
        }
    }
}

/*
 * Unified workgroup-range entry shared by sequential driver dispatch and parallel workers.
 * Returns `1` on success, `0` if scratch slab allocation failed (OOM).
 */
static int gpu_exec_workgroup_range(const struct gpu_prog_decoded *prog,
                                    uint32_t wg_start, uint32_t wg_end, uint32_t grid_x,
                                    const uint32_t push[IXGP_MAX_PUSH_CONSTS],
                                    const uint32_t *const bound_ro[MAX_DISPATCH_BINDS],
                                    uint32_t *const bound_rw[MAX_DISPATCH_BINDS],
                                    const uint32_t bound_len[MAX_DISPATCH_BINDS],
                                    struct gpu_wg_scratch *prealloc_scratch,
                                    uint32_t rw_slot, uint64_t *rw_dirty_bits) {
    if (wg_start >= wg_end) return 1;

    int want_v2 = (prog->uses_lockstep != 0U) ||
                  (prog->version == (uint8_t)IXGP_VERSION_2 &&
                   prog->wg_size_x <= (uint16_t)GPU_V2_MAX_WG_SIZE_X);

    if (want_v2) {
        struct gpu_wg_scratch *scratch = prealloc_scratch;
        int owned_scratch = 0;
        if (!scratch) {
            scratch = (struct gpu_wg_scratch *)ixos_slab_alloc(4ULL);
            if (!scratch) return 0;
            owned_scratch = 1;
        }
        gpu_exec_workgroup_v2(prog, wg_start, wg_end, grid_x, push,
                              bound_ro, bound_rw, bound_len,
                              scratch, rw_slot, rw_dirty_bits);
        if (owned_scratch) {
            gpu_scrub_bytes(scratch, sizeof(*scratch));
            (void)ixos_slab_free(scratch);
        }
        return 1;
    }

    gpu_exec_workgroup_lanes(prog, wg_start, wg_end, grid_x, push,
                             bound_ro, bound_rw, bound_len,
                             rw_slot, rw_dirty_bits);
    return 1;
}

/* ===================== Multi-Core Parallel SIMT Worker Entrypoint ===================== */

void gpu_simt_worker_main(void *region_base, uint64_t job_cid, uint64_t done_cid) {
    (void)region_base;

    struct ixos_msg jm;
    jm.kind = IXOS_MSG_INLINE_WORD; jm.value = 0ULL; jm.handle = 0ULL;
    for (;;) {
        int64_t rc = ixos_ipc_recv(job_cid, 4ULL, &jm);
        if (rc == -11LL) {
            ixos_yield();
            continue;
        }
        if (rc != 0LL) ixos_exit(1ULL);
        break;
    }
    if (jm.kind != IXOS_MSG_OWNED || jm.value == 0ULL) {
        gpu_release_msg(&jm);
        ixos_exit(2ULL);
    }

    uint8_t *job_slab = (uint8_t *)(uintptr_t)(jm.value & ~(IXOS_IXCC_SLAB_BYTES - 1ULL));
    struct ixos_gpu_worker_job *job = (struct ixos_gpu_worker_job *)(job_slab + WORKER_OFF_JOB);

    uint64_t frozen_aids[MAX_DISPATCH_BINDS];
    uint8_t  has_frozen[MAX_DISPATCH_BINDS];
    const uint32_t *ro_ptrs[MAX_DISPATCH_BINDS];
    for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) {
        frozen_aids[bi] = 0ULL;
        has_frozen[bi]  = 0U;
        ro_ptrs[bi]     = 0;
    }

    void *shard_slab = 0;

    for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) {
        if (((job->frozen_bind_mask >> bi) & 1U) == 0U) continue;
        struct ixos_msg fm;
        fm.kind = IXOS_MSG_INLINE_WORD; fm.value = 0ULL; fm.handle = 0ULL;
        for (;;) {
            int64_t rc = ixos_ipc_recv(job_cid, 4ULL, &fm);
            if (rc == -11LL) {
                ixos_yield();
                continue;
            }
            if (rc != 0LL) goto worker_fail;
            break;
        }
        if (fm.kind != IXOS_MSG_FROZEN || fm.value == 0ULL) {
            gpu_release_msg(&fm);
            goto worker_fail;
        }
        frozen_aids[bi] = fm.handle;
        has_frozen[bi]  = 1U;
        ro_ptrs[bi]     = (const uint32_t *)(uintptr_t)fm.value;
    }

    if (job->prog_len == 0U || job->prog_len > IXOS_GPU_WORKER_MAX_PROG_BYTES ||
        job->num_bindings > MAX_DISPATCH_BINDS ||
        job->rw_slot >= job->num_bindings ||
        job->wg_start > job->wg_end) {
        goto worker_fail;
    }

    struct gpu_prog_decoded *prog = (struct gpu_prog_decoded *)(job_slab + WORKER_OFF_PROG);
    if (!gpu_validate_and_decode_ixgp_src(0, job->prog_bytes, (uint64_t)job->prog_len, prog)) {
        goto worker_fail;
    }

    shard_slab = ixos_slab_alloc(4ULL);
    if (!shard_slab) goto worker_fail;

    uint32_t rw_slot  = job->rw_slot;
    uint32_t rw_bytes = job->buf_sizes[rw_slot];
    if (rw_bytes > (uint32_t)IXOS_IXCC_SLAB_BYTES) goto worker_fail;

    if (has_frozen[rw_slot] && ro_ptrs[rw_slot]) {
        gpu_copy_bytes(shard_slab, ro_ptrs[rw_slot], (uint64_t)rw_bytes);
    } else {
        gpu_scrub_bytes(shard_slab, (uint64_t)rw_bytes);
    }

    const uint32_t *bound_ro[MAX_DISPATCH_BINDS];
    uint32_t       *bound_rw[MAX_DISPATCH_BINDS];
    uint32_t        bound_len[MAX_DISPATCH_BINDS];
    for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) {
        bound_ro[bi]  = 0;
        bound_rw[bi]  = 0;
        bound_len[bi] = job->buf_sizes[bi] / 4U;
        if (bi < job->num_bindings) {
            if (bi == rw_slot) {
                bound_ro[bi] = (const uint32_t *)shard_slab;
                bound_rw[bi] = (uint32_t *)shard_slab;
            } else {
                bound_ro[bi] = ro_ptrs[bi];
            }
        }
    }

    uint64_t *dirty_bits = (uint64_t *)(job_slab + WORKER_OFF_DIRTY);
    for (uint32_t w = 0U; w < IXOS_GPU_WORKER_DIRTY_WORDS; w++) {
        dirty_bits[w] = 0ULL;
    }

    struct gpu_wg_scratch *scratch = (struct gpu_wg_scratch *)(job_slab + WORKER_OFF_SCRATCH);
    uint32_t wg_done = job->wg_end - job->wg_start;

    (void)gpu_exec_workgroup_range(prog, job->wg_start, job->wg_end, job->grid_x,
                                   job->push, bound_ro, bound_rw, bound_len,
                                   scratch, rw_slot, dirty_bits);

    /* Repurpose `job_slab` in place as `done_slab` (non-overlapping with WORKER_OFF_DIRTY). */
    struct ixos_gpu_worker_done *done = (struct ixos_gpu_worker_done *)job_slab;
    done->status  = 0U;
    done->wg_done = wg_done;
    for (uint32_t w = 0U; w < IXOS_GPU_WORKER_DIRTY_WORDS; w++) {
        done->dirty_bits[w] = dirty_bits[w];
    }
    gpu_scrub_bytes(job_slab + sizeof(struct ixos_gpu_worker_done),
                    IXOS_IXCC_SLAB_BYTES - sizeof(struct ixos_gpu_worker_done));

    int64_t s1 = ixos_ipc_send_blocking(done_cid, IXOS_MSG_OWNED,
                                        (uint64_t)(uintptr_t)shard_slab, 0ULL,
                                        IXOS_GPU_WORKER_DONE_TYPE);
    if (s1 != 0LL) {
        goto worker_fail;
    }
    shard_slab = 0; /* ownership transferred */

    int64_t s2 = ixos_ipc_send_blocking(done_cid, IXOS_MSG_OWNED,
                                        (uint64_t)(uintptr_t)job_slab, 0ULL,
                                        IXOS_GPU_WORKER_DONE_TYPE);
    if (s2 != 0LL) {
        goto worker_fail;
    }
    job_slab = 0; /* ownership transferred */

    for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) {
        if (has_frozen[bi]) {
            (void)ixos_drop_arena(frozen_aids[bi]);
        }
    }
    ixos_exit(0ULL);

worker_fail:
    for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) {
        if (has_frozen[bi]) {
            (void)ixos_drop_arena(frozen_aids[bi]);
        }
    }
    if (shard_slab) {
        gpu_scrub_bytes(shard_slab, IXOS_IXCC_SLAB_BYTES);
        (void)ixos_slab_free(shard_slab);
    }
    if (job_slab) {
        gpu_scrub_bytes(job_slab, IXOS_IXCC_SLAB_BYTES);
        (void)ixos_slab_free(job_slab);
    }
    ixos_exit(1ULL);
}

/* ===================== Multi-Core Parallel SIMT Dispatcher ===================== */

/*
 * Splits `[0, num_wgs)` across `K = min(st->simt_workers, num_wgs)` zero-cap
 * `gpu_simt_worker_main` SIPs running in parallel across CPU cores, sharing `PF_R` frozen
 * input arenas zero-copy and merging dirty output `u32` words back into `bound_rw[rw_slot]`.
 *
 * Returns:
 *   `1` = completed in parallel (with sequential tail if fewer than `K` workers spawned);
 *   `0` = could not start any worker (caller should fall back to sequential execution);
 *  `-1` = a spawned worker failed mid-dispatch (caller should return error).
 */
static int gpu_dispatch_parallel(struct gpu_driver_state *st,
                                 const struct gpu_prog_slab *ps,
                                 uint32_t grid_x, uint32_t num_wgs,
                                 uint32_t rw_slot,
                                 const uint32_t push[IXGP_MAX_PUSH_CONSTS],
                                 const uint32_t *const bound_ro[MAX_DISPATCH_BINDS],
                                 uint32_t *const bound_rw[MAX_DISPATCH_BINDS],
                                 const uint32_t bound_len[MAX_DISPATCH_BINDS],
                                 const uint32_t buf_sizes[MAX_DISPATCH_BINDS]) {
    uint32_t nworkers = st->simt_workers;
    if (nworkers > MAX_SIMT_WORKERS) nworkers = MAX_SIMT_WORKERS;
    if (nworkers > num_wgs) nworkers = num_wgs;
    if (nworkers < 2U) return 0;

    if (ps->raw_len == 0U || ps->raw_len > IXOS_GPU_WORKER_MAX_PROG_BYTES) return 0;

    /* Step 1: Freeze PF_R snapshots of RO inputs (and RW buffer only if kernel reads it). */
    uint64_t frozen_aids[MAX_DISPATCH_BINDS];
    uint32_t frozen_bind_mask = 0U;
    for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) frozen_aids[bi] = 0ULL;

    for (uint32_t bi = 0U; bi < (uint32_t)ps->dec.num_bindings; bi++) {
        int need_snap = (bi != rw_slot) || (((ps->dec.reads_rw_mask >> bi) & 1U) != 0U);
        if (!need_snap) continue;

        void *tmp = ixos_slab_alloc(4ULL);
        if (!tmp) goto fail_drop_arenas;
        gpu_copy_bytes(tmp, bound_ro[bi], (uint64_t)buf_sizes[bi]);
        if (buf_sizes[bi] < (uint32_t)IXOS_IXCC_SLAB_BYTES) {
            gpu_scrub_bytes((uint8_t *)tmp + buf_sizes[bi],
                            IXOS_IXCC_SLAB_BYTES - (uint64_t)buf_sizes[bi]);
        }
        int64_t aid = ixos_freeze_arena(tmp, IXOS_GPU_WORKER_JOB_TYPE);
        if (aid < 0) {
            gpu_scrub_bytes(tmp, IXOS_IXCC_SLAB_BYTES);
            (void)ixos_slab_free(tmp);
            goto fail_drop_arenas;
        }
        frozen_aids[bi]   = (uint64_t)aid;
        frozen_bind_mask |= (1U << bi);
    }

    /* Step 2: Spawn up to `nworkers` zero-cap workers with typed channel delegation. */
    uint64_t pending_cids[MAX_SIMT_WORKERS];
    uint32_t n_spawned = 0U;
    uint32_t base_wgs  = num_wgs / nworkers;
    uint32_t rem_wgs   = num_wgs % nworkers;
    uint32_t cur_wg    = 0U;
    int      worker_err = 0;

    for (uint32_t w = 0U; w < nworkers; w++) {
        uint32_t cnt      = base_wgs + ((w < rem_wgs) ? 1U : 0U);
        uint32_t wg_start = cur_wg;
        uint32_t wg_end   = cur_wg + cnt;

        int64_t jcid = ixos_open_chan(IXOS_SELF_SIP, IXOS_GPU_WORKER_JOB_TYPE, 8ULL);
        int64_t dcid = ixos_open_chan(IXOS_SELF_SIP, IXOS_GPU_WORKER_DONE_TYPE, 4ULL);
        if (jcid < 0 || dcid < 0) break;

        void *job_slab = ixos_slab_alloc(4ULL);
        if (!job_slab) break;

        struct ixos_gpu_worker_job *job = (struct ixos_gpu_worker_job *)job_slab;
        gpu_scrub_bytes(job, sizeof(*job));
        job->wg_start         = wg_start;
        job->wg_end           = wg_end;
        job->grid_x           = grid_x;
        for (uint32_t p = 0U; p < IXGP_MAX_PUSH_CONSTS; p++) job->push[p] = push[p];
        job->num_bindings     = (uint32_t)ps->dec.num_bindings;
        job->binding_rw_mask  = ps->dec.binding_rw_mask;
        job->frozen_bind_mask = frozen_bind_mask;
        job->rw_slot          = rw_slot;
        for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) {
            job->buf_sizes[bi] = buf_sizes[bi];
            job->buf_ptrs[bi]  = 0ULL;
        }
        job->prog_ptr = 0ULL;
        job->prog_len = ps->raw_len;
        gpu_copy_bytes(job->prog_bytes, ps->raw_bytes, (uint64_t)ps->raw_len);

        struct ixos_spawn_arg sargs[2];
        sargs[0].kind   = IXOS_SPAWN_ARG_CHAN_RECV;
        sargs[0].arg0   = (uint64_t)jcid;
        sargs[0].offset = 0ULL;
        sargs[0].cls    = 0ULL;
        for (int k = 0; k < 4; k++) sargs[0].type_addr[k] = IXOS_GPU_WORKER_JOB_TYPE[k];

        sargs[1].kind   = IXOS_SPAWN_ARG_CHAN_SEND;
        sargs[1].arg0   = (uint64_t)dcid;
        sargs[1].offset = 0ULL;
        sargs[1].cls    = 0ULL;
        for (int k = 0; k < 4; k++) sargs[1].type_addr[k] = IXOS_GPU_WORKER_DONE_TYPE[k];

        int64_t child_sid = ixos_spawn_typed(st->account, IXOS_GPU_SIMT_WORKER_ENTRY,
                                             sargs, 2ULL);
        if (child_sid < 0) {
            gpu_scrub_bytes(job_slab, sizeof(*job));
            (void)ixos_slab_free(job_slab);
            break;
        }

        int64_t rc = gpu_ipc_send_bounded((uint64_t)jcid, IXOS_MSG_OWNED,
                                          (uint64_t)(uintptr_t)job_slab, 0ULL,
                                          IXOS_GPU_WORKER_JOB_TYPE);
        if (rc != 0LL) {
            gpu_scrub_bytes(job_slab, sizeof(*job));
            (void)ixos_slab_free(job_slab);
            (void)ixos_kill((uint64_t)child_sid);
            worker_err = 1;
            break;
        }

        for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) {
            if (((frozen_bind_mask >> bi) & 1U) == 0U) continue;
            int64_t frc = gpu_ipc_send_bounded((uint64_t)jcid, IXOS_MSG_FROZEN,
                                               frozen_aids[bi], 0ULL,
                                               IXOS_GPU_WORKER_JOB_TYPE);
            if (frc != 0LL) {
                (void)ixos_kill((uint64_t)child_sid);
                worker_err = 1;
                break;
            }
        }
        if (worker_err) break;

        pending_cids[n_spawned++] = (uint64_t)dcid;
        cur_wg = wg_end;
    }

    /* Driver drops its own arena refs immediately; live workers hold their own refs. */
    for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) {
        if (((frozen_bind_mask >> bi) & 1U) != 0U) {
            (void)ixos_drop_arena(frozen_aids[bi]);
        }
    }

    if (n_spawned == 0U) {
        return worker_err ? -1 : 0;
    }

    /* Step 3: Collect all worker replies via `ixos_ipc_recv_any` and merge dirty words. */
    uint32_t  n_pending  = n_spawned;
    uint32_t *rw_dst     = bound_rw[rw_slot];
    uint32_t  rw_u32_len = bound_len[rw_slot];

    while (n_pending > 0U) {
        uint64_t ready_cid = 0ULL;
        struct ixos_msg m1;
        m1.kind = IXOS_MSG_INLINE_WORD; m1.value = 0ULL; m1.handle = 0ULL;

        int64_t rrc = ixos_ipc_recv_any(pending_cids, (uint64_t)n_pending, 4ULL,
                                        &ready_cid, &m1);
        if (rrc == -11LL) {
            ixos_yield();
            continue;
        }

        /* Remove `ready_cid` from `pending_cids`. */
        uint32_t found = n_pending;
        for (uint32_t i = 0U; i < n_pending; i++) {
            if (pending_cids[i] == ready_cid) {
                found = i;
                break;
            }
        }
        if (found < n_pending) {
            for (uint32_t i = found; i + 1U < n_pending; i++) {
                pending_cids[i] = pending_cids[i + 1U];
            }
            n_pending--;
        } else {
            gpu_release_msg(&m1);
            worker_err = 1;
            break;
        }

        if (rrc != 0LL || m1.kind != IXOS_MSG_OWNED || m1.value == 0ULL) {
            gpu_release_msg(&m1);
            worker_err = 1;
            continue;
        }

        struct ixos_msg m2;
        m2.kind = IXOS_MSG_INLINE_WORD; m2.value = 0ULL; m2.handle = 0ULL;
        int64_t rrc2 = gpu_ipc_recv_bounded(ready_cid, 4ULL, &m2);

        void *shard_slab = (void *)(uintptr_t)(m1.value & ~(IXOS_IXCC_SLAB_BYTES - 1ULL));
        if (rrc2 != 0LL || m2.kind != IXOS_MSG_OWNED || m2.value == 0ULL) {
            gpu_scrub_bytes(shard_slab, IXOS_IXCC_SLAB_BYTES);
            (void)ixos_slab_free(shard_slab);
            gpu_release_msg(&m2);
            worker_err = 1;
            continue;
        }

        void *done_slab = (void *)(uintptr_t)(m2.value & ~(IXOS_IXCC_SLAB_BYTES - 1ULL));
        const uint32_t *shard_u32 = (const uint32_t *)shard_slab;
        const struct ixos_gpu_worker_done *done = (const struct ixos_gpu_worker_done *)done_slab;

        if (done->status != 0U) {
            worker_err = 1;
        } else {
            for (uint32_t widx = 0U; widx < IXOS_GPU_WORKER_DIRTY_WORDS; widx++) {
                uint64_t mask = done->dirty_bits[widx];
                if (mask == 0ULL) continue;
                uint32_t base = widx * 64U;
                for (uint32_t bit = 0U; bit < 64U; bit++) {
                    if (((mask >> bit) & 1ULL) != 0ULL) {
                        uint32_t idx = base + bit;
                        if (idx < rw_u32_len) {
                            rw_dst[idx] = shard_u32[idx];
                        }
                    }
                }
            }
        }

        gpu_scrub_bytes(shard_slab, IXOS_IXCC_SLAB_BYTES);
        (void)ixos_slab_free(shard_slab);
        gpu_scrub_bytes(done_slab, sizeof(struct ixos_gpu_worker_done));
        (void)ixos_slab_free(done_slab);
    }

    if (worker_err) return -1;

    /* Finish any remaining workgroups locally if fewer than `nworkers` spawned. */
    if (cur_wg < num_wgs) {
        if (!gpu_exec_workgroup_range(&ps->dec, cur_wg, num_wgs, grid_x, push,
                                      bound_ro, bound_rw, bound_len,
                                      0, rw_slot, 0)) {
            return -1;
        }
    }
    return 1;

fail_drop_arenas:
    for (uint32_t bi = 0U; bi < MAX_DISPATCH_BINDS; bi++) {
        if (((frozen_bind_mask >> bi) & 1U) != 0U) {
            (void)ixos_drop_arena(frozen_aids[bi]);
        }
    }
    return 0;
}

/* ===================== Hardware Probing on Startup ===================== */

static int gpu_probe_device(struct gpu_driver_state *st) {
    int64_t rc = ixos_io(IXOS_IO_GPU_INFO, 0ULL, &st->dev_info, sizeof(st->dev_info));
    if (rc < 0) return 0;

    st->dev_info.driver_name[sizeof(st->dev_info.driver_name) - 1U] = '\0';

    if (st->dev_info.has_drm_fd != 0ULL) {
        uint64_t val = 0ULL;
        if (ixos_io(IXOS_IO_GPU_DRM_GET_CAP, IXOS_DRM_CAP_DUMB_BUFFER,
                    &val, sizeof(val)) >= 0 && val != 0ULL) {
            st->dev_info.caps_mask |= IXOS_GPU_CAP_DRM_DUMB;
        }
        val = 0ULL;
        if (ixos_io(IXOS_IO_GPU_DRM_GET_CAP, IXOS_DRM_CAP_PRIME,
                    &val, sizeof(val)) >= 0 && val != 0ULL) {
            st->dev_info.caps_mask |= IXOS_GPU_CAP_DRM_PRIME;
        }
        val = 0ULL;
        if (ixos_io(IXOS_IO_GPU_DRM_GET_CAP, IXOS_DRM_CAP_SYNCOBJ,
                    &val, sizeof(val)) >= 0 && val != 0ULL) {
            st->dev_info.caps_mask |= IXOS_GPU_CAP_DRM_SYNCOBJ;
        }
        val = 0ULL;
        if (ixos_io(IXOS_IO_GPU_DRM_GET_CAP, IXOS_DRM_CAP_SYNCOBJ_TIMELINE,
                    &val, sizeof(val)) >= 0 && val != 0ULL) {
            st->dev_info.caps_mask |= IXOS_GPU_CAP_DRM_TIMELINE;
        }
    }

    if (st->dev_info.backend_kind == IXOS_GPU_BACKEND_NONE) {
        st->dev_info.backend_kind = IXOS_GPU_BACKEND_SW;
        ixos_fs_copy_cstr(st->dev_info.driver_name,
                          sizeof(st->dev_info.driver_name), "ixos-sw-simt");
        st->dev_info.caps_mask |= IXOS_GPU_CAP_COMPUTE_SW;
    } else if (st->dev_info.backend_kind == IXOS_GPU_BACKEND_SW) {
        st->dev_info.caps_mask |= IXOS_GPU_CAP_COMPUTE_SW;
        if (st->dev_info.driver_name[0] == '\0') {
            ixos_fs_copy_cstr(st->dev_info.driver_name,
                              sizeof(st->dev_info.driver_name), "ixos-sw-simt");
        }
    } else {
        st->dev_info.caps_mask |= IXOS_GPU_CAP_COMPUTE_SW;
        if (st->dev_info.driver_name[0] == '\0') {
            ixos_fs_copy_cstr(st->dev_info.driver_name,
                              sizeof(st->dev_info.driver_name), "ixos-drm");
        }
    }

    /* Stage 3: advertise multi-core parallel SIMT & 64 KiB zero-copy bulk DMA. */
    st->dev_info.caps_mask |= IXOS_GPU_CAP_MULTI_CORE | IXOS_GPU_CAP_BULK_DMA;

    if (st->dev_info.max_vram_bytes == 0ULL) {
        st->dev_info.max_vram_bytes = GPU_DEFAULT_MAX_VRAM;
    }
    if (st->dev_info.max_vram_bytes > GPU_MAX_TAGGED_U64) {
        st->dev_info.max_vram_bytes = GPU_MAX_TAGGED_U64;
    }
    if (st->dev_info.max_workgroup_size == 0ULL) {
        st->dev_info.max_workgroup_size = IXGP_MAX_WG_SIZE_X;
    }
    return 1;
}

/* ===================== Main Driver Entrypoint ===================== */

void gpu_driver_main(void *region_base, uint64_t root_req_cid,
                     uint64_t root_resp_cid, uint64_t account) {
    (void)region_base;

    struct gpu_driver_state *st = (struct gpu_driver_state *)ixos_slab_alloc(4);
    if (!st) ixos_exit(1);
    gpu_scrub_bytes(st, sizeof(*st));

    if (!gpu_probe_device(st)) {
        gpu_scrub_bytes(st, sizeof(*st));
        (void)ixos_slab_free(st);
        ixos_exit(1);
    }

    st->account         = account;
    st->next_buf_id     = 1ULL;
    st->next_prog_id    = 1ULL;
    st->next_fence_id   = 1ULL;
    st->fence_cursor    = 0ULL;
    st->next_dma_job_id = 1ULL;
    st->simt_workers    = 1U;

    st->ctxs[0].active        = 1U;
    st->ctxs[0].is_root       = 1U;
    st->ctxs[0].parent_ctx    = -1;
    st->ctxs[0].has_dma_chans = 0U;
    st->ctxs[0].dma_in_cid    = 0ULL;
    st->ctxs[0].dma_out_cid   = 0ULL;
    st->ctxs[0].req_cid       = root_req_cid;
    st->ctxs[0].resp_cid      = root_resp_cid;
    st->ctxs[0].quota_bytes   = st->dev_info.max_vram_bytes;
    st->ctxs[0].used_bytes    = 0ULL;
    st->ctxs[0].flags         = IXOS_GPU_CTX_COMPUTE | IXOS_GPU_CTX_ALLOC | IXOS_GPU_CTX_MINT;

    int running = 1;
    while (running) {
        uint64_t watch[MAX_GPU_CTXS];
        uint64_t nwatch = 0ULL;
        for (uint32_t i = 0; i < MAX_GPU_CTXS; i++) {
            if (st->ctxs[i].active) watch[nwatch++] = st->ctxs[i].req_cid;
        }
        if (nwatch == 0ULL) break;

        uint64_t ready_cid = 0ULL;
        struct ixos_msg m;
        m.kind = IXOS_MSG_INLINE_WORD; m.value = 0ULL; m.handle = 0ULL;
        int64_t rrc = ixos_ipc_recv_any(watch, nwatch, 4ULL, &ready_cid, &m);
        if (rrc == -104LL) {
            int dead_idx = gpu_find_ctx_by_req(st, ready_cid);
            if (dead_idx >= 0) {
                gpu_cleanup_ctx(st, (uint32_t)dead_idx);
            }
            continue;
        }
        if (rrc == -11LL) {
            ixos_yield();
            continue;
        }
        if (rrc != 0LL) break;

        int ctx_idx = gpu_find_ctx_by_req(st, ready_cid);
        if (ctx_idx < 0) {
            gpu_release_msg(&m);
            continue;
        }
        struct gpu_ctx *ctx = &st->ctxs[ctx_idx];

        if ((m.kind != IXOS_MSG_OWNED && m.kind != IXOS_MSG_FROZEN) || m.value == 0ULL) {
            gpu_release_msg(&m);
            gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
            continue;
        }

        struct ixos_gpu_req_view req;
        if (ixos_gpu_decode_req(0, m.value, &req) != 0) {
            gpu_release_msg(&m);
            gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
            continue;
        }

        /* Requests without an inline ByteArray payload release their incoming slab/arena immediately. */
        if (req.tag != IXOS_GPU_REQ_WRITE_BUF && req.tag != IXOS_GPU_REQ_CREATE_PROGRAM) {
            gpu_release_msg(&m);
        }

        if (req.tag == IXOS_GPU_REQ_GET_INFO) {
            uint64_t max_mem  = ctx->is_root ? st->dev_info.max_vram_bytes : ctx->quota_bytes;
            uint64_t used_mem = ctx->is_root ? st->total_used_bytes        : ctx->used_bytes;
            gpu_send_info(ctx->resp_cid, st->dev_info.backend_kind,
                          max_mem, used_mem, st->dev_info.caps_mask,
                          st->dev_info.driver_name);
        } else if (req.tag == IXOS_GPU_REQ_ALLOC_BUF) {
            if ((ctx->flags & IXOS_GPU_CTX_ALLOC) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else if (req.size_bytes == 0ULL || req.flags > IXOS_GPU_BUF_RO) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
            } else if (req.size_bytes > (ctx->quota_bytes - ctx->used_bytes) ||
                       req.size_bytes > (st->dev_info.max_vram_bytes - st->total_used_bytes) ||
                       req.size_bytes > IXOS_IXCC_SLAB_BYTES ||
                       st->next_buf_id >= GPU_MAX_TAGGED_U64) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
            } else {
                int slot = gpu_alloc_buf_slot(st);
                if (slot < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                } else {
                    void *bslab = ixos_slab_alloc(4);
                    if (!bslab) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                    } else {
                        gpu_scrub_bytes(bslab, req.size_bytes);
                        uint64_t bid = st->next_buf_id++;
                        st->bufs[slot].in_use     = 1U;
                        st->bufs[slot].owner_ctx  = (uint32_t)ctx_idx;
                        st->bufs[slot].id         = bid;
                        st->bufs[slot].size_bytes = req.size_bytes;
                        st->bufs[slot].flags      = req.flags;
                        st->bufs[slot].slab_ptr   = bslab;
                        ctx->used_bytes          += req.size_bytes;
                        st->total_used_bytes     += req.size_bytes;
                        gpu_send_handle(ctx->resp_cid, bid);
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_FREE_BUF) {
            if ((ctx->flags & IXOS_GPU_CTX_ALLOC) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else {
                int bi = gpu_find_buf_by_id(st, req.handle);
                if (bi < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
                } else if (st->bufs[bi].owner_ctx != (uint32_t)ctx_idx) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else {
                    gpu_free_buf_slot(st, (uint32_t)bi);
                    gpu_send_unit(ctx->resp_cid, 0ULL);
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_WRITE_BUF) {
            if ((ctx->flags & IXOS_GPU_CTX_ALLOC) == 0ULL) {
                gpu_release_msg(&m);
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else {
                int bi = gpu_find_buf_by_id(st, req.handle);
                if (bi < 0) {
                    gpu_release_msg(&m);
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
                } else if (st->bufs[bi].owner_ctx != (uint32_t)ctx_idx) {
                    gpu_release_msg(&m);
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else {
                    struct gpu_buf *buf = &st->bufs[bi];
                    uint64_t data_len = req.data.len;
                    if (req.offset > buf->size_bytes ||
                        data_len > (buf->size_bytes - req.offset)) {
                        gpu_release_msg(&m);
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                    } else {
                        if (data_len > 0ULL) {
                            ixos_ixcc_bytes_copy_out(&req.data,
                                                     (uint8_t *)buf->slab_ptr + req.offset,
                                                     data_len);
                        }
                        gpu_release_msg(&m);
                        gpu_send_unit(ctx->resp_cid, data_len);
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_READ_BUF) {
            if ((ctx->flags & IXOS_GPU_CTX_ALLOC) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else {
                int bi = gpu_find_buf_by_id(st, req.handle);
                if (bi < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
                } else if (st->bufs[bi].owner_ctx != (uint32_t)ctx_idx) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else {
                    struct gpu_buf *buf = &st->bufs[bi];
                    uint64_t read_len = req.size_bytes;
                    if (read_len > IXOS_GPU_MAX_DATA ||
                        req.offset > buf->size_bytes ||
                        read_len > (buf->size_bytes - req.offset)) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                    } else {
                        gpu_send_bytes(ctx->resp_cid,
                                       (const uint8_t *)buf->slab_ptr + req.offset,
                                       read_len);
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_CREATE_PROGRAM) {
            if ((ctx->flags & IXOS_GPU_CTX_COMPUTE) == 0ULL) {
                gpu_release_msg(&m);
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else if (req.data.len > (uint64_t)IXOS_GPU_WORKER_MAX_PROG_BYTES ||
                       !gpu_validate_and_decode_ixgp_src(&req.data, 0, 0ULL, 0)) {
                gpu_release_msg(&m);
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
            } else if (st->next_prog_id >= GPU_MAX_TAGGED_U64) {
                gpu_release_msg(&m);
                gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
            } else {
                int slot = gpu_alloc_prog_slot(st);
                if (slot < 0) {
                    gpu_release_msg(&m);
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                } else {
                    struct gpu_prog_slab *ps = (struct gpu_prog_slab *)ixos_slab_alloc(4);
                    if (!ps) {
                        gpu_release_msg(&m);
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                    } else {
                        gpu_scrub_bytes(ps, sizeof(*ps));
                        if (!gpu_validate_and_decode_ixgp_src(&req.data, 0, 0ULL, &ps->dec)) {
                            gpu_scrub_bytes(ps, sizeof(*ps));
                            (void)ixos_slab_free(ps);
                            gpu_release_msg(&m);
                            gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                        } else {
                            ps->raw_len = (uint32_t)req.data.len;
                            ixos_ixcc_bytes_copy_out(&req.data, ps->raw_bytes, req.data.len);
                            gpu_release_msg(&m);
                            uint64_t pid = st->next_prog_id++;
                            st->progs[slot].in_use    = 1U;
                            st->progs[slot].owner_ctx = (uint32_t)ctx_idx;
                            st->progs[slot].id        = pid;
                            st->progs[slot].slab_ptr  = ps;
                            gpu_send_handle(ctx->resp_cid, pid);
                        }
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_DESTROY_PROGRAM) {
            if ((ctx->flags & IXOS_GPU_CTX_COMPUTE) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else {
                int pi = gpu_find_prog_by_id(st, req.handle);
                if (pi < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
                } else if (st->progs[pi].owner_ctx != (uint32_t)ctx_idx) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else {
                    gpu_free_prog_slot(st, (uint32_t)pi);
                    gpu_send_unit(ctx->resp_cid, 0ULL);
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_DISPATCH) {
            if ((ctx->flags & IXOS_GPU_CTX_COMPUTE) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else {
                int pi = gpu_find_prog_by_id(st, req.handle);
                if (pi < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
                } else if (st->progs[pi].owner_ctx != (uint32_t)ctx_idx) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else {
                    const struct gpu_prog_slab *ps = st->progs[pi].slab_ptr;
                    if (!ps || req.grid_x == 0ULL || req.grid_x > MAX_DISPATCH_GRID_X ||
                        ps->dec.num_bindings > MAX_DISPATCH_BINDS) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                    } else if (st->next_fence_id >= GPU_MAX_TAGGED_U64) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                    } else {
                        const uint32_t *bound_ro[MAX_DISPATCH_BINDS];
                        uint32_t       *bound_rw[MAX_DISPATCH_BINDS];
                        uint32_t        bound_len[MAX_DISPATCH_BINDS];
                        uint32_t        buf_sizes[MAX_DISPATCH_BINDS];
                        for (uint32_t i = 0U; i < MAX_DISPATCH_BINDS; i++) {
                            bound_ro[i]  = 0;
                            bound_rw[i]  = 0;
                            bound_len[i] = 0U;
                            buf_sizes[i] = 0U;
                        }
                        uint64_t bind_err = 0ULL;
                        uint32_t rw_count = 0U;
                        uint32_t rw_slot  = 0xFFFFFFFFU;
                        for (uint32_t bi = 0U; bi < (uint32_t)ps->dec.num_bindings; bi++) {
                            int bslot = gpu_find_buf_by_id(st, req.bufs[bi]);
                            if (bslot < 0) {
                                bind_err = IXOS_GPU_ENOENT;
                                break;
                            }
                            struct gpu_buf *buf = &st->bufs[bslot];
                            if (buf->owner_ctx != (uint32_t)ctx_idx) {
                                bind_err = IXOS_GPU_EACCES;
                                break;
                            }
                            if (((ps->dec.binding_rw_mask >> bi) & 1U) != 0U) {
                                if (buf->flags == IXOS_GPU_BUF_RO) {
                                    bind_err = IXOS_GPU_EACCES;
                                    break;
                                }
                                rw_count++;
                                rw_slot = bi;
                                bound_rw[bi] = (uint32_t *)buf->slab_ptr;
                            }
                            bound_ro[bi]  = (const uint32_t *)buf->slab_ptr;
                            bound_len[bi] = (uint32_t)(buf->size_bytes / 4ULL);
                            buf_sizes[bi] = (uint32_t)buf->size_bytes;
                        }
                        if (bind_err != 0ULL) {
                            gpu_send_err(ctx->resp_cid, bind_err);
                        } else {
                            uint32_t push[IXGP_MAX_PUSH_CONSTS];
                            for (uint32_t i = 0U; i < IXGP_MAX_PUSH_CONSTS; i++) push[i] = 0U;
                            push[0] = (uint32_t)(req.push[0] & 0xFFFFFFFFULL);
                            push[1] = (uint32_t)(req.push[1] & 0xFFFFFFFFULL);

                            uint32_t grid_x  = (uint32_t)req.grid_x;
                            uint32_t wg_x    = (uint32_t)ps->dec.wg_size_x;
                            uint32_t num_wgs = (grid_x + wg_x - 1U) / wg_x;

                            int exec_ok = 0;
                            int tried_par = 0;
                            if (st->simt_workers > 1U && num_wgs >= 2U &&
                                rw_count == 1U && rw_slot < MAX_DISPATCH_BINDS &&
                                ixos_lookup_entry(IXOS_GPU_SIMT_WORKER_ENTRY) >= 0LL) {
                                int prc = gpu_dispatch_parallel(st, ps, grid_x, num_wgs, rw_slot,
                                                                push, bound_ro, bound_rw,
                                                                bound_len, buf_sizes);
                                if (prc == 1) {
                                    exec_ok   = 1;
                                    tried_par = 1;
                                } else if (prc < 0) {
                                    exec_ok   = 0;
                                    tried_par = 1;
                                }
                            }
                            if (!tried_par) {
                                exec_ok = gpu_exec_workgroup_range(&ps->dec, 0U, num_wgs, grid_x,
                                                                   push, bound_ro, bound_rw,
                                                                   bound_len, 0, rw_slot, 0);
                            }

                            if (!exec_ok) {
                                gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                            } else {
                                uint64_t fid = st->next_fence_id++;
                                gpu_record_fence(st, (uint32_t)ctx_idx, fid);
                                gpu_send_handle(ctx->resp_cid, fid);
                            }
                        }
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_WAIT_FENCE) {
            if ((ctx->flags & IXOS_GPU_CTX_COMPUTE) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else if (!gpu_has_signaled_fence(st, (uint32_t)ctx_idx, req.handle)) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
            } else {
                gpu_send_unit(ctx->resp_cid, 1ULL);
            }
        } else if (req.tag == IXOS_GPU_REQ_MINT_SUBCTX) {
            if ((ctx->flags & IXOS_GPU_CTX_MINT) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else if ((req.flags & ~ctx->flags) != 0ULL ||
                       req.size_bytes == 0ULL ||
                       ctx->used_bytes > ctx->quota_bytes ||
                       req.size_bytes > (ctx->quota_bytes - ctx->used_bytes)) {
                /* Monotonic attenuation: never amplify flags or quota beyond parent. */
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else {
                int slot = gpu_alloc_ctx_slot(st);
                if (slot < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                } else {
                    int64_t sub_req  = ixos_open_chan_peer(ctx->req_cid, 0ULL,
                                                           IXOS_GPU_REQ_TYPE, 4ULL);
                    int64_t sub_resp = ixos_open_chan_peer(ctx->req_cid, 1ULL,
                                                           IXOS_GPU_RESP_TYPE, 4ULL);
                    if (sub_req < 0 || sub_resp < 0) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                    } else {
                        /* Deduct minted quota from parent so parent + children cannot amplify VRAM. */
                        ctx->quota_bytes            -= req.size_bytes;
                        st->ctxs[slot].active        = 1U;
                        st->ctxs[slot].is_root       = 0U;
                        st->ctxs[slot].parent_ctx    = ctx_idx;
                        st->ctxs[slot].has_dma_chans = 0U;
                        st->ctxs[slot].dma_in_cid    = 0ULL;
                        st->ctxs[slot].dma_out_cid   = 0ULL;
                        st->ctxs[slot].req_cid       = (uint64_t)sub_req;
                        st->ctxs[slot].resp_cid      = (uint64_t)sub_resp;
                        st->ctxs[slot].quota_bytes   = req.size_bytes;
                        st->ctxs[slot].used_bytes    = 0ULL;
                        st->ctxs[slot].flags         = req.flags;
                        gpu_send_subctx(ctx->resp_cid, (uint64_t)sub_req, (uint64_t)sub_resp);
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_COPY_BUF) {
            if ((ctx->flags & IXOS_GPU_CTX_ALLOC) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else {
                int src_bi = gpu_find_buf_by_id(st, req.handle);
                int dst_bi = gpu_find_buf_by_id(st, req.dst_buf_id);
                if (src_bi < 0 || dst_bi < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
                } else if (st->bufs[src_bi].owner_ctx != (uint32_t)ctx_idx ||
                           st->bufs[dst_bi].owner_ctx != (uint32_t)ctx_idx) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else if ((st->bufs[dst_bi].flags & IXOS_GPU_BUF_RO) != 0ULL) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else {
                    struct gpu_buf *src = &st->bufs[src_bi];
                    struct gpu_buf *dst = &st->bufs[dst_bi];
                    uint64_t len = req.size_bytes;
                    if (req.offset > src->size_bytes ||
                        len > (src->size_bytes - req.offset) ||
                        req.dst_offset > dst->size_bytes ||
                        len > (dst->size_bytes - req.dst_offset)) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                    } else {
                        const volatile uint8_t *sptr =
                            (const volatile uint8_t *)((const uint8_t *)src->slab_ptr + req.offset);
                        volatile uint8_t *dptr =
                            (volatile uint8_t *)((uint8_t *)dst->slab_ptr + req.dst_offset);
                        if (len > 0ULL && sptr != dptr) {
                            if (src_bi == dst_bi && req.dst_offset > req.offset &&
                                (req.dst_offset - req.offset) < len) {
                                /* Overlap-safe backward copy when dst > src within same buffer. */
                                for (uint64_t i = len; i > 0ULL; i--) {
                                    dptr[i - 1ULL] = sptr[i - 1ULL];
                                }
                            } else {
                                for (uint64_t i = 0ULL; i < len; i++) {
                                    dptr[i] = sptr[i];
                                }
                            }
                        }
                        gpu_send_unit(ctx->resp_cid, len);
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_FILL_BUF) {
            if ((ctx->flags & IXOS_GPU_CTX_ALLOC) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else {
                int bi = gpu_find_buf_by_id(st, req.handle);
                if (bi < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
                } else if (st->bufs[bi].owner_ctx != (uint32_t)ctx_idx) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else if ((st->bufs[bi].flags & IXOS_GPU_BUF_RO) != 0ULL) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else {
                    struct gpu_buf *buf = &st->bufs[bi];
                    uint64_t off = req.offset;
                    uint64_t len = req.size_bytes;
                    if ((off & 3ULL) != 0ULL || (len & 3ULL) != 0ULL ||
                        off > buf->size_bytes || len > (buf->size_bytes - off)) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                    } else {
                        uint32_t word32 = (uint32_t)(req.fill_word32 & 0xFFFFFFFFULL);
                        uint64_t nwords = len / 4ULL;
                        volatile uint32_t *d32 =
                            (volatile uint32_t *)((uint8_t *)buf->slab_ptr + off);
                        for (uint64_t i = 0ULL; i < nwords; i++) {
                            d32[i] = word32;
                        }
                        gpu_send_unit(ctx->resp_cid, len);
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_DMA_OPEN) {
            if ((ctx->flags & IXOS_GPU_CTX_ALLOC) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else if (ctx->has_dma_chans) {
                gpu_send_subctx(ctx->resp_cid, ctx->dma_in_cid, ctx->dma_out_cid);
            } else {
                int64_t dma_in  = ixos_open_chan_peer(ctx->req_cid, 0ULL,
                                                      IXOS_GPU_DMA_SLAB_TYPE, 4ULL);
                int64_t dma_out = ixos_open_chan_peer(ctx->req_cid, 1ULL,
                                                      IXOS_GPU_DMA_SLAB_TYPE, 4ULL);
                if (dma_in < 0 || dma_out < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                } else {
                    ctx->has_dma_chans = 1U;
                    ctx->dma_in_cid    = (uint64_t)dma_in;
                    ctx->dma_out_cid   = (uint64_t)dma_out;
                    gpu_send_subctx(ctx->resp_cid, ctx->dma_in_cid, ctx->dma_out_cid);
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_DMA_UPLOAD) {
            if ((ctx->flags & IXOS_GPU_CTX_ALLOC) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else if (!ctx->has_dma_chans) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
            } else {
                int bi = gpu_find_buf_by_id(st, req.handle);
                if (bi < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
                } else if (st->bufs[bi].owner_ctx != (uint32_t)ctx_idx) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else {
                    struct gpu_buf *buf = &st->bufs[bi];
                    uint64_t off = req.offset;
                    uint64_t len = req.size_bytes;
                    if (off > buf->size_bytes || len > (buf->size_bytes - off)) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                    } else {
                        struct ixos_msg dm;
                        dm.kind = IXOS_MSG_INLINE_WORD; dm.value = 0ULL; dm.handle = 0ULL;
                        int64_t drc = gpu_ipc_recv_bounded(ctx->dma_in_cid, 4ULL, &dm);
                        if (drc == -11LL) {
                            gpu_send_err(ctx->resp_cid, IXOS_GPU_EAGAIN);
                        } else if (drc != 0LL || dm.kind != IXOS_MSG_OWNED || dm.value == 0ULL) {
                            gpu_release_msg(&dm);
                            gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                        } else {
                            void *in_slab =
                                (void *)(uintptr_t)(dm.value & ~(IXOS_IXCC_SLAB_BYTES - 1ULL));
                            uint64_t job_id = st->next_dma_job_id++;
                            if (ixos_io(IXOS_IO_GPU_PIN_SLAB, job_id, in_slab, 0ULL) != 0LL) {
                                gpu_scrub_bytes(in_slab, IXOS_IXCC_SLAB_BYTES);
                                (void)ixos_slab_free(in_slab);
                                gpu_send_err(ctx->resp_cid, IXOS_GPU_EPERM);
                            } else if (ixos_io(IXOS_IO_GPU_UNPIN_SLAB, job_id,
                                               in_slab, 0ULL) != 0LL) {
                                gpu_send_err(ctx->resp_cid, IXOS_GPU_EPERM);
                            } else {
                                if (off == 0ULL && len == buf->size_bytes) {
                                    /* True zero-copy 64 KiB OWNED slab swap. */
                                    void *old_slab = buf->slab_ptr;
                                    buf->slab_ptr  = in_slab;
                                    if (buf->size_bytes < IXOS_IXCC_SLAB_BYTES) {
                                        gpu_scrub_bytes((uint8_t *)in_slab + buf->size_bytes,
                                                        IXOS_IXCC_SLAB_BYTES - buf->size_bytes);
                                    }
                                    if (old_slab) {
                                        gpu_scrub_bytes(old_slab, buf->size_bytes);
                                        (void)ixos_slab_free(old_slab);
                                    }
                                } else {
                                    if (len > 0ULL) {
                                        gpu_copy_bytes((uint8_t *)buf->slab_ptr + off,
                                                       in_slab, len);
                                    }
                                    gpu_scrub_bytes(in_slab, IXOS_IXCC_SLAB_BYTES);
                                    (void)ixos_slab_free(in_slab);
                                }
                                gpu_send_unit(ctx->resp_cid, len);
                            }
                        }
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_DMA_DOWNLOAD) {
            if ((ctx->flags & IXOS_GPU_CTX_ALLOC) == 0ULL) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else if (!ctx->has_dma_chans) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
            } else {
                int bi = gpu_find_buf_by_id(st, req.handle);
                if (bi < 0) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOENT);
                } else if (st->bufs[bi].owner_ctx != (uint32_t)ctx_idx) {
                    gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
                } else {
                    struct gpu_buf *buf = &st->bufs[bi];
                    uint64_t off = req.offset;
                    uint64_t len = req.size_bytes;
                    if (off > buf->size_bytes || len > (buf->size_bytes - off)) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                    } else {
                        void *out_slab = ixos_slab_alloc(4ULL);
                        if (!out_slab) {
                            gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                        } else {
                            if (len > 0ULL) {
                                gpu_copy_bytes(out_slab,
                                               (const uint8_t *)buf->slab_ptr + off, len);
                            }
                            if (len < IXOS_IXCC_SLAB_BYTES) {
                                gpu_scrub_bytes((uint8_t *)out_slab + len,
                                                IXOS_IXCC_SLAB_BYTES - len);
                            }
                            uint64_t job_id = st->next_dma_job_id++;
                            if (ixos_io(IXOS_IO_GPU_PIN_SLAB, job_id, out_slab, 0ULL) != 0LL) {
                                gpu_scrub_bytes(out_slab, IXOS_IXCC_SLAB_BYTES);
                                (void)ixos_slab_free(out_slab);
                                gpu_send_err(ctx->resp_cid, IXOS_GPU_EPERM);
                            } else if (ixos_io(IXOS_IO_GPU_UNPIN_SLAB, job_id,
                                               out_slab, 0ULL) != 0LL) {
                                gpu_send_err(ctx->resp_cid, IXOS_GPU_EPERM);
                            } else {
                                int64_t src = gpu_ipc_send_bounded(ctx->dma_out_cid,
                                                                   IXOS_MSG_OWNED,
                                                                   (uint64_t)(uintptr_t)out_slab,
                                                                   0ULL,
                                                                   IXOS_GPU_DMA_SLAB_TYPE);
                                if (src != 0LL) {
                                    gpu_scrub_bytes(out_slab, IXOS_IXCC_SLAB_BYTES);
                                    (void)ixos_slab_free(out_slab);
                                    gpu_send_err(ctx->resp_cid,
                                                 (src == -11LL) ? IXOS_GPU_EAGAIN : IXOS_GPU_EPERM);
                                } else {
                                    gpu_send_unit(ctx->resp_cid, len);
                                }
                            }
                        }
                    }
                }
            }
        } else if (req.tag == IXOS_GPU_REQ_SET_WORKERS) {
            if (!ctx->is_root) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else if (req.handle < 1ULL || req.handle > (uint64_t)MAX_SIMT_WORKERS) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
            } else {
                st->simt_workers = (uint32_t)req.handle;
                gpu_send_unit(ctx->resp_cid, req.handle);
            }
        } else if (req.tag == IXOS_GPU_REQ_QUIT) {
            if (!ctx->is_root) {
                gpu_send_err(ctx->resp_cid, IXOS_GPU_EACCES);
            } else {
                gpu_send_unit(ctx->resp_cid, 0ULL);
                running = 0;
            }
        } else {
            gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
        }

        gpu_release_msg(&m);
    }

    gpu_cleanup_all(st);
    gpu_scrub_bytes(st, sizeof(*st));
    (void)ixos_slab_free(st);
    ixos_exit(0);
}

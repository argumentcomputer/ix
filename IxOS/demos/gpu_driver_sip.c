/*
 * Stage 1 Isolated GPU Driver SIP (`gpu_driver_sip.c`)
 *
 * A zero-libc, zero-syscall, zero-global-mutable-state x86-64 SIP holding the Monitor's
 * unique `gpuHolder` `IoCap`. Speaks the canonical native `IxCC` heap ABI (`GpuReq` /
 * `GpuResp` pinned by 256-bit Ixon v5 type hashes in `ixos_gpu_abi.h`), serving both pure
 * Ix SIPs (`ix` -> `ixcc --ixos`) and freestanding C SIPs:
 *
 *   1. Hardware probing on startup via `IXOS_IO_GPU_INFO` + `IXOS_IO_GPU_DRM_GET_CAP`
 *      (fails closed with exit code 1 if unprivileged / without `gpuHolder`; falls back
 *      cleanly to `ixos-sw-simt` when no DRM render node is present);
 *   2. Multi-client multiplexing via `ixos_ipc_recv_any` across up to 16 isolated GPU
 *      contexts, with monotonic attenuated sub-context minting (`GpuReq.mintSubCtx` via
 *      `ixos_open_chan_peer`, zero `SipId` disclosure) and automatic resource scrubbing +
 *      reclamation on peer EOF (`-104`);
 *   3. Per-buffer 64 KiB private slabs with strict per-context ownership, quota accounting,
 *      buffer-level read-only (`IXOS_GPU_BUF_RO`) enforcement, overlap-safe device copy
 *      (`copyBuf`) & 32-bit LE fill (`fillBuf`), and mandatory zero-scrubbing prior to
 *      `ixos_slab_free`;
 *   4. Canonical `"IXGP"` v1 kernel bytecode validator & deterministic SIMT executor
 *      matching `IxOS.GpuIR.validateKernel` and `IxOS.GpuIR.execLane` bit-for-bit.
 */

#include "ixos_gpu_abi.h"

#define MAX_GPU_CTXS         16U
#define MAX_GPU_BUFS         32U
#define MAX_GPU_PROGS        16U
#define MAX_GPU_FENCES       128U
#define MAX_DISPATCH_GRID_X  65536ULL
#define MAX_DISPATCH_BINDS   4U
#define GPU_DEFAULT_MAX_VRAM 1048576ULL /* 1 MiB default VRAM quota */
#define GPU_MAX_TAGGED_U64   0x7FFFFFFFFFFFFFFFULL

struct gpu_ctx {
    uint64_t req_cid;
    uint64_t resp_cid;
    uint64_t quota_bytes;
    uint64_t used_bytes;
    uint64_t flags;
    uint32_t active;
    uint32_t is_root;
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

struct gpu_prog_slab {
    uint32_t              binding_rw_mask;
    uint16_t              wg_size_x;
    uint16_t              num_instrs;
    uint8_t               num_regs;
    uint8_t               num_bindings;
    uint8_t               num_push_consts;
    uint8_t               _pad;
    struct gpu_prog_instr instrs[IXGP_MAX_INSTRS];
};

_Static_assert(sizeof(struct gpu_prog_slab) <= IXOS_IXCC_SLAB_BYTES,
               "gpu_prog_slab must fit inside one 64 KiB slab");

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
    uint64_t                 total_used_bytes;
    uint64_t                 next_buf_id;
    uint64_t                 next_prog_id;
    uint64_t                 next_fence_id;
    uint64_t                 fence_cursor;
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
        for (uint64_t i = 0; i < n64; i++) {
            p64[i] = 0ULL;
        }
        offset = n64 * 8ULL;
    }
    volatile uint8_t *p8 = (volatile uint8_t *)ptr;
    for (uint64_t i = offset; i < len; i++) {
        p8[i] = 0U;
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

/* ===================== Native `IxCC` `GpuResp` Senders ===================== */

static int64_t gpu_send_frozen_slab(uint64_t resp_cid, void *slab) {
    int64_t aid = ixos_freeze_arena(slab, IXOS_GPU_RESP_TYPE);
    if (aid < 0) {
        (void)ixos_slab_free(slab);
        return aid;
    }
    int64_t rc = ixos_ipc_send_blocking(resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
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
    st->ctxs[ctx_idx].active      = 0U;
    st->ctxs[ctx_idx].is_root     = 0U;
    st->ctxs[ctx_idx].req_cid     = 0ULL;
    st->ctxs[ctx_idx].resp_cid    = 0ULL;
    st->ctxs[ctx_idx].quota_bytes = 0ULL;
    st->ctxs[ctx_idx].used_bytes  = 0ULL;
    st->ctxs[ctx_idx].flags       = 0ULL;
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

/* ===================== "IXGP" v1 Validator & SIMT Executor ===================== */

static uint16_t gpu_read_u16_le(const struct ixos_ixcc_bytes_ref *br, uint64_t off) {
    uint16_t b0 = (uint16_t)ixos_ixcc_byte_at(br, off);
    uint16_t b1 = (uint16_t)ixos_ixcc_byte_at(br, off + 1ULL);
    return (uint16_t)(b0 | (uint16_t)(b1 << 8));
}

static uint32_t gpu_read_u32_le(const struct ixos_ixcc_bytes_ref *br, uint64_t off) {
    uint32_t b0 = (uint32_t)ixos_ixcc_byte_at(br, off);
    uint32_t b1 = (uint32_t)ixos_ixcc_byte_at(br, off + 1ULL);
    uint32_t b2 = (uint32_t)ixos_ixcc_byte_at(br, off + 2ULL);
    uint32_t b3 = (uint32_t)ixos_ixcc_byte_at(br, off + 3ULL);
    return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
}

/*
 * Validates an `"IXGP"` v1 bytecode stream strictly matching `IxOS.GpuIR.decodeKernel`
 * and `IxOS.GpuIR.validateKernel` bit-for-bit.
 * If `out_prog != NULL`, writes the decoded header & instructions into `*out_prog`.
 * Returns 1 if valid, 0 on any violation.
 */
static int gpu_validate_and_decode_ixgp(const struct ixos_ixcc_bytes_ref *br,
                                        struct gpu_prog_slab *out_prog) {
    if (!br || br->len < (uint64_t)IXGP_HEADER_SIZE) return 0;

    uint32_t magic           = gpu_read_u32_le(br, 0ULL);
    uint8_t  version         = ixos_ixcc_byte_at(br, 4ULL);
    uint8_t  num_regs        = ixos_ixcc_byte_at(br, 5ULL);
    uint8_t  num_bindings    = ixos_ixcc_byte_at(br, 6ULL);
    uint8_t  num_push_consts = ixos_ixcc_byte_at(br, 7ULL);
    uint16_t wg_size_x       = gpu_read_u16_le(br, 8ULL);
    uint16_t num_instrs      = gpu_read_u16_le(br, 10ULL);
    uint32_t binding_rw_mask = gpu_read_u32_le(br, 12ULL);

    if (magic != IXGP_MAGIC) return 0;
    if (version != (uint8_t)IXGP_VERSION) return 0;
    if (num_regs < 1U || num_regs > (uint8_t)IXGP_MAX_REGS) return 0;
    if (num_bindings < 1U || num_bindings > (uint8_t)IXGP_MAX_BINDINGS) return 0;
    if (num_push_consts > (uint8_t)IXGP_MAX_PUSH_CONSTS) return 0;
    if (wg_size_x < 1U || wg_size_x > (uint16_t)IXGP_MAX_WG_SIZE_X) return 0;
    if (num_instrs > (uint16_t)IXGP_MAX_INSTRS) return 0;

    uint64_t expected_len = (uint64_t)IXGP_HEADER_SIZE +
                            (uint64_t)IXGP_INSTR_SIZE * (uint64_t)num_instrs;
    if (br->len != expected_len) return 0;

    if (num_bindings >= 32U || (binding_rw_mask >> num_bindings) != 0U) return 0;

    for (uint32_t i = 0; i < (uint32_t)num_instrs; i++) {
        uint64_t off = (uint64_t)IXGP_HEADER_SIZE + (uint64_t)IXGP_INSTR_SIZE * (uint64_t)i;
        uint8_t  op  = ixos_ixcc_byte_at(br, off);
        uint8_t  dst = ixos_ixcc_byte_at(br, off + 1ULL);
        uint8_t  a   = ixos_ixcc_byte_at(br, off + 2ULL);
        uint8_t  b   = ixos_ixcc_byte_at(br, off + 3ULL);
        uint32_t imm = gpu_read_u32_le(br, off + 4ULL);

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
        } else if (op == IXGP_OP_STORE_U32) {
            /* dst = binding, a = idxReg, b = valReg; binding MUST be RW in mask! */
            if (imm != 0U || dst >= num_bindings || dst >= 32U ||
                ((binding_rw_mask >> dst) & 1U) == 0U ||
                a >= num_regs || b >= num_regs) {
                return 0;
            }
        } else if (op == IXGP_OP_GUARD_LT) {
            if (dst != 0U || imm != 0U || a >= num_regs || b >= num_regs) return 0;
        } else {
            return 0;
        }

        if (out_prog) {
            out_prog->instrs[i].op  = op;
            out_prog->instrs[i].dst = dst;
            out_prog->instrs[i].a   = a;
            out_prog->instrs[i].b   = b;
            out_prog->instrs[i].imm = imm;
        }
    }

    if (out_prog) {
        out_prog->binding_rw_mask = binding_rw_mask;
        out_prog->wg_size_x       = wg_size_x;
        out_prog->num_instrs      = num_instrs;
        out_prog->num_regs        = num_regs;
        out_prog->num_bindings    = num_bindings;
        out_prog->num_push_consts = num_push_consts;
        out_prog->_pad            = 0U;
    }
    return 1;
}

/*
 * Deterministic SIMT kernel execution matching `IxOS.GpuIR.execGrid` / `execLane` bit-for-bit.
 */
static void gpu_exec_grid(const struct gpu_prog_slab *prog, uint32_t grid_x,
                          uint32_t *const bound_u32[MAX_DISPATCH_BINDS],
                          const uint32_t bound_len[MAX_DISPATCH_BINDS],
                          const uint32_t push[IXGP_MAX_PUSH_CONSTS]) {
    const uint32_t wg_x       = (uint32_t)prog->wg_size_x;
    const uint32_t num_regs   = (uint32_t)prog->num_regs;
    const uint32_t num_instrs = (uint32_t)prog->num_instrs;

    for (uint32_t gid_x = 0U; gid_x < grid_x; gid_x++) {
        uint32_t regs[IXGP_MAX_REGS];
        for (uint32_t r = 0U; r < num_regs; r++) regs[r] = 0U;

        const uint32_t lid_x = gid_x % wg_x;
        const uint32_t grp_x = gid_x / wg_x;

        for (uint32_t pc = 0U; pc < num_instrs; pc++) {
            const struct gpu_prog_instr *ins = &prog->instrs[pc];
            uint8_t op = ins->op;

            if (op == IXGP_OP_GUARD_LT) {
                if (!(regs[ins->a] < regs[ins->b])) {
                    break; /* halt lane immediately */
                }
            } else if (op == IXGP_OP_NOP) {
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
                if (idx < bound_len[bi]) {
                    regs[ins->dst] = bound_u32[bi][idx];
                } else {
                    regs[ins->dst] = 0U;
                }
            } else if (op == IXGP_OP_STORE_U32) {
                uint32_t idx = regs[ins->a];
                uint8_t  bi  = ins->dst;
                if (idx < bound_len[bi]) {
                    bound_u32[bi][idx] = regs[ins->b];
                }
            }
        }
    }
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
    (void)account;

    struct gpu_driver_state *st = (struct gpu_driver_state *)ixos_slab_alloc(4);
    if (!st) ixos_exit(1);
    gpu_scrub_bytes(st, sizeof(*st));

    if (!gpu_probe_device(st)) {
        gpu_scrub_bytes(st, sizeof(*st));
        (void)ixos_slab_free(st);
        ixos_exit(1);
    }

    st->next_buf_id   = 1ULL;
    st->next_prog_id  = 1ULL;
    st->next_fence_id = 1ULL;
    st->fence_cursor  = 0ULL;

    st->ctxs[0].active      = 1U;
    st->ctxs[0].is_root     = 1U;
    st->ctxs[0].req_cid     = root_req_cid;
    st->ctxs[0].resp_cid    = root_resp_cid;
    st->ctxs[0].quota_bytes = st->dev_info.max_vram_bytes;
    st->ctxs[0].used_bytes  = 0ULL;
    st->ctxs[0].flags       = IXOS_GPU_CTX_COMPUTE | IXOS_GPU_CTX_ALLOC | IXOS_GPU_CTX_MINT;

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
            } else if (!gpu_validate_and_decode_ixgp(&req.data, 0)) {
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
                        if (!gpu_validate_and_decode_ixgp(&req.data, ps)) {
                            gpu_scrub_bytes(ps, sizeof(*ps));
                            (void)ixos_slab_free(ps);
                            gpu_release_msg(&m);
                            gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                        } else {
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
                        ps->num_bindings > MAX_DISPATCH_BINDS) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_EINVAL);
                    } else if (st->next_fence_id >= GPU_MAX_TAGGED_U64) {
                        gpu_send_err(ctx->resp_cid, IXOS_GPU_ENOMEM);
                    } else {
                        uint32_t *bound_u32[MAX_DISPATCH_BINDS];
                        uint32_t  bound_len[MAX_DISPATCH_BINDS];
                        for (uint32_t i = 0; i < MAX_DISPATCH_BINDS; i++) {
                            bound_u32[i] = 0;
                            bound_len[i] = 0U;
                        }
                        uint64_t bind_err = 0ULL;
                        for (uint32_t bi = 0; bi < (uint32_t)ps->num_bindings; bi++) {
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
                            if (((ps->binding_rw_mask >> bi) & 1U) != 0U &&
                                buf->flags == IXOS_GPU_BUF_RO) {
                                bind_err = IXOS_GPU_EACCES;
                                break;
                            }
                            bound_u32[bi] = (uint32_t *)buf->slab_ptr;
                            bound_len[bi] = (uint32_t)(buf->size_bytes / 4ULL);
                        }
                        if (bind_err != 0ULL) {
                            gpu_send_err(ctx->resp_cid, bind_err);
                        } else {
                            uint32_t push[IXGP_MAX_PUSH_CONSTS];
                            for (uint32_t i = 0; i < IXGP_MAX_PUSH_CONSTS; i++) push[i] = 0U;
                            push[0] = (uint32_t)(req.push[0] & 0xFFFFFFFFULL);
                            push[1] = (uint32_t)(req.push[1] & 0xFFFFFFFFULL);
                            gpu_exec_grid(ps, (uint32_t)req.grid_x, bound_u32, bound_len, push);
                            uint64_t fid = st->next_fence_id++;
                            gpu_record_fence(st, (uint32_t)ctx_idx, fid);
                            gpu_send_handle(ctx->resp_cid, fid);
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
                        st->ctxs[slot].active      = 1U;
                        st->ctxs[slot].is_root     = 0U;
                        st->ctxs[slot].req_cid     = (uint64_t)sub_req;
                        st->ctxs[slot].resp_cid    = (uint64_t)sub_resp;
                        st->ctxs[slot].quota_bytes = req.size_bytes;
                        st->ctxs[slot].used_bytes  = 0ULL;
                        st->ctxs[slot].flags       = req.flags;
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

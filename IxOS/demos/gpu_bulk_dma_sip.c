/*
 * Stage 3 64 KiB Zero-Copy Bulk DMA & 4-Core Parallel SIMT Verification SIP (`gpu_bulk_dma_sip.c`)
 *
 * Freestanding, zero-libc, zero-syscall, zero-`.data`/`.bss` x86-64 `.ixsip` client SIP
 * paired via `spawn-gpu-bidir` with `gpu_driver_main` + `gpu_simt_worker_main`:
 *
 *   1. Verifies `IXOS_GPU_CAP_MULTI_CORE | IXOS_GPU_CAP_BULK_DMA` in `GET_INFO`, tests
 *      fail-closed `SET_WORKERS(0)` / `SET_WORKERS(5)` -> `EINVAL`, then enables 4 workers
 *      via `SET_WORKERS(4)` -> `okUnit(4)`.
 *   2. Opens dedicated zero-copy 64 KiB bulk DMA channels `(dma_in, dma_out)` via `DMA_OPEN`.
 *   3. Allocates 3 full 64 KiB (`65536B`, 16,384 `u32` words) buffers (`bufA RO`, `bufB RO`,
 *      `bufOut RW`) and 1 `1024B` (`256 u32` partial sums) buffer `bufPartial RW`.
 *   4. Uploads 16,384 `u32` elements (`A[i] = i + 1` and `B[i] = 2`) via 64 KiB `IXOS_MSG_OWNED`
 *      slab swaps (`DMA_UPLOAD` + Monitor `IXOS_IO_GPU_PIN_SLAB`/`UNPIN_SLAB`).
 *   5. Uploads `vecAdd` (`"IXGP"` v1) and `reduceSum` (`"IXGP"` v2: `ldsWords=64`, `wgSizeX=64`,
 *      `ldsLoadU32`, `ldsStoreU32`, `barrier`, `forBegin 6` / `forEnd`) and dispatches BOTH
 *      at `gridX = 16384` (256 workgroups across 4 parallel CPU-core SIMT workers!).
 *   6. Downloads full 64 KiB `bufOut` via `DMA_DOWNLOAD` and asserts every single one of the
 *      16,384 words equals `(i + 1) + 2`.
 *   7. Downloads `bufPartial` (`1024B`) via `DMA_DOWNLOAD`, sums all 256 workgroup partial sums,
 *      and asserts total == `16384 * 16385 / 2 + 2 * 16384 = 134,258,688`.
 *   8. Frees all buffers & programs, sends `QUIT(0)`, prints
 *      `BULK_DMA_64K_MULTICORE_SIMT_OK elems=16384 sum=134258688 workers=4\n`, and exits `0`.
 */

#include "ixos_gpu_abi.h"

#define BULK_ELEMS        16384U
#define BULK_BYTES        65536ULL
#define PARTIAL_ELEMS     256U
#define PARTIAL_BYTES     1024ULL
#define EXPECTED_TOTAL    134258688ULL /* 16384 * 16385 / 2 + 2 * 16384 */

static void dma_write_str(const char *s) {
    uint64_t len = ixos_fs_cstrlen(s);
    if (len > 0ULL) {
        (void)ixos_io(IXOS_IO_WRITE, 1ULL, s, len);
    }
}

static void dma_write_u64(uint64_t v) {
    char buf[24];
    char rev[24];
    uint64_t r = 0ULL;
    if (v == 0ULL) {
        rev[r++] = '0';
    } else {
        while (v > 0ULL && r < 24ULL) {
            rev[r++] = (char)('0' + (v % 10ULL));
            v /= 10ULL;
        }
    }
    uint64_t n = 0ULL;
    while (r > 0ULL) buf[n++] = rev[--r];
    (void)ixos_io(IXOS_IO_WRITE, 1ULL, buf, n);
}

static void dma_fail(uint64_t step, uint64_t detail) __attribute__((noreturn));
static void dma_fail(uint64_t step, uint64_t detail) {
    dma_write_str("BULK_DMA_FAIL step=");
    dma_write_u64(step);
    dma_write_str(" detail=");
    dma_write_u64(detail);
    dma_write_str("\n");
    ixos_exit(step ? step : 1ULL);
}

static void dma_send_recv(uint64_t req_cid, uint64_t resp_cid, void *req_slab,
                          struct ixos_gpu_resp_view *out_resp, uint64_t fail_step) {
    int64_t rc = ixos_ipc_send_blocking(req_cid, IXOS_MSG_OWNED,
                                        (uint64_t)(uintptr_t)req_slab,
                                        IXOS_IXCC_ROOT_OFFSET, IXOS_GPU_REQ_TYPE);
    if (rc != 0LL) {
        (void)ixos_slab_free(req_slab);
        dma_fail(fail_step, (uint64_t)(-rc));
    }

    struct ixos_msg m;
    m.kind = IXOS_MSG_INLINE_WORD; m.value = 0ULL; m.handle = 0ULL;
    for (;;) {
        rc = ixos_ipc_recv(resp_cid, 4ULL, &m);
        if (rc == -11LL) {
            ixos_yield();
            continue;
        }
        break;
    }
    if (rc != 0LL || (m.kind != IXOS_MSG_FROZEN && m.kind != IXOS_MSG_OWNED) || m.value == 0ULL) {
        if (m.kind == IXOS_MSG_FROZEN) (void)ixos_drop_arena(m.handle);
        else if (m.kind == IXOS_MSG_OWNED && m.value != 0ULL) {
            (void)ixos_slab_free((void *)(uintptr_t)(m.value & ~(IXOS_IXCC_SLAB_BYTES - 1ULL)));
        }
        dma_fail(fail_step, 100ULL);
    }

    int dec = ixos_gpu_decode_resp(0, m.value, out_resp);
    if (m.kind == IXOS_MSG_FROZEN) {
        (void)ixos_drop_arena(m.handle);
    } else {
        (void)ixos_slab_free((void *)(uintptr_t)(m.value & ~(IXOS_IXCC_SLAB_BYTES - 1ULL)));
    }
    if (dec != 0) {
        dma_fail(fail_step, 101ULL);
    }
}

static void dma_rpc_u64_1(uint64_t req_cid, uint64_t resp_cid, uint16_t tag,
                          uint64_t a0, struct ixos_gpu_resp_view *resp, uint64_t step) {
    void *slab = ixos_slab_alloc(4ULL);
    if (!slab) dma_fail(step, 12ULL);
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, tag, 1U);
    if (!root) {
        (void)ixos_slab_free(slab);
        dma_fail(step, 22ULL);
    }
    root[1] = ixos_ixcc_tag_u64(a0);
    ixos_ixcc_builder_commit(&b);
    dma_send_recv(req_cid, resp_cid, slab, resp, step);
}

static void dma_rpc_u64_2(uint64_t req_cid, uint64_t resp_cid, uint16_t tag,
                          uint64_t a0, uint64_t a1,
                          struct ixos_gpu_resp_view *resp, uint64_t step) {
    void *slab = ixos_slab_alloc(4ULL);
    if (!slab) dma_fail(step, 12ULL);
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, tag, 2U);
    if (!root) {
        (void)ixos_slab_free(slab);
        dma_fail(step, 22ULL);
    }
    root[1] = ixos_ixcc_tag_u64(a0);
    root[2] = ixos_ixcc_tag_u64(a1);
    ixos_ixcc_builder_commit(&b);
    dma_send_recv(req_cid, resp_cid, slab, resp, step);
}

static void dma_rpc_u64_3(uint64_t req_cid, uint64_t resp_cid, uint16_t tag,
                          uint64_t a0, uint64_t a1, uint64_t a2,
                          struct ixos_gpu_resp_view *resp, uint64_t step) {
    void *slab = ixos_slab_alloc(4ULL);
    if (!slab) dma_fail(step, 12ULL);
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, tag, 3U);
    if (!root) {
        (void)ixos_slab_free(slab);
        dma_fail(step, 22ULL);
    }
    root[1] = ixos_ixcc_tag_u64(a0);
    root[2] = ixos_ixcc_tag_u64(a1);
    root[3] = ixos_ixcc_tag_u64(a2);
    ixos_ixcc_builder_commit(&b);
    dma_send_recv(req_cid, resp_cid, slab, resp, step);
}

static uint64_t dma_rpc_create_program(uint64_t req_cid, uint64_t resp_cid,
                                       const uint8_t *code, uint64_t len, uint64_t step) {
    void *slab = ixos_slab_alloc(4ULL);
    if (!slab) dma_fail(step, 12ULL);
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)IXOS_GPU_REQ_CREATE_PROGRAM, 1U);
    uint64_t  bc   = ixos_ixcc_alloc_bytes(&b, code, len);
    if (!root || !bc) {
        (void)ixos_slab_free(slab);
        dma_fail(step, 22ULL);
    }
    root[1] = bc;
    ixos_ixcc_builder_commit(&b);
    struct ixos_gpu_resp_view resp;
    dma_send_recv(req_cid, resp_cid, slab, &resp, step);
    if (resp.tag != IXOS_GPU_RESP_OK_HANDLE) dma_fail(step, resp.tag);
    return resp.handle;
}

static uint64_t dma_rpc_dispatch(uint64_t req_cid, uint64_t resp_cid,
                                 uint64_t prog_id, uint64_t grid_x,
                                 uint64_t b0, uint64_t b1, uint64_t b2, uint64_t b3,
                                 uint64_t p0, uint64_t p1, uint64_t step) {
    void *slab = ixos_slab_alloc(4ULL);
    if (!slab) dma_fail(step, 12ULL);
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)IXOS_GPU_REQ_DISPATCH, 8U);
    if (!root) {
        (void)ixos_slab_free(slab);
        dma_fail(step, 22ULL);
    }
    root[1] = ixos_ixcc_tag_u64(prog_id);
    root[2] = ixos_ixcc_tag_u64(grid_x);
    root[3] = ixos_ixcc_tag_u64(b0);
    root[4] = ixos_ixcc_tag_u64(b1);
    root[5] = ixos_ixcc_tag_u64(b2);
    root[6] = ixos_ixcc_tag_u64(b3);
    root[7] = ixos_ixcc_tag_u64(p0);
    root[8] = ixos_ixcc_tag_u64(p1);
    ixos_ixcc_builder_commit(&b);
    struct ixos_gpu_resp_view resp;
    dma_send_recv(req_cid, resp_cid, slab, &resp, step);
    if (resp.tag != IXOS_GPU_RESP_OK_HANDLE) dma_fail(step, resp.tag);
    return resp.handle;
}

static void *dma_recv_owned_slab(uint64_t dma_out_cid, uint64_t step) {
    struct ixos_msg m;
    m.kind = IXOS_MSG_INLINE_WORD; m.value = 0ULL; m.handle = 0ULL;
    int64_t rc = 0LL;
    for (;;) {
        rc = ixos_ipc_recv(dma_out_cid, 4ULL, &m);
        if (rc == -11LL) {
            ixos_yield();
            continue;
        }
        break;
    }
    if (rc != 0LL || m.kind != IXOS_MSG_OWNED || m.value == 0ULL) {
        if (m.kind == IXOS_MSG_FROZEN) (void)ixos_drop_arena(m.handle);
        else if (m.kind == IXOS_MSG_OWNED && m.value != 0ULL) {
            (void)ixos_slab_free((void *)(uintptr_t)(m.value & ~(IXOS_IXCC_SLAB_BYTES - 1ULL)));
        }
        dma_fail(step, 200ULL);
    }
    return (void *)(uintptr_t)(m.value & ~(IXOS_IXCC_SLAB_BYTES - 1ULL));
}

/* Canonical `"IXGP"` v1 `vecAdd` bytecode (72 bytes: 16B header + 7 instrs):
 *   out[gid] = a[gid] + b[gid]   (bindings: 0=RO a, 1=RO b, 2=RW out; push0=N; wgSizeX=64) */
static const uint8_t VEC_ADD_IXGP_V1[72] = {
    /* Header (16 bytes) */
    0x49, 0x58, 0x47, 0x50, /* "IXGP" */
    0x01,                   /* version = 1 */
    0x05,                   /* numRegs = 5 */
    0x03,                   /* numBindings = 3 */
    0x01,                   /* numPushConsts = 1 */
    0x40, 0x00,             /* wgSizeX = 64 */
    0x07, 0x00,             /* numInstrs = 7 */
    0x04, 0x00, 0x00, 0x00, /* bindingRwMask = 0x4 (binding 2 RW) */
    /* Instructions (7 * 8 bytes) */
    0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /* r0 = getGlobalIdX */
    0x06, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /* r1 = loadPushConst 0 (N) */
    0x30, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, /* guardLt r0, r1 */
    0x20, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /* r2 = loadU32 bind=0, idx=r0 */
    0x20, 0x03, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, /* r3 = loadU32 bind=1, idx=r0 */
    0x10, 0x04, 0x02, 0x03, 0x00, 0x00, 0x00, 0x00, /* r4 = addU32 r2, r3 */
    0x21, 0x02, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00  /* storeU32 bind=2, idx=r0, val=r4 */
};

/* Canonical `"IXGP"` v2 `reduceSum` bytecode (236 bytes: 20B header + 27 instrs),
 * matching `IxOS.GpuIR.encodeKernel IxOS.GpuIR.reduceSumKernel` bit-for-bit:
 *   ldsWords = 64, wgSizeX = 64, bindings: 0=RO in, 1=RW partial; push0 = N.
 *   Tree-reduces 64 lanes in LDS via branchless `selectU32` + uniform `barrier`
 *   (zero divergent barriers!) across `forBegin r10, 6`, then lane `lid == 0`
 *   stores `partial[grp_x] = lds[0]`. */
static const uint8_t REDUCE_SUM_IXGP_V2[236] = {
    /* Header (20 bytes) */
    0x49, 0x58, 0x47, 0x50, /* "IXGP" */
    0x02,                   /* version = 2 */
    0x11,                   /* numRegs = 17 */
    0x02,                   /* numBindings = 2 */
    0x01,                   /* numPushConsts = 1 */
    0x40, 0x00,             /* wgSizeX = 64 */
    0x1B, 0x00,             /* numInstrs = 27 */
    0x02, 0x00, 0x00, 0x00, /* bindingRwMask = 0x2 (binding 1 RW) */
    0x40, 0x00,             /* ldsWords = 64 */
    0x00, 0x00,             /* reserved = 0 */
    /* Instructions (27 * 8 bytes) */
    0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /*  0: r0  = getGlobalIdX */
    0x03, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /*  1: r1  = getLocalIdX */
    0x04, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /*  2: r2  = getGroupIdX */
    0x06, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /*  3: r3  = loadPushConst 0 (N) */
    0x01, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /*  4: r4  = constU32 0 */
    0x01, 0x05, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, /*  5: r5  = constU32 1 */
    0x01, 0x06, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, /*  6: r6  = constU32 32 */
    0x20, 0x07, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /*  7: r7  = loadU32 bind=0, idx=r0 */
    0x19, 0x08, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, /*  8: r8  = cmpLtU32 r0, r3 */
    0x1B, 0x09, 0x07, 0x04, 0x08, 0x00, 0x00, 0x00, /*  9: r9  = selectU32 r7, r4, cond=r8 */
    0x23, 0x00, 0x01, 0x09, 0x00, 0x00, 0x00, 0x00, /* 10: ldsStoreU32 idx=r1, val=r9 */
    0x31, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /* 11: barrier */
    0x32, 0x0A, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, /* 12: forBegin idxReg=r10, trip=6 */
    0x18, 0x0B, 0x06, 0x0A, 0x00, 0x00, 0x00, 0x00, /* 13: r11 = shrU32 r6, r10 */
    0x19, 0x0C, 0x01, 0x0B, 0x00, 0x00, 0x00, 0x00, /* 14: r12 = cmpLtU32 r1, r11 */
    0x10, 0x0D, 0x01, 0x0B, 0x00, 0x00, 0x00, 0x00, /* 15: r13 = addU32 r1, r11 */
    0x22, 0x0E, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x00, /* 16: r14 = ldsLoadU32 idx=r13 */
    0x22, 0x0F, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, /* 17: r15 = ldsLoadU32 idx=r1 */
    0x10, 0x10, 0x0F, 0x0E, 0x00, 0x00, 0x00, 0x00, /* 18: r16 = addU32 r15, r14 */
    0x1B, 0x09, 0x10, 0x0F, 0x0C, 0x00, 0x00, 0x00, /* 19: r9  = selectU32 r16, r15, cond=r12 */
    0x31, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /* 20: barrier */
    0x23, 0x00, 0x01, 0x09, 0x00, 0x00, 0x00, 0x00, /* 21: ldsStoreU32 idx=r1, val=r9 */
    0x31, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /* 22: barrier */
    0x33, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, /* 23: forEnd */
    0x30, 0x00, 0x01, 0x05, 0x00, 0x00, 0x00, 0x00, /* 24: guardLt r1, r5 (lid < 1) */
    0x22, 0x09, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, /* 25: r9  = ldsLoadU32 idx=r4 (0) */
    0x21, 0x01, 0x02, 0x09, 0x00, 0x00, 0x00, 0x00  /* 26: storeU32 bind=1, idx=r2, val=r9 */
};

void bulk_dma_client_main(void *region_base, uint64_t req_cid,
                          uint64_t resp_cid, uint64_t account) {
    (void)region_base;
    (void)account;

    struct ixos_gpu_resp_view resp;

    /* 0. Verify GET_INFO advertises MULTI_CORE + BULK_DMA capabilities. */
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_GET_INFO, 0ULL, &resp, 1ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_INFO) dma_fail(1ULL, resp.tag);
    uint64_t want_caps = IXOS_GPU_CAP_MULTI_CORE | IXOS_GPU_CAP_BULK_DMA;
    if ((resp.caps & want_caps) != want_caps) dma_fail(2ULL, resp.caps);

    /* 1. Fail-closed bounds on SET_WORKERS, then configure 4 parallel SIMT workers. */
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_SET_WORKERS, 0ULL, &resp, 3ULL);
    if (resp.tag != IXOS_GPU_RESP_ERR || resp.handle != IXOS_GPU_EINVAL) dma_fail(3ULL, resp.handle);
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_SET_WORKERS, 5ULL, &resp, 4ULL);
    if (resp.tag != IXOS_GPU_RESP_ERR || resp.handle != IXOS_GPU_EINVAL) dma_fail(4ULL, resp.handle);
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_SET_WORKERS, 4ULL, &resp, 5ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT || resp.handle != 4ULL) dma_fail(5ULL, resp.handle);

    /* 2. Open dedicated 64 KiB OWNED bulk DMA channels. */
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_DMA_OPEN, 0ULL, &resp, 6ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_SUBCTX) dma_fail(6ULL, resp.tag);
    uint64_t dma_in  = resp.sub_req_cid;
    uint64_t dma_out = resp.sub_resp_cid;

    /* 3. Allocate 3 x 64 KiB buffers (bufA RO, bufB RO, bufOut RW) + 1 KiB bufPartial RW. */
    dma_rpc_u64_2(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_ALLOC_BUF,
                  BULK_BYTES, IXOS_GPU_BUF_RO, &resp, 7ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_HANDLE) dma_fail(7ULL, resp.tag);
    uint64_t buf_a = resp.handle;

    dma_rpc_u64_2(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_ALLOC_BUF,
                  BULK_BYTES, IXOS_GPU_BUF_RO, &resp, 8ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_HANDLE) dma_fail(8ULL, resp.tag);
    uint64_t buf_b = resp.handle;

    dma_rpc_u64_2(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_ALLOC_BUF,
                  BULK_BYTES, IXOS_GPU_BUF_RW, &resp, 9ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_HANDLE) dma_fail(9ULL, resp.tag);
    uint64_t buf_out = resp.handle;

    dma_rpc_u64_2(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_ALLOC_BUF,
                  PARTIAL_BYTES, IXOS_GPU_BUF_RW, &resp, 10ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_HANDLE) dma_fail(10ULL, resp.tag);
    uint64_t buf_partial = resp.handle;

    /* 4a. Zero-copy 64 KiB OWNED slab DMA upload into bufA: A[i] = i + 1. */
    uint32_t *slab_a = (uint32_t *)ixos_slab_alloc(4ULL);
    if (!slab_a) dma_fail(11ULL, 12ULL);
    for (uint32_t i = 0U; i < BULK_ELEMS; i++) {
        slab_a[i] = i + 1U;
    }
    int64_t src = ixos_ipc_send_blocking(dma_in, IXOS_MSG_OWNED,
                                         (uint64_t)(uintptr_t)slab_a, 0ULL,
                                         IXOS_GPU_DMA_SLAB_TYPE);
    if (src != 0LL) {
        (void)ixos_slab_free(slab_a);
        dma_fail(12ULL, (uint64_t)(-src));
    }
    dma_rpc_u64_3(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_DMA_UPLOAD,
                  buf_a, 0ULL, BULK_BYTES, &resp, 13ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT || resp.handle != BULK_BYTES) {
        dma_fail(13ULL, resp.handle);
    }

    /* 4b. Zero-copy 64 KiB OWNED slab DMA upload into bufB: B[i] = 2. */
    uint32_t *slab_b = (uint32_t *)ixos_slab_alloc(4ULL);
    if (!slab_b) dma_fail(14ULL, 12ULL);
    for (uint32_t i = 0U; i < BULK_ELEMS; i++) {
        slab_b[i] = 2U;
    }
    src = ixos_ipc_send_blocking(dma_in, IXOS_MSG_OWNED,
                                 (uint64_t)(uintptr_t)slab_b, 0ULL,
                                 IXOS_GPU_DMA_SLAB_TYPE);
    if (src != 0LL) {
        (void)ixos_slab_free(slab_b);
        dma_fail(15ULL, (uint64_t)(-src));
    }
    dma_rpc_u64_3(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_DMA_UPLOAD,
                  buf_b, 0ULL, BULK_BYTES, &resp, 16ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT || resp.handle != BULK_BYTES) {
        dma_fail(16ULL, resp.handle);
    }

    /* 5. Create vecAdd (v1) + reduceSum (v2 LDS/barrier/forBegin) and dispatch at gridX=16384. */
    uint64_t prog_add = dma_rpc_create_program(req_cid, resp_cid,
                                               VEC_ADD_IXGP_V1, sizeof(VEC_ADD_IXGP_V1), 17ULL);
    uint64_t prog_red = dma_rpc_create_program(req_cid, resp_cid,
                                               REDUCE_SUM_IXGP_V2, sizeof(REDUCE_SUM_IXGP_V2), 18ULL);

    uint64_t fence1 = dma_rpc_dispatch(req_cid, resp_cid, prog_add, (uint64_t)BULK_ELEMS,
                                       buf_a, buf_b, buf_out, 0ULL,
                                       (uint64_t)BULK_ELEMS, 0ULL, 19ULL);
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_WAIT_FENCE, fence1, &resp, 20ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT) dma_fail(20ULL, resp.tag);

    uint64_t fence2 = dma_rpc_dispatch(req_cid, resp_cid, prog_red, (uint64_t)BULK_ELEMS,
                                       buf_out, buf_partial, 0ULL, 0ULL,
                                       (uint64_t)BULK_ELEMS, 0ULL, 21ULL);
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_WAIT_FENCE, fence2, &resp, 22ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT) dma_fail(22ULL, resp.tag);

    /* 6. Download full 64 KiB bufOut via DMA_DOWNLOAD and verify all 16,384 words == (i+1)+2. */
    dma_rpc_u64_3(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_DMA_DOWNLOAD,
                  buf_out, 0ULL, BULK_BYTES, &resp, 23ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT || resp.handle != BULK_BYTES) {
        dma_fail(23ULL, resp.handle);
    }
    uint32_t *out_slab = (uint32_t *)dma_recv_owned_slab(dma_out, 24ULL);
    for (uint32_t i = 0U; i < BULK_ELEMS; i++) {
        uint32_t expect = (i + 1U) + 2U;
        if (out_slab[i] != expect) {
            (void)ixos_slab_free(out_slab);
            dma_fail(25ULL, (uint64_t)i);
        }
    }
    (void)ixos_slab_free(out_slab);

    /* 7. Download 256 partial sums from bufPartial via DMA_DOWNLOAD and verify exact total. */
    dma_rpc_u64_3(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_DMA_DOWNLOAD,
                  buf_partial, 0ULL, PARTIAL_BYTES, &resp, 26ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT || resp.handle != PARTIAL_BYTES) {
        dma_fail(26ULL, resp.handle);
    }
    uint32_t *part_slab = (uint32_t *)dma_recv_owned_slab(dma_out, 27ULL);
    uint64_t total = 0ULL;
    for (uint32_t i = 0U; i < PARTIAL_ELEMS; i++) {
        total += (uint64_t)part_slab[i];
    }
    (void)ixos_slab_free(part_slab);
    if (total != EXPECTED_TOTAL) {
        dma_fail(28ULL, total);
    }

    /* 8. Free all buffers & programs, send quit 0, report success, exit 0. */
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_FREE_BUF, buf_a, &resp, 29ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT) dma_fail(29ULL, resp.tag);
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_FREE_BUF, buf_b, &resp, 30ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT) dma_fail(30ULL, resp.tag);
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_FREE_BUF, buf_out, &resp, 31ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT) dma_fail(31ULL, resp.tag);
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_FREE_BUF, buf_partial, &resp, 32ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT) dma_fail(32ULL, resp.tag);

    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_DESTROY_PROGRAM, prog_add, &resp, 33ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT) dma_fail(33ULL, resp.tag);
    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_DESTROY_PROGRAM, prog_red, &resp, 34ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT) dma_fail(34ULL, resp.tag);

    dma_rpc_u64_1(req_cid, resp_cid, (uint16_t)IXOS_GPU_REQ_QUIT, 0ULL, &resp, 35ULL);
    if (resp.tag != IXOS_GPU_RESP_OK_UNIT) dma_fail(35ULL, resp.tag);

    dma_write_str("BULK_DMA_64K_MULTICORE_SIMT_OK elems=16384 sum=134258688 workers=4\n");
    ixos_exit(0ULL);
}

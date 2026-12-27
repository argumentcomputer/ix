#ifndef IXOS_GPU_ABI_H
#define IXOS_GPU_ABI_H

/*
 * Canonical Native-Ix (`IxCC`) Content-Addressed IxOS GPU Compute Protocol (`ixos_gpu_abi.h`)
 *
 * 100% freestanding zero-libc safe: includes ONLY `<stdint.h>` and `"ixos_fs_abi.h"`,
 * reusing the canonical `IxCC` counted-cell slab builder/decoder primitives (`ixos_ixcc_builder`,
 * `ixos_ixcc_alloc_ctor`, `ixos_ixcc_alloc_bytes`, `ixos_ixcc_alloc_cstr`, `ixos_ixcc_bytes_ref`).
 *
 * Shared by:
 *   - the zero-libc Monitor/Tender (`ixosd-native`) GPU hardware probe & DRM ioctl bridge;
 *   - the isolated capability-confined GPU Driver SIP (`gpu_driver_sip.c`) holding `gpuHolder`
 *     and its zero-cap multi-core SIMT worker entrypoint (`gpu_simt_worker_main`);
 *   - C client/test SIPs AND 100% pure Ix SIPs compiled via `ix` -> `ixcc --ixos`.
 *
 * Wire format is the EXACT native `IxCC` counted-cell heap ABI (root cell at slab offset
 * `640`, ZERO nullary constructors, `UInt64` `< 2^63` fields as odd immediates `(v << 1) | 1`,
 * `String`/`ByteArray` fields as `0x7F01` boxed byte arrays with `scan = 0xFF` — decoders also
 * accept packed `0x7F02` byte arrays — and `rc = 0x80000000` on `PF_R` frozen slabs):
 *
 *   inductive GpuReq where
 *     | getInfo        (dummy : UInt64)                                                    -- tag 0
 *     | allocBuf       (sizeBytes flags : UInt64)                                          -- tag 1
 *     | freeBuf        (bufId : UInt64)                                                    -- tag 2
 *     | writeBuf       (bufId offset : UInt64) (data : ByteArray)                          -- tag 3
 *     | readBuf        (bufId offset len : UInt64)                                         -- tag 4
 *     | createProgram  (bytecode : ByteArray)                                              -- tag 5
 *     | destroyProgram (progId : UInt64)                                                   -- tag 6
 *     | dispatch       (progId gridX buf0 buf1 buf2 buf3 push0 push1 : UInt64)             -- tag 7
 *     | waitFence      (fenceId : UInt64)                                                  -- tag 8
 *     | mintSubCtx     (quotaBytes flags : UInt64)                                         -- tag 9
 *     | quit           (code : UInt64)                                                     -- tag 10
 *     | copyBuf        (srcBuf srcOff dstBuf dstOff len : UInt64)                          -- tag 11
 *     | fillBuf        (bufId offset len word32 : UInt64)                                  -- tag 12
 *     | dmaOpen        (dummy : UInt64)                                                    -- tag 13
 *     | dmaUpload      (bufId dstOff len : UInt64)                                         -- tag 14
 *     | dmaDownload    (bufId srcOff len : UInt64)                                         -- tag 15
 *     | setWorkers     (numWorkers : UInt64)                                               -- tag 16
 *
 *   inductive GpuResp where
 *     | okInfo   (backendKind maxMem usedMem caps : UInt64) (driverName : String)          -- tag 0
 *     | okHandle (id : UInt64)                                                             -- tag 1
 *     | okBytes  (data : ByteArray)                                                        -- tag 2
 *     | okSubCtx (reqCid respCid : UInt64)                                                 -- tag 3
 *     | okUnit   (val : UInt64)                                                            -- tag 4
 *     | err      (code : UInt64)                                                           -- tag 5
 */

#include <stdint.h>
#include "ixos_fs_abi.h"

/* ===================== 1. GPU Backend & Hardware Bridge Structs ===================== */

#define IXOS_GPU_BACKEND_NONE                0ULL
#define IXOS_GPU_BACKEND_SW                  1ULL
#define IXOS_GPU_BACKEND_DRM_GENERIC         2ULL
#define IXOS_GPU_BACKEND_DRM_AMDGPU          3ULL
#define IXOS_GPU_BACKEND_DRM_NOUVEAU         4ULL
#define IXOS_GPU_BACKEND_DRM_XE              5ULL
#define IXOS_GPU_BACKEND_DRM_VIRTGPU         6ULL

/* Device capability bitmask (`ixos_gpu_dev_info.caps_mask`) */
#define IXOS_GPU_CAP_COMPUTE_SW    (1ULL << 0)
#define IXOS_GPU_CAP_DRM_DUMB      (1ULL << 1)
#define IXOS_GPU_CAP_DRM_PRIME     (1ULL << 2)
#define IXOS_GPU_CAP_DRM_SYNCOBJ   (1ULL << 3)
#define IXOS_GPU_CAP_DRM_TIMELINE  (1ULL << 4)
#define IXOS_GPU_CAP_MULTI_CORE    (1ULL << 5)
#define IXOS_GPU_CAP_BULK_DMA      (1ULL << 6)

struct ixos_gpu_dev_info {
    uint64_t backend_kind;
    uint64_t has_drm_fd;
    uint64_t drm_major;
    uint64_t drm_minor;
    uint64_t max_vram_bytes;
    uint64_t max_workgroup_size;
    uint64_t caps_mask; /* bits 0..6: compute_sw, drm_dumb, drm_prime, drm_syncobj, drm_timeline, multi_core, bulk_dma */
    char     driver_name[32];
};

_Static_assert(sizeof(struct ixos_gpu_dev_info) == 88,
               "ixos_gpu_dev_info must be 88 bytes");

struct ixos_gpu_drm_ioctl_req {
    uint64_t cmd;
    uint64_t arg_ptr;
    uint64_t arg_len;
};

_Static_assert(sizeof(struct ixos_gpu_drm_ioctl_req) == 24,
               "ixos_gpu_drm_ioctl_req must be 24 bytes");

/* ===================== 2. Freestanding Linux x86-64 DRM UAPI ===================== */

/* Verified against Linux x86-64 UAPI `/usr/include/drm/drm.h`. */
#define IXOS_DRM_IOCTL_VERSION           0xc0406400UL
#define IXOS_DRM_IOCTL_GET_CAP           0xc010640cUL

#define IXOS_DRM_CAP_DUMB_BUFFER         1ULL
#define IXOS_DRM_CAP_PRIME               5ULL
#define IXOS_DRM_CAP_TIMESTAMP_MONOTONIC 6ULL
#define IXOS_DRM_CAP_SYNCOBJ             0x13ULL
#define IXOS_DRM_CAP_SYNCOBJ_TIMELINE    0x14ULL

/* Exact x86-64 Linux UAPI layout of `struct drm_version` (64 bytes). */
struct ixos_drm_version {
    int32_t  version_major;
    int32_t  version_minor;
    int32_t  version_patchlevel;
    uint32_t _pad;
    uint64_t name_len;
    char    *name;
    uint64_t date_len;
    char    *date;
    uint64_t desc_len;
    char    *desc;
};

_Static_assert(sizeof(struct ixos_drm_version) == 64,
               "ixos_drm_version must match Linux x86-64 struct drm_version (64 bytes)");

/* Exact x86-64 Linux UAPI layout of `struct drm_get_cap` (16 bytes). */
struct ixos_drm_get_cap {
    uint64_t capability;
    uint64_t value;
};

_Static_assert(sizeof(struct ixos_drm_get_cap) == 16,
               "ixos_drm_get_cap must match Linux x86-64 struct drm_get_cap (16 bytes)");

/* ===================== 3. "IXGP" v1 & v2 `IxGpuIR` Wire Constants ===================== */

#define IXGP_MAGIC            0x50475849U /* "IXGP" little-endian */
#define IXGP_VERSION          1U
#define IXGP_VERSION_2        2U
#define IXGP_HEADER_SIZE      16U
#define IXGP_HEADER_V2_SIZE   20U
#define IXGP_INSTR_SIZE       8U
#define IXGP_MAX_REGS         32U
#define IXGP_MAX_BINDINGS     16U
#define IXGP_MAX_PUSH_CONSTS  8U
#define IXGP_MAX_WG_SIZE_X    1024U
#define IXGP_MAX_INSTRS       512U
#define IXGP_MAX_LDS_WORDS    1024U
#define IXGP_MAX_LOOP_DEPTH   4U
#define IXGP_MAX_LOOP_TRIP    1024U
#define IXGP_MAX_EXPANDED_OPS 65536U

/* 22 `IxGpuIR` v1 opcodes */
#define IXGP_OP_NOP           0x00U
#define IXGP_OP_CONST_U32     0x01U
#define IXGP_OP_GET_GID_X     0x02U
#define IXGP_OP_GET_LID_X     0x03U
#define IXGP_OP_GET_GRP_X     0x04U
#define IXGP_OP_GET_GRID_X    0x05U
#define IXGP_OP_LOAD_PUSH     0x06U
#define IXGP_OP_ADD_U32       0x10U
#define IXGP_OP_SUB_U32       0x11U
#define IXGP_OP_MULLO_U32     0x12U
#define IXGP_OP_MULHI_U32     0x13U
#define IXGP_OP_AND_U32       0x14U
#define IXGP_OP_OR_U32        0x15U
#define IXGP_OP_XOR_U32       0x16U
#define IXGP_OP_SHL_U32       0x17U
#define IXGP_OP_SHR_U32       0x18U
#define IXGP_OP_CMPLT_U32     0x19U
#define IXGP_OP_CMPEQ_U32     0x1AU
#define IXGP_OP_SELECT_U32    0x1BU
#define IXGP_OP_LOAD_U32      0x20U
#define IXGP_OP_STORE_U32     0x21U
#define IXGP_OP_GUARD_LT      0x30U

/* 5 `IxGpuIR` v2 opcodes (workgroup LDS, barrier, structured bounded loops) */
#define IXGP_OP_LDS_LOAD_U32  0x22U /* [0x22, dst, idxReg, 0, 0] */
#define IXGP_OP_LDS_STORE_U32 0x23U /* [0x23, 0, idxReg, valReg, 0] */
#define IXGP_OP_BARRIER       0x31U /* [0x31, 0, 0, 0, 0] */
#define IXGP_OP_FOR_BEGIN     0x32U /* [0x32, idxReg, 0, 0, tripCount] */
#define IXGP_OP_FOR_END       0x33U /* [0x33, 0, 0, 0, 0] */

/* ===================== 4. Native `IxCC` `GpuReq` / `GpuResp` Wire ABI ===================== */

/* Real α-invariant 256-bit Ixon v5 type hashes of `IxOS.Gpu.GpuReq` and `IxOS.Gpu.GpuResp`:
 *   GpuReq  = aa503c497d4d1927a3d82be959c21348f0fdd7a12c30f3430ed41b8e33ca25b0
 *   GpuResp = da1ac33389461b0eb92e4019f1a9eccd80a98f357d4ec1aba193c9184b0c4185
 */
static const uint64_t IXOS_GPU_REQ_TYPE[4] = {
    0xaa503c497d4d1927ULL, 0xa3d82be959c21348ULL,
    0xf0fdd7a12c30f343ULL, 0x0ed41b8e33ca25b0ULL
};

static const uint64_t IXOS_GPU_RESP_TYPE[4] = {
    0xda1ac33389461b0eULL, 0xb92e4019f1a9eccdULL,
    0x80a98f357d4ec1abULL, 0xa193c9184b0c4185ULL
};

/* Well-known internal channel type hashes for 64 KiB bulk DMA & multi-core SIMT worker IPC */
static const uint64_t IXOS_GPU_DMA_SLAB_TYPE[4] = {
    0x000000000000690dULL, 0ULL, 0ULL, 1ULL
};

static const uint64_t IXOS_GPU_WORKER_JOB_TYPE[4] = {
    0x000000000000690eULL, 0ULL, 0ULL, 1ULL
};

static const uint64_t IXOS_GPU_WORKER_DONE_TYPE[4] = {
    0x000000000000690eULL, 0ULL, 0ULL, 2ULL
};

/* 2nd entrypoint packed inside `gpu_driver.ixsip` (`gpu_simt_worker_main`) */
static const uint64_t IXOS_GPU_SIMT_WORKER_ENTRY[4] = {
    0x0000000000006900ULL, 0ULL, 0ULL, 6ULL
};

/* Max single-slab `0x7F01` `ByteArray` chunk (`cls = 57` -> 4096 words -> 4093 elements). */
#define IXOS_GPU_MAX_DATA IXOS_FS_MAX_DATA

/* Positive POSIX-compatible error codes returned in `GpuResp.err`. */
#define IXOS_GPU_EPERM  1ULL
#define IXOS_GPU_ENOENT 2ULL
#define IXOS_GPU_EAGAIN 11ULL
#define IXOS_GPU_ENOMEM 12ULL
#define IXOS_GPU_EACCES 13ULL
#define IXOS_GPU_EINVAL 22ULL

/* Sub-context capability attenuation flags (`GpuReq.mintSubCtx`). */
#define IXOS_GPU_CTX_COMPUTE 1ULL /* bit 0: allow createProgram / destroyProgram / dispatch / waitFence */
#define IXOS_GPU_CTX_ALLOC   2ULL /* bit 1: allow allocBuf / freeBuf / writeBuf / readBuf / copyBuf / fillBuf / dma* */
#define IXOS_GPU_CTX_MINT    4ULL /* bit 2: allow mintSubCtx */

/* Buffer access flags (`GpuReq.allocBuf`). */
#define IXOS_GPU_BUF_RW 0ULL
#define IXOS_GPU_BUF_RO 1ULL

/* Native `GpuReq` constructor tags (0..16; zero nullary constructors). */
#define IXOS_GPU_REQ_GET_INFO        0ULL
#define IXOS_GPU_REQ_ALLOC_BUF       1ULL
#define IXOS_GPU_REQ_FREE_BUF        2ULL
#define IXOS_GPU_REQ_WRITE_BUF       3ULL
#define IXOS_GPU_REQ_READ_BUF        4ULL
#define IXOS_GPU_REQ_CREATE_PROGRAM  5ULL
#define IXOS_GPU_REQ_DESTROY_PROGRAM 6ULL
#define IXOS_GPU_REQ_DISPATCH        7ULL
#define IXOS_GPU_REQ_WAIT_FENCE      8ULL
#define IXOS_GPU_REQ_MINT_SUBCTX     9ULL
#define IXOS_GPU_REQ_QUIT            10ULL
#define IXOS_GPU_REQ_COPY_BUF        11ULL
#define IXOS_GPU_REQ_FILL_BUF        12ULL
#define IXOS_GPU_REQ_DMA_OPEN        13ULL /* scan=1: dummy */
#define IXOS_GPU_REQ_DMA_UPLOAD      14ULL /* scan=3: bufId, dstOff, len */
#define IXOS_GPU_REQ_DMA_DOWNLOAD    15ULL /* scan=3: bufId, srcOff, len */
#define IXOS_GPU_REQ_SET_WORKERS     16ULL /* scan=1: numWorkers */

/* Native `GpuResp` constructor tags (0..5; zero nullary constructors). */
#define IXOS_GPU_RESP_OK_INFO   0ULL
#define IXOS_GPU_RESP_OK_HANDLE 1ULL
#define IXOS_GPU_RESP_OK_BYTES  2ULL
#define IXOS_GPU_RESP_OK_SUBCTX 3ULL
#define IXOS_GPU_RESP_OK_UNIT   4ULL
#define IXOS_GPU_RESP_ERR       5ULL

/* ===================== 4b. Multi-Core Parallel SIMT Worker IPC Structs ===================== */

#define IXOS_GPU_WORKER_MAX_PROG_BYTES 4200U
#define IXOS_GPU_WORKER_DIRTY_WORDS    256U /* 256 * 64 = 16,384 bits = 64 KiB / 4 */

/*
 * Passed in a 64 KiB `IXOS_MSG_OWNED` slab on `job_cid` (`IXOS_GPU_WORKER_JOB_TYPE`),
 * followed by one `IXOS_MSG_FROZEN` (`PF_R`) slab for each set bit in `frozen_bind_mask`
 * (shared zero-copy across all parallel CPU-core workers).
 */
struct ixos_gpu_worker_job {
    uint32_t wg_start;
    uint32_t wg_end;
    uint32_t grid_x;
    uint32_t push[IXGP_MAX_PUSH_CONSTS];
    uint32_t num_bindings;
    uint32_t binding_rw_mask;
    uint32_t frozen_bind_mask; /* bit bi set => PF_R frozen arena msg follows for binding bi */
    uint32_t rw_slot;          /* binding index 0..3 of the RW output buffer, or 0xFFFFFFFFU */
    uint32_t buf_sizes[4];
    uint64_t prog_ptr;         /* optional PF_R pointer (0 when inline prog_bytes is used) */
    uint64_t buf_ptrs[4];      /* optional PF_R pointers (populated from frozen IPC msgs) */
    uint32_t prog_len;         /* byte length of validated inline "IXGP" bytecode */
    uint32_t _pad;
    uint8_t  prog_bytes[IXOS_GPU_WORKER_MAX_PROG_BYTES];
};

_Static_assert(sizeof(struct ixos_gpu_worker_job) <= 8192U,
               "ixos_gpu_worker_job must fit within first 8 KiB of a 64 KiB job slab");

/*
 * Returned in a 64 KiB `IXOS_MSG_OWNED` slab on `done_cid` (`IXOS_GPU_WORKER_DONE_TYPE`)
 * immediately after the 64 KiB `IXOS_MSG_OWNED` output shard slab.
 * Each set bit `idx` in `dirty_bits` tells the driver to merge `out[idx] = shard[idx]`.
 */
struct ixos_gpu_worker_done {
    uint32_t status;                                  /* 0 = OK, non-zero = error */
    uint32_t wg_done;                                 /* number of workgroups executed */
    uint64_t dirty_bits[IXOS_GPU_WORKER_DIRTY_WORDS]; /* 1 bit per u32 word in 64 KiB output */
};

_Static_assert(sizeof(struct ixos_gpu_worker_done) == 2056U,
               "ixos_gpu_worker_done must be 2056 bytes");

/* ===================== 5. Slab-Bounded Decoders (`GpuReq` & `GpuResp`) ===================== */

static inline int ixos_gpu_ptr_in_slab(uint64_t base, uint64_t ptr, uint64_t bytes) {
    uint64_t lo = base + IXOS_IXCC_ROOT_OFFSET;
    uint64_t hi = base + IXOS_IXCC_SLAB_BYTES;
    if (lo < base || hi < lo) return 0;
    if ((ptr & 7ULL) != 0ULL) return 0;
    if (ptr < lo || ptr > hi) return 0;
    if (bytes > hi - ptr) return 0;
    return 1;
}

static inline int ixos_gpu_read_bytes_ref_checked(uint64_t base, uint64_t word,
                                                  struct ixos_ixcc_bytes_ref *out) {
    out->len = 0; out->is_boxed = 0; out->boxed_words = 0; out->packed_data = 0;
    if (word == 1ULL) return 1; /* canonical IxCC empty Array/ByteArray/String immediate (ctor0 0) */
    if (!ixos_gpu_ptr_in_slab(base, word, 24ULL)) return 0;

    uint64_t hdr  = *(const uint64_t *)(uintptr_t)word;
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    uint64_t sz   = *(const uint64_t *)(uintptr_t)(word + 8ULL);
    uint64_t cap  = *(const uint64_t *)(uintptr_t)(word + 16ULL);
    if (sz > cap) return 0;

    if (scan == 0xFFULL && tag == IXOS_IXCC_TAG_BOXED) {
        if (sz > IXOS_GPU_MAX_DATA) return 0;
        if (!ixos_gpu_ptr_in_slab(base, word, 24ULL + sz * 8ULL)) return 0;
        out->len         = sz;
        out->is_boxed    = 1;
        out->boxed_words = (const uint64_t *)(uintptr_t)(word + 24ULL);
        return 1;
    }
    if (scan == 0ULL && tag == IXOS_IXCC_TAG_PACKED) {
        if (sz > IXOS_IXCC_SLAB_BYTES) return 0;
        if (!ixos_gpu_ptr_in_slab(base, word, 24ULL + sz)) return 0;
        out->len         = sz;
        out->is_boxed    = 0;
        out->packed_data = (const uint8_t *)(uintptr_t)(word + 24ULL);
        return 1;
    }
    return 0;
}

static inline int ixos_gpu_read_cstr_checked(uint64_t base, uint64_t word,
                                             char *dst, uint64_t dst_cap) {
    struct ixos_ixcc_bytes_ref br;
    if (dst_cap == 0ULL) return 0;
    if (!ixos_gpu_read_bytes_ref_checked(base, word, &br)) return 0;
    if (br.len + 1ULL > dst_cap) return 0;
    for (uint64_t i = 0; i < br.len; i++) {
        uint8_t ch = ixos_ixcc_byte_at(&br, i);
        if (ch == 0U) return 0; /* fail closed on embedded NUL */
        dst[i] = (char)ch;
    }
    dst[br.len] = '\0';
    return 1;
}

struct ixos_gpu_req_view {
    uint64_t                   tag;         /* IXOS_GPU_REQ_* (0..16) */
    uint64_t                   handle;      /* bufId / srcBuf / progId / fenceId / dmaOpen.dummy / setWorkers.numWorkers */
    uint64_t                   size_bytes;  /* allocBuf.sizeBytes / readBuf.len / mintSubCtx.quotaBytes / copyBuf.len / fillBuf.len / dma*.len */
    uint64_t                   offset;      /* writeBuf.offset / readBuf.offset / copyBuf.srcOff / fillBuf.offset / dma*.off */
    uint64_t                   flags;       /* allocBuf.flags / mintSubCtx.flags / getInfo.dummy / quit.code */
    uint64_t                   dst_buf_id;  /* copyBuf.dstBuf */
    uint64_t                   dst_offset;  /* copyBuf.dstOff */
    uint64_t                   fill_word32; /* fillBuf.word32 */
    uint64_t                   grid_x;      /* dispatch.gridX */
    uint64_t                   bufs[4];     /* dispatch.buf0..buf3 */
    uint64_t                   push[2];     /* dispatch.push0..push1 */
    struct ixos_ixcc_bytes_ref data;        /* writeBuf.data / createProgram.bytecode */
};

/*
 * Decode and strictly validate a native `IxCC` `GpuReq` cell at `root_addr`.
 * Derives `base = slab_base ? (uintptr_t)slab_base : (root_addr & ~(IXOS_IXCC_SLAB_BYTES - 1))`
 * and fails closed (returning `-1`) if `root_addr` or any nested `ByteArray` cell lies outside
 * `[base + IXOS_IXCC_ROOT_OFFSET, base + IXOS_IXCC_SLAB_BYTES)`, is unaligned, has wrong `scan`,
 * non-immediate `UInt64` fields, or an unknown constructor tag.
 * Returns `0` on success, `-1` on failure.
 */
static inline int ixos_gpu_decode_req(const void *slab_base, uint64_t root_addr,
                                      struct ixos_gpu_req_view *out) {
    if (!out) return -1;
    out->tag         = 999ULL;
    out->handle      = 0ULL;
    out->size_bytes  = 0ULL;
    out->offset      = 0ULL;
    out->flags       = 0ULL;
    out->dst_buf_id  = 0ULL;
    out->dst_offset  = 0ULL;
    out->fill_word32 = 0ULL;
    out->grid_x      = 0ULL;
    out->bufs[0]     = 0ULL;
    out->bufs[1]     = 0ULL;
    out->bufs[2]     = 0ULL;
    out->bufs[3]     = 0ULL;
    out->push[0]     = 0ULL;
    out->push[1]     = 0ULL;
    out->data.len         = 0ULL;
    out->data.is_boxed    = 0;
    out->data.boxed_words = 0;
    out->data.packed_data = 0;

    if (root_addr == 0ULL) return -1;
    uint64_t base = slab_base
        ? (uint64_t)(uintptr_t)slab_base
        : (root_addr & ~(IXOS_IXCC_SLAB_BYTES - 1ULL));
    if (base == 0ULL) return -1;
    if (!ixos_gpu_ptr_in_slab(base, root_addr, 8ULL)) return -1;

    const uint64_t *c = (const uint64_t *)(uintptr_t)root_addr;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    if (!ixos_gpu_ptr_in_slab(base, root_addr, (1ULL + scan) * 8ULL)) return -1;

    if (tag == IXOS_GPU_REQ_GET_INFO) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return -1;
        out->flags = ixos_ixcc_untag_u64(c[1]);
    } else if (tag == IXOS_GPU_REQ_ALLOC_BUF) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return -1;
        out->size_bytes = ixos_ixcc_untag_u64(c[1]);
        out->flags      = ixos_ixcc_untag_u64(c[2]);
    } else if (tag == IXOS_GPU_REQ_FREE_BUF) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return -1;
        out->handle = ixos_ixcc_untag_u64(c[1]);
    } else if (tag == IXOS_GPU_REQ_WRITE_BUF) {
        if (scan != 3ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return -1;
        if (!ixos_gpu_read_bytes_ref_checked(base, c[3], &out->data)) return -1;
        out->handle = ixos_ixcc_untag_u64(c[1]);
        out->offset = ixos_ixcc_untag_u64(c[2]);
    } else if (tag == IXOS_GPU_REQ_READ_BUF) {
        if (scan != 3ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL ||
            (c[3] & 1ULL) == 0ULL) return -1;
        out->handle     = ixos_ixcc_untag_u64(c[1]);
        out->offset     = ixos_ixcc_untag_u64(c[2]);
        out->size_bytes = ixos_ixcc_untag_u64(c[3]);
    } else if (tag == IXOS_GPU_REQ_CREATE_PROGRAM) {
        if (scan != 1ULL) return -1;
        if (!ixos_gpu_read_bytes_ref_checked(base, c[1], &out->data)) return -1;
    } else if (tag == IXOS_GPU_REQ_DESTROY_PROGRAM) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return -1;
        out->handle = ixos_ixcc_untag_u64(c[1]);
    } else if (tag == IXOS_GPU_REQ_DISPATCH) {
        if (scan != 8ULL) return -1;
        for (uint64_t i = 1ULL; i <= 8ULL; i++) {
            if ((c[i] & 1ULL) == 0ULL) return -1;
        }
        out->handle  = ixos_ixcc_untag_u64(c[1]);
        out->grid_x  = ixos_ixcc_untag_u64(c[2]);
        out->bufs[0] = ixos_ixcc_untag_u64(c[3]);
        out->bufs[1] = ixos_ixcc_untag_u64(c[4]);
        out->bufs[2] = ixos_ixcc_untag_u64(c[5]);
        out->bufs[3] = ixos_ixcc_untag_u64(c[6]);
        out->push[0] = ixos_ixcc_untag_u64(c[7]);
        out->push[1] = ixos_ixcc_untag_u64(c[8]);
    } else if (tag == IXOS_GPU_REQ_WAIT_FENCE) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return -1;
        out->handle = ixos_ixcc_untag_u64(c[1]);
    } else if (tag == IXOS_GPU_REQ_MINT_SUBCTX) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return -1;
        out->size_bytes = ixos_ixcc_untag_u64(c[1]);
        out->flags      = ixos_ixcc_untag_u64(c[2]);
    } else if (tag == IXOS_GPU_REQ_QUIT) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return -1;
        out->flags = ixos_ixcc_untag_u64(c[1]);
    } else if (tag == IXOS_GPU_REQ_COPY_BUF) {
        if (scan != 5ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL ||
            (c[3] & 1ULL) == 0ULL || (c[4] & 1ULL) == 0ULL || (c[5] & 1ULL) == 0ULL) return -1;
        out->handle     = ixos_ixcc_untag_u64(c[1]);
        out->offset     = ixos_ixcc_untag_u64(c[2]);
        out->dst_buf_id = ixos_ixcc_untag_u64(c[3]);
        out->dst_offset = ixos_ixcc_untag_u64(c[4]);
        out->size_bytes = ixos_ixcc_untag_u64(c[5]);
    } else if (tag == IXOS_GPU_REQ_FILL_BUF) {
        if (scan != 4ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL ||
            (c[3] & 1ULL) == 0ULL || (c[4] & 1ULL) == 0ULL) return -1;
        out->handle      = ixos_ixcc_untag_u64(c[1]);
        out->offset      = ixos_ixcc_untag_u64(c[2]);
        out->size_bytes  = ixos_ixcc_untag_u64(c[3]);
        out->fill_word32 = ixos_ixcc_untag_u64(c[4]);
    } else if (tag == IXOS_GPU_REQ_DMA_OPEN || tag == IXOS_GPU_REQ_SET_WORKERS) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return -1;
        out->handle = ixos_ixcc_untag_u64(c[1]);
    } else if (tag == IXOS_GPU_REQ_DMA_UPLOAD || tag == IXOS_GPU_REQ_DMA_DOWNLOAD) {
        if (scan != 3ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL ||
            (c[3] & 1ULL) == 0ULL) return -1;
        out->handle     = ixos_ixcc_untag_u64(c[1]);
        out->offset     = ixos_ixcc_untag_u64(c[2]);
        out->size_bytes = ixos_ixcc_untag_u64(c[3]);
    } else {
        return -1;
    }

    out->tag = tag;
    return 0;
}

struct ixos_gpu_resp_view {
    uint64_t                   tag;             /* IXOS_GPU_RESP_* (0..5) */
    uint64_t                   backend_kind;    /* okInfo.backendKind */
    uint64_t                   max_mem;         /* okInfo.maxMem */
    uint64_t                   used_mem;        /* okInfo.usedMem */
    uint64_t                   caps;            /* okInfo.caps */
    char                       driver_name[64]; /* okInfo.driverName */
    uint64_t                   handle;          /* okHandle.id / okUnit.val / err.code */
    uint64_t                   sub_req_cid;     /* okSubCtx.reqCid */
    uint64_t                   sub_resp_cid;    /* okSubCtx.respCid */
    struct ixos_ixcc_bytes_ref data;            /* okBytes.data */
};

/*
 * Decode and strictly validate a native `IxCC` `GpuResp` cell at `root_addr`.
 * Returns `0` on success, `-1` on failure.
 */
static inline int ixos_gpu_decode_resp(const void *slab_base, uint64_t root_addr,
                                       struct ixos_gpu_resp_view *out) {
    if (!out) return -1;
    out->tag            = 999ULL;
    out->backend_kind   = 0ULL;
    out->max_mem        = 0ULL;
    out->used_mem       = 0ULL;
    out->caps           = 0ULL;
    out->driver_name[0] = '\0';
    out->handle         = 0ULL;
    out->sub_req_cid    = 0ULL;
    out->sub_resp_cid   = 0ULL;
    out->data.len         = 0ULL;
    out->data.is_boxed    = 0;
    out->data.boxed_words = 0;
    out->data.packed_data = 0;

    if (root_addr == 0ULL) return -1;
    uint64_t base = slab_base
        ? (uint64_t)(uintptr_t)slab_base
        : (root_addr & ~(IXOS_IXCC_SLAB_BYTES - 1ULL));
    if (base == 0ULL) return -1;
    if (!ixos_gpu_ptr_in_slab(base, root_addr, 8ULL)) return -1;

    const uint64_t *c = (const uint64_t *)(uintptr_t)root_addr;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    if (!ixos_gpu_ptr_in_slab(base, root_addr, (1ULL + scan) * 8ULL)) return -1;

    if (tag == IXOS_GPU_RESP_OK_INFO) {
        if (scan != 5ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL ||
            (c[3] & 1ULL) == 0ULL || (c[4] & 1ULL) == 0ULL) return -1;
        if (!ixos_gpu_read_cstr_checked(base, c[5], out->driver_name, sizeof(out->driver_name)))
            return -1;
        out->backend_kind = ixos_ixcc_untag_u64(c[1]);
        out->max_mem      = ixos_ixcc_untag_u64(c[2]);
        out->used_mem     = ixos_ixcc_untag_u64(c[3]);
        out->caps         = ixos_ixcc_untag_u64(c[4]);
    } else if (tag == IXOS_GPU_RESP_OK_HANDLE || tag == IXOS_GPU_RESP_OK_UNIT ||
               tag == IXOS_GPU_RESP_ERR) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return -1;
        out->handle = ixos_ixcc_untag_u64(c[1]);
    } else if (tag == IXOS_GPU_RESP_OK_BYTES) {
        if (scan != 1ULL) return -1;
        if (!ixos_gpu_read_bytes_ref_checked(base, c[1], &out->data)) return -1;
    } else if (tag == IXOS_GPU_RESP_OK_SUBCTX) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return -1;
        out->sub_req_cid  = ixos_ixcc_untag_u64(c[1]);
        out->sub_resp_cid = ixos_ixcc_untag_u64(c[2]);
    } else {
        return -1;
    }

    out->tag = tag;
    return 0;
}

/* ===================== 6. Native `IxCC` `GpuResp` Builders ===================== */

/*
 * All builders place the root `GpuResp` cell at `slab_base + IXOS_IXCC_ROOT_OFFSET (640)`,
 * stamp `IXOS_IXCC_IMMORTAL_RC` on every allocated cell when `immortal != 0`, commit the slab
 * bump pointer, and return the root cell address (`slab_base + 640`) or `0` on failure.
 */

static inline uint64_t ixos_gpu_build_resp_info(void *slab_base, int immortal,
                                                uint64_t backend_kind,
                                                uint64_t max_mem,
                                                uint64_t used_mem,
                                                uint64_t caps,
                                                const char *driver_name) {
    if (!slab_base) return 0ULL;
    const char *name = driver_name ? driver_name : "";
    if (ixos_fs_cstrlen(name) > IXOS_GPU_MAX_DATA) return 0ULL;

    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab_base, immortal);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)IXOS_GPU_RESP_OK_INFO, 5);
    if (!root) return 0ULL;
    uint64_t name_cell = ixos_ixcc_alloc_cstr(&b, name);
    if (!name_cell) return 0ULL;
    root[1] = ixos_ixcc_tag_u64(backend_kind);
    root[2] = ixos_ixcc_tag_u64(max_mem);
    root[3] = ixos_ixcc_tag_u64(used_mem);
    root[4] = ixos_ixcc_tag_u64(caps);
    root[5] = name_cell;
    ixos_ixcc_builder_commit(&b);
    return (uint64_t)(uintptr_t)root;
}

static inline uint64_t ixos_gpu_build_resp_handle(void *slab_base, int immortal,
                                                  uint64_t id) {
    if (!slab_base) return 0ULL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab_base, immortal);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)IXOS_GPU_RESP_OK_HANDLE, 1);
    if (!root) return 0ULL;
    root[1] = ixos_ixcc_tag_u64(id);
    ixos_ixcc_builder_commit(&b);
    return (uint64_t)(uintptr_t)root;
}

static inline uint64_t ixos_gpu_build_resp_bytes(void *slab_base, int immortal,
                                                 const void *data, uint64_t len) {
    if (!slab_base) return 0ULL;
    if (len > IXOS_GPU_MAX_DATA) return 0ULL;
    if (len > 0ULL && !data) return 0ULL;

    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab_base, immortal);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)IXOS_GPU_RESP_OK_BYTES, 1);
    if (!root) return 0ULL;
    uint64_t bytes_cell = ixos_ixcc_alloc_bytes(&b, data, len);
    if (!bytes_cell) return 0ULL;
    root[1] = bytes_cell;
    ixos_ixcc_builder_commit(&b);
    return (uint64_t)(uintptr_t)root;
}

static inline uint64_t ixos_gpu_build_resp_subctx(void *slab_base, int immortal,
                                                  uint64_t req_cid,
                                                  uint64_t resp_cid) {
    if (!slab_base) return 0ULL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab_base, immortal);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)IXOS_GPU_RESP_OK_SUBCTX, 2);
    if (!root) return 0ULL;
    root[1] = ixos_ixcc_tag_u64(req_cid);
    root[2] = ixos_ixcc_tag_u64(resp_cid);
    ixos_ixcc_builder_commit(&b);
    return (uint64_t)(uintptr_t)root;
}

static inline uint64_t ixos_gpu_build_resp_unit(void *slab_base, int immortal,
                                                uint64_t val) {
    if (!slab_base) return 0ULL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab_base, immortal);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)IXOS_GPU_RESP_OK_UNIT, 1);
    if (!root) return 0ULL;
    root[1] = ixos_ixcc_tag_u64(val);
    ixos_ixcc_builder_commit(&b);
    return (uint64_t)(uintptr_t)root;
}

static inline uint64_t ixos_gpu_build_resp_err(void *slab_base, int immortal,
                                               uint64_t code) {
    if (!slab_base) return 0ULL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab_base, immortal);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)IXOS_GPU_RESP_ERR, 1);
    if (!root) return 0ULL;
    root[1] = ixos_ixcc_tag_u64(code);
    ixos_ixcc_builder_commit(&b);
    return (uint64_t)(uintptr_t)root;
}

#endif /* IXOS_GPU_ABI_H */

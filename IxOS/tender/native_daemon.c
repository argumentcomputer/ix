/*
 * Self-Hosted Pure-C11 IxOS Daemon Host (`ixosd-native`)
 *
 * Hosts the IxCC-compiled verified `IxOS.Monitor` + `IxOS.Format` core
 * (`monitor_core.o`, compiled from `IxOS.NativeMonitor` with `--ixos-slab`)
 * alongside the multi-core Linux platform tender (`tender.c`, `blake3_mini.c`,
 * `trampoline.S`) with ZERO Lean C runtime (`<lean/lean.h>` is NEVER included).
 *
 * Architecture:
 *   - Dedicated Monitor pthread with a 64 MiB stack (`MON_STACK_BUDGET = 60 MiB`),
 *     independent of OS `ulimit -s`.
 *   - Demand-paged 64 KiB-aligned primary Monitor region (`MON_PRIMARY_BYTES = 16 MiB`,
 *     auto-grown for large `.ixsip` loads) plus dynamic 64 KiB overflow slabs via
 *     `ixos_slab_alloc` (register-preserving x86-64 asm wrapper saving all caller-saved
 *     GPRs and XMM0..15 with 16-byte stack alignment). Keeping ample contiguous headroom
 *     on the primary region before every `nativeMonitorStep` prevents mid-step 64 KiB slab
 *     boundaries where non-idempotent register-allocated bump sites in `monitor_core.o`
 *     cannot be patched by `IxCC.X86.FuelSafepoint.findSlabRefillSites`, while Linux
 *     anonymous demand paging keeps physical RSS bounded to touched pages (~512 KiB).
 *   - Boundary generational compaction (`mon_compact_state`) after `MON_ACT_REPLY`
 *     (when touched bytes reach `compact_used_thresh`, initially 512 KiB, or overflow
 *     slabs were touched) and before any step lacking contiguous headroom: BFS evacuation
 *     of the single live `DaemonState` root preserving DAG sharing + exact Perceus
 *     refcounts while keeping static `.rodata` pointers unchanged zero-copy.
 */

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <limits.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#include "tender_core.h"
#include "native_monitor_abi.h"

/* External primitives from `blake3_mini.c`, `ed25519_mini.c`, and `trampoline.S`. */
extern void     ixos_blake3_256(const uint8_t *input, size_t len, uint8_t out[32]);
extern bool     ixos_ed25519_verify(const uint8_t pub32[32],
                                    const uint8_t *msg, size_t msg_len,
                                    const uint8_t sig64[64]);
extern uint64_t ixos_call_ixcc_init(uint64_t fn, uint64_t region,
                                    uint64_t size, uint64_t budget);
extern uint64_t ixos_call_ixcc_pure(uint64_t fn, uint64_t region,
                                    const uint64_t args[4], uint64_t *out_word);

/* Exported IxCC entry points from `monitor_core.o` (`IxOS.NativeMonitor`). */
extern void ixos_mon_cx_init(void) __asm__(IXOS_MON_SYM_CXINIT);
extern void ixos_mon_init(void)    __asm__(IXOS_MON_SYM_INIT);
extern void ixos_mon_step(void)    __asm__(IXOS_MON_SYM_STEP);

/* ========================= Monitor Heap (`MonHeap`) ========================= */

#define MON_SLAB_BYTES        65536ULL
#define MON_PRIMARY_BYTES     (16ULL * 1024ULL * 1024ULL)
#define MON_MAX_PRIMARY_BYTES (512ULL * 1024ULL * 1024ULL)
#define MON_COMPACT_MIN_BYTES (512ULL * 1024ULL)
#define MON_STEP_MIN_HEADROOM (4ULL * 1024ULL * 1024ULL)
#define MON_OBJ_START         640ULL
#define MON_STACK_SIZE        (64ULL * 1024ULL * 1024ULL)
#define MON_STACK_BUDGET      (60ULL * 1024ULL * 1024ULL)
#define MON_FREE_CACHE_MAX    16u
#define MON_MAX_FILE_BYTES    (64ULL * 1024ULL * 1024ULL)

typedef struct {
    uint8_t  *region;           /* primary 64 KiB-aligned IxCC region (`region_bytes` long) */
    size_t    region_bytes;     /* byte size of primary region (multiple of MON_SLAB_BYTES) */
    uint64_t *extra_slabs;      /* overflow 64 KiB slabs supplied via `ixos_slab_alloc` */
    size_t    n_extra_slabs;
    size_t    cap_extra_slabs;
    void     *free_cache[MON_FREE_CACHE_MAX]; /* cached 64 KiB overflow slabs only */
    size_t    n_free_cache;
} MonHeap;

static MonHeap G_MON_HEAP;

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

static size_t mon_align_up_slab(size_t bytes) {
    size_t a = (size_t)MON_SLAB_BYTES;
    if (bytes < a) return a;
    if (bytes > SIZE_MAX - (a - 1u)) return 0u;
    return (bytes + (a - 1u)) & ~(a - 1u);
}

/* Allocate one fresh zeroed 64 KiB-aligned region of `bytes` (multiple of 64 KiB). */
static void *mon_raw_alloc_region(size_t bytes) {
    if (bytes < (size_t)MON_SLAB_BYTES || (bytes & (size_t)(MON_SLAB_BYTES - 1ULL)) != 0u) {
        return NULL;
    }
    if (bytes == (size_t)MON_SLAB_BYTES && G_MON_HEAP.n_free_cache > 0u) {
        void *p = G_MON_HEAP.free_cache[--G_MON_HEAP.n_free_cache];
        memset(p, 0, (size_t)MON_SLAB_BYTES);
        return p;
    }
    if (bytes > SIZE_MAX - (size_t)MON_SLAB_BYTES) return NULL;
    size_t req = bytes + (size_t)MON_SLAB_BYTES;
    void *raw = mmap(NULL, req, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) return NULL;

    uintptr_t raw_u     = (uintptr_t)raw;
    uintptr_t aligned_u = (raw_u + (uintptr_t)(MON_SLAB_BYTES - 1ULL)) &
                          ~(uintptr_t)(MON_SLAB_BYTES - 1ULL);
    size_t lead  = (size_t)(aligned_u - raw_u);
    size_t trail = (size_t)MON_SLAB_BYTES - lead;
    if (lead > 0u)  (void)munmap(raw, lead);
    if (trail > 0u) (void)munmap((void *)(aligned_u + bytes), trail);
    return (void *)aligned_u;
}

/* Allocate one fresh zeroed 64 KiB-aligned 64 KiB overflow slab. */
static void *mon_raw_alloc_slab(void) {
    return mon_raw_alloc_region((size_t)MON_SLAB_BYTES);
}

/* Release one 64 KiB overflow slab back to cache or immediately to the OS via `munmap`. */
static void mon_raw_free_slab(void *p) {
    if (!p) return;
    if (G_MON_HEAP.n_free_cache < MON_FREE_CACHE_MAX) {
        G_MON_HEAP.free_cache[G_MON_HEAP.n_free_cache++] = p;
        return;
    }
    (void)munmap(p, (size_t)MON_SLAB_BYTES);
}

/* Release a primary region mapping (or 64 KiB slab). */
static void mon_raw_free_region(void *p, size_t bytes) {
    if (!p || bytes == 0u) return;
    if (bytes == (size_t)MON_SLAB_BYTES) {
        mon_raw_free_slab(p);
        return;
    }
    (void)munmap(p, bytes);
}

static bool mon_heap_track_extra_slab(MonHeap *h, uint64_t slab_base) {
    if (h->n_extra_slabs >= h->cap_extra_slabs) {
        size_t new_cap = (h->cap_extra_slabs == 0u) ? 64u : (h->cap_extra_slabs * 2u);
        uint64_t *ns = (uint64_t *)realloc(h->extra_slabs, new_cap * sizeof(uint64_t));
        if (!ns) return false;
        h->extra_slabs     = ns;
        h->cap_extra_slabs = new_cap;
    }
    h->extra_slabs[h->n_extra_slabs++] = slab_base;
    return true;
}

static size_t mon_heap_total_slabs(void) {
    return (G_MON_HEAP.region ? 1u : 0u) + G_MON_HEAP.n_extra_slabs;
}

static size_t mon_heap_remaining(void) {
    if (!G_MON_HEAP.region) return 0u;
    const uint64_t *ctx = (const uint64_t *)(G_MON_HEAP.region + 64);
    uint64_t bump  = ctx[-5];
    uint64_t limit = ctx[-4];
    return (limit > bump) ? (size_t)(limit - bump) : 0u;
}

static size_t mon_heap_approx_used(void) {
    if (!G_MON_HEAP.region) return 0u;
    const uint64_t *ctx = (const uint64_t *)(G_MON_HEAP.region + 64);
    uint64_t base = (uint64_t)(uintptr_t)G_MON_HEAP.region;
    uint64_t hi   = base + (uint64_t)G_MON_HEAP.region_bytes;
    uint64_t bump = ctx[-5];
    size_t primary_used = (bump >= base + MON_OBJ_START && bump <= hi)
                              ? (size_t)(bump - (base + MON_OBJ_START))
                              : (G_MON_HEAP.region_bytes - (size_t)MON_OBJ_START);
    size_t extra_used = G_MON_HEAP.n_extra_slabs * (size_t)(MON_SLAB_BYTES - MON_OBJ_START);
    return primary_used + extra_used;
}

static void mon_heap_destroy(void) {
    if (G_MON_HEAP.region) {
        (void)munmap(G_MON_HEAP.region, G_MON_HEAP.region_bytes);
    }
    for (size_t i = 0; i < G_MON_HEAP.n_extra_slabs; i++) {
        (void)munmap((void *)(uintptr_t)G_MON_HEAP.extra_slabs[i], (size_t)MON_SLAB_BYTES);
    }
    free(G_MON_HEAP.extra_slabs);
    for (size_t i = 0; i < G_MON_HEAP.n_free_cache; i++) {
        (void)munmap(G_MON_HEAP.free_cache[i], (size_t)MON_SLAB_BYTES);
    }
    memset(&G_MON_HEAP, 0, sizeof(G_MON_HEAP));
}

/*
 * C implementation backing `ixos_slab_alloc` (called exclusively on the single
 * Monitor thread). Invoked via the register-preserving assembly trampoline below.
 */
void *ixos_slab_alloc_c(uint64_t cls) __attribute__((used, visibility("hidden")));
void *ixos_slab_alloc_c(uint64_t cls) {
    (void)cls;
    void *slab = mon_raw_alloc_slab();
    if (!slab) return NULL;
    if (!mon_heap_track_extra_slab(&G_MON_HEAP, (uint64_t)(uintptr_t)slab)) {
        mon_raw_free_slab(slab);
        return NULL;
    }
    return slab;
}

/*
 * Sole external symbol required by `monitor_core.o` (`ixcc compile --ixos-slab`).
 *
 * `IxCC.X86.FuelSafepoint`'s cold refill stub saves ONLY `%rax` and `%rdi` before
 * `call ixos_slab_alloc` (designed for SIPs whose trampoline saves all registers).
 * Because `monitor_core.o` links directly into `ixosd-native` without the SIP
 * trampoline, this wrapper preserves all remaining caller-saved GPRs
 * (`rsi, rdx, rcx, r8..r11`), saves all 16 XMM registers (`xmm0..xmm15`), and
 * dynamically enforces 16-byte stack alignment before calling `ixos_slab_alloc_c`.
 * Callee-saved registers (`rbx, rbp, r12..r15`) are preserved by the System V ABI.
 */
__asm__(
    ".pushsection .text\n"
    ".align 16\n"
    ".globl ixos_slab_alloc\n"
    ".type ixos_slab_alloc, @function\n"
    "ixos_slab_alloc:\n"
    "  pushq %rbp\n"
    "  movq  %rsp, %rbp\n"
    "  pushq %rsi\n"
    "  pushq %rdx\n"
    "  pushq %rcx\n"
    "  pushq %r8\n"
    "  pushq %r9\n"
    "  pushq %r10\n"
    "  pushq %r11\n"
    "  andq  $-16, %rsp\n"
    "  subq  $256, %rsp\n"
    "  movdqu %xmm0,    0(%rsp)\n"
    "  movdqu %xmm1,   16(%rsp)\n"
    "  movdqu %xmm2,   32(%rsp)\n"
    "  movdqu %xmm3,   48(%rsp)\n"
    "  movdqu %xmm4,   64(%rsp)\n"
    "  movdqu %xmm5,   80(%rsp)\n"
    "  movdqu %xmm6,   96(%rsp)\n"
    "  movdqu %xmm7,  112(%rsp)\n"
    "  movdqu %xmm8,  128(%rsp)\n"
    "  movdqu %xmm9,  144(%rsp)\n"
    "  movdqu %xmm10, 160(%rsp)\n"
    "  movdqu %xmm11, 176(%rsp)\n"
    "  movdqu %xmm12, 192(%rsp)\n"
    "  movdqu %xmm13, 208(%rsp)\n"
    "  movdqu %xmm14, 224(%rsp)\n"
    "  movdqu %xmm15, 240(%rsp)\n"
    "  call ixos_slab_alloc_c\n"
    "  movdqu   0(%rsp), %xmm0\n"
    "  movdqu  16(%rsp), %xmm1\n"
    "  movdqu  32(%rsp), %xmm2\n"
    "  movdqu  48(%rsp), %xmm3\n"
    "  movdqu  64(%rsp), %xmm4\n"
    "  movdqu  80(%rsp), %xmm5\n"
    "  movdqu  96(%rsp), %xmm6\n"
    "  movdqu 112(%rsp), %xmm7\n"
    "  movdqu 128(%rsp), %xmm8\n"
    "  movdqu 144(%rsp), %xmm9\n"
    "  movdqu 160(%rsp), %xmm10\n"
    "  movdqu 176(%rsp), %xmm11\n"
    "  movdqu 192(%rsp), %xmm12\n"
    "  movdqu 208(%rsp), %xmm13\n"
    "  movdqu 224(%rsp), %xmm14\n"
    "  movdqu 240(%rsp), %xmm15\n"
    "  leaq -56(%rbp), %rsp\n"
    "  popq %r11\n"
    "  popq %r10\n"
    "  popq %r9\n"
    "  popq %r8\n"
    "  popq %rcx\n"
    "  popq %rdx\n"
    "  popq %rsi\n"
    "  popq %rbp\n"
    "  ret\n"
    ".size ixos_slab_alloc, . - ixos_slab_alloc\n"
    ".popsection\n"
);

/* ==================== Boundary Multi-Slab Compaction ==================== */

typedef struct {
    uint64_t src;
    uint64_t dst;
} EvacPair;

typedef struct {
    /* Primary old region bounds (checked in O(1) before hash lookup). */
    uint64_t  old_region_base;
    uint64_t  old_region_hi;

    /* O(1) hash set of 64 KiB-aligned overflow slab bases (NULL if none). */
    uint64_t *old_extra_set;
    size_t    old_extra_mask;

    /* Dynamically growing open-addressed relocation map `(src -> dst)`. */
    EvacPair *reloc;
    size_t    reloc_cap;
    size_t    reloc_count;

    /* Dynamically growing BFS evacuation queue. */
    EvacPair *work;
    size_t    work_cap;
    size_t    work_len;

    /* Destination heap state (primary region + any overflow 64 KiB slabs). */
    uint64_t *new_extra_slabs;
    size_t    n_new_extra_slabs;
    size_t    cap_new_extra_slabs;
    uint64_t  cur_dst_base;
    uint64_t  cur_dst_bump;
    uint64_t  cur_dst_limit;
    uint64_t  extra_chain_head;
} EvacCtx;

static inline uint64_t evac_hash_slab(uint64_t sb) {
    return (sb >> 16) * 11400714819323198485ULL;
}

static inline uint64_t evac_hash_ptr(uint64_t p) {
    return (p >> 3) * 11400714819323198485ULL;
}

static bool evac_find_old_bounds(const EvacCtx *ec, uint64_t ptr,
                                 uint64_t *out_base, uint64_t *out_hi) {
    if (ptr >= ec->old_region_base && ptr < ec->old_region_hi) {
        *out_base = ec->old_region_base;
        *out_hi   = ec->old_region_hi;
        return true;
    }
    if (!ec->old_extra_set) return false;
    uint64_t sb = ptr & ~(MON_SLAB_BYTES - 1ULL);
    if (sb == 0ULL) return false;
    size_t mask = ec->old_extra_mask;
    size_t idx  = (size_t)(evac_hash_slab(sb) & (uint64_t)mask);
    for (;;) {
        uint64_t k = ec->old_extra_set[idx];
        if (k == sb) {
            *out_base = sb;
            *out_hi   = sb + MON_SLAB_BYTES;
            return true;
        }
        if (k == 0ULL) return false;
        idx = (idx + 1u) & mask;
    }
}

static bool evac_push_new_extra_slab(EvacCtx *ec, uint64_t base) {
    if (ec->n_new_extra_slabs >= ec->cap_new_extra_slabs) {
        size_t nc = (ec->cap_new_extra_slabs == 0u) ? 8u : (ec->cap_new_extra_slabs * 2u);
        uint64_t *ns = (uint64_t *)realloc(ec->new_extra_slabs, nc * sizeof(uint64_t));
        if (!ns) return false;
        ec->new_extra_slabs     = ns;
        ec->cap_new_extra_slabs = nc;
    }
    ec->new_extra_slabs[ec->n_new_extra_slabs++] = base;
    return true;
}

static bool evac_reloc_grow(EvacCtx *ec) {
    size_t new_cap = ec->reloc_cap * 2u;
    EvacPair *nt = (EvacPair *)calloc(new_cap, sizeof(EvacPair));
    if (!nt) return false;
    size_t mask = new_cap - 1u;
    for (size_t i = 0; i < ec->reloc_cap; i++) {
        if (ec->reloc[i].src != 0ULL) {
            size_t idx = (size_t)(evac_hash_ptr(ec->reloc[i].src) & (uint64_t)mask);
            while (nt[idx].src != 0ULL) idx = (idx + 1u) & mask;
            nt[idx] = ec->reloc[i];
        }
    }
    free(ec->reloc);
    ec->reloc     = nt;
    ec->reloc_cap = new_cap;
    return true;
}

static bool evac_work_push(EvacCtx *ec, uint64_t src, uint64_t dst) {
    if (ec->work_len >= ec->work_cap) {
        size_t nc = ec->work_cap * 2u;
        EvacPair *nw = (EvacPair *)realloc(ec->work, nc * sizeof(EvacPair));
        if (!nw) return false;
        ec->work     = nw;
        ec->work_cap = nc;
    }
    ec->work[ec->work_len].src = src;
    ec->work[ec->work_len].dst = dst;
    ec->work_len++;
    return true;
}

static bool evac_map_word(EvacCtx *ec, uint64_t in_w, uint64_t *out_w) {
    /* 1. Odd immediates (`Nat < 2^63` or nullary ctors) stay verbatim. */
    if (IXCC_IS_IMM(in_w)) {
        *out_w = in_w;
        return true;
    }
    /* 2. Pointers outside ALL Monitor heap regions are immortal `.rodata` in `ixosd-native`. */
    uint64_t sb = 0ULL;
    uint64_t src_hi = 0ULL;
    if (!evac_find_old_bounds(ec, in_w, &sb, &src_hi)) {
        *out_w = in_w;
        return true;
    }
    /* 3. Validate alignment and object-region bounds inside the source slab/region. */
    uint64_t off = in_w - sb;
    if ((off & 7ULL) != 0ULL || off < MON_OBJ_START || in_w + 8ULL > src_hi) {
        return false;
    }
    /* 4. Check relocation table (preserve DAG sharing & increment Perceus RC!). */
    size_t mask = ec->reloc_cap - 1u;
    size_t idx  = (size_t)(evac_hash_ptr(in_w) & (uint64_t)mask);
    for (;;) {
        uint64_t k = ec->reloc[idx].src;
        if (k == in_w) {
            uint64_t dst = ec->reloc[idx].dst;
            int32_t rc = *(int32_t *)(uintptr_t)(dst + 4ULL);
            *(int32_t *)(uintptr_t)(dst + 4ULL) = rc + 1;
            *out_w = dst;
            return true;
        }
        if (k == 0ULL) break;
        idx = (idx + 1u) & mask;
    }

    /* 5. Rehash relocation table before inserting if load >= 50%. */
    if ((ec->reloc_count + 1u) * 2u >= ec->reloc_cap) {
        if (!evac_reloc_grow(ec)) return false;
        mask = ec->reloc_cap - 1u;
        idx  = (size_t)(evac_hash_ptr(in_w) & (uint64_t)mask);
        while (ec->reloc[idx].src != 0ULL) idx = (idx + 1u) & mask;
    }

    /* 6. Decode IxCC cell header and compute exact byte footprint. */
    uint64_t hdr       = *(const uint64_t *)(uintptr_t)in_w;
    uint64_t scan      = hdr & 0xFFULL;
    uint64_t cls       = (hdr >> 8) & 0xFFULL;
    uint64_t tag       = (hdr >> 16) & 0xFFFFULL;
    uint64_t cls_bytes = ixcc_class_bytes(cls);
    uint64_t min_bytes = 0ULL;

    if (scan == 0xFFULL) {
        /* Boxed array (`0x7F01`): header + sz + cap + cap element words. */
        if (tag != 0x7F01ULL || in_w + 24ULL > src_hi) return false;
        uint64_t sz  = *(const uint64_t *)(uintptr_t)(in_w + 8ULL);
        uint64_t cap = *(const uint64_t *)(uintptr_t)(in_w + 16ULL);
        if (sz > cap || cap > (src_hi - (in_w + 24ULL)) / 8ULL) return false;
        min_bytes = 24ULL + 8ULL * cap;
    } else if (tag > 0x7EFFULL) {
        /* Packed array (`0x7F02`/`0x7F04`/`0x7F05`) or BigNat limb array (`0x7F03`). */
        if (scan != 0ULL || cls_bytes == 0ULL) return false;
        min_bytes = cls_bytes;
    } else {
        /* Standard constructor cell (`scan` pointer fields + optional unboxed tail). */
        if (in_w + 8ULL * (1ULL + scan) > src_hi) return false;
        min_bytes = 8ULL * (1ULL + scan);
    }

    uint64_t cbytes = (cls_bytes >= min_bytes) ? cls_bytes : min_bytes;
    if (cbytes == 0ULL || cbytes > src_hi - in_w) {
        return false;
    }

    /* 7. Destination bump allocation (primary region first, 64 KiB overflow fallback). */
    if (cbytes > ec->cur_dst_limit - ec->cur_dst_bump) {
        if (cbytes > (MON_SLAB_BYTES - MON_OBJ_START)) {
            return false;
        }
        void *ns = mon_raw_alloc_slab();
        if (!ns) return false;
        uint64_t nbase = (uint64_t)(uintptr_t)ns;
        if (!evac_push_new_extra_slab(ec, nbase)) {
            mon_raw_free_slab(ns);
            return false;
        }
        *(uint64_t *)ns      = ec->extra_chain_head;
        ec->extra_chain_head = nbase;
        ec->cur_dst_base     = nbase;
        ec->cur_dst_bump     = nbase + MON_OBJ_START;
        ec->cur_dst_limit    = nbase + MON_SLAB_BYTES;
    }

    uint64_t dst = ec->cur_dst_bump;
    ec->cur_dst_bump += cbytes;
    memcpy((void *)(uintptr_t)dst, (const void *)(uintptr_t)in_w, (size_t)cbytes);
    *(int32_t *)(uintptr_t)(dst + 4ULL) = 0; /* Perceus unique rc = 0 on first visit */

    ec->reloc[idx].src = in_w;
    ec->reloc[idx].dst = dst;
    ec->reloc_count++;

    if (!evac_work_push(ec, in_w, dst)) return false;
    *out_w = dst;
    return true;
}

/*
 * Evacuate the single live `DaemonState` root `*state_word` out of `G_MON_HEAP`
 * into a fresh demand-paged primary region with at least `min_headroom` contiguous
 * free bytes after the live state, releasing all dead mappings immediately.
 */
static bool mon_compact_state(uint64_t *state_word, size_t min_headroom) {
    uint64_t root = *state_word;
    size_t want_headroom =
        (min_headroom > (size_t)MON_PRIMARY_BYTES) ? min_headroom : (size_t)MON_PRIMARY_BYTES;

    size_t old_used_bound = IXCC_IS_IMM(root) ? 0u : mon_heap_approx_used();
    size_t new_region_bytes = (size_t)MON_PRIMARY_BYTES;
    if (old_used_bound <= (size_t)MON_MAX_PRIMARY_BYTES - (size_t)MON_OBJ_START &&
        want_headroom <= (size_t)MON_MAX_PRIMARY_BYTES - (size_t)MON_OBJ_START - old_used_bound) {
        size_t sum = (size_t)MON_OBJ_START + old_used_bound + want_headroom;
        size_t aligned = mon_align_up_slab(sum);
        if (aligned != 0u) new_region_bytes = aligned;
    } else {
        new_region_bytes = (size_t)MON_MAX_PRIMARY_BYTES;
    }
    if (new_region_bytes < (size_t)MON_PRIMARY_BYTES) {
        new_region_bytes = (size_t)MON_PRIMARY_BYTES;
    }

    uint8_t *new_region = (uint8_t *)mon_raw_alloc_region(new_region_bytes);
    if (!new_region && new_region_bytes > (size_t)MON_PRIMARY_BYTES) {
        new_region_bytes = (size_t)MON_PRIMARY_BYTES;
        new_region = (uint8_t *)mon_raw_alloc_region(new_region_bytes);
    }
    if (!new_region) return false;
    uint64_t new_region_base = (uint64_t)(uintptr_t)new_region;

    /* Fast path: immediate state root -> zero live cells, 1 clean primary region! */
    if (IXCC_IS_IMM(root)) {
        uint64_t *dctx = (uint64_t *)(new_region + 64);
        dctx[-6] = MON_STACK_BUDGET;
        dctx[-5] = new_region_base + MON_OBJ_START;
        dctx[-4] = new_region_base + (uint64_t)new_region_bytes;
        dctx[-3] = new_region_base;
        dctx[-2] = 0ULL;
        dctx[-1] = 0ULL;

        mon_raw_free_region(G_MON_HEAP.region, G_MON_HEAP.region_bytes);
        for (size_t i = 0; i < G_MON_HEAP.n_extra_slabs; i++) {
            mon_raw_free_slab((void *)(uintptr_t)G_MON_HEAP.extra_slabs[i]);
        }
        free(G_MON_HEAP.extra_slabs);
        G_MON_HEAP.region          = new_region;
        G_MON_HEAP.region_bytes    = new_region_bytes;
        G_MON_HEAP.extra_slabs     = NULL;
        G_MON_HEAP.n_extra_slabs   = 0u;
        G_MON_HEAP.cap_extra_slabs = 0u;
        return true;
    }

    EvacCtx ec;
    memset(&ec, 0, sizeof(ec));
    ec.old_region_base = (uint64_t)(uintptr_t)G_MON_HEAP.region;
    ec.old_region_hi   = ec.old_region_base + (uint64_t)G_MON_HEAP.region_bytes;

    if (G_MON_HEAP.n_extra_slabs > 0u) {
        size_t set_cap = 64u;
        while (set_cap < G_MON_HEAP.n_extra_slabs * 2u) set_cap *= 2u;
        ec.old_extra_set  = (uint64_t *)calloc(set_cap, sizeof(uint64_t));
        ec.old_extra_mask = set_cap - 1u;
        if (!ec.old_extra_set) {
            mon_raw_free_region(new_region, new_region_bytes);
            return false;
        }
        for (size_t i = 0; i < G_MON_HEAP.n_extra_slabs; i++) {
            uint64_t sb = G_MON_HEAP.extra_slabs[i];
            size_t idx  = (size_t)(evac_hash_slab(sb) & (uint64_t)ec.old_extra_mask);
            while (ec.old_extra_set[idx] != 0ULL) idx = (idx + 1u) & ec.old_extra_mask;
            ec.old_extra_set[idx] = sb;
        }
    }

    ec.reloc_cap = 16384u;
    ec.reloc     = (EvacPair *)calloc(ec.reloc_cap, sizeof(EvacPair));

    ec.work_cap  = 4096u;
    ec.work      = (EvacPair *)malloc(ec.work_cap * sizeof(EvacPair));

    if (!ec.reloc || !ec.work) {
        free(ec.old_extra_set);
        free(ec.reloc);
        free(ec.work);
        mon_raw_free_region(new_region, new_region_bytes);
        return false;
    }

    ec.cur_dst_base     = new_region_base;
    ec.cur_dst_bump     = new_region_base + MON_OBJ_START;
    ec.cur_dst_limit    = new_region_base + (uint64_t)new_region_bytes;
    ec.extra_chain_head = 0ULL;

    uint64_t new_root = 0ULL;
    bool ok = evac_map_word(&ec, root, &new_root);

    for (size_t qi = 0; qi < ec.work_len && ok; qi++) {
        uint64_t sp   = ec.work[qi].src;
        uint64_t dp   = ec.work[qi].dst;
        uint64_t hdr  = *(const uint64_t *)(uintptr_t)sp;
        uint64_t scan = hdr & 0xFFULL;
        uint64_t tag  = (hdr >> 16) & 0xFFFFULL;

        if (scan == 0xFFULL && tag == 0x7F01ULL) {
            uint64_t sz = *(const uint64_t *)(uintptr_t)(sp + 8ULL);
            for (uint64_t j = 0; j < sz && ok; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(sp + 24ULL + 8ULL * j);
                uint64_t nw = 0ULL;
                ok = evac_map_word(&ec, cw, &nw);
                if (ok) *(uint64_t *)(uintptr_t)(dp + 24ULL + 8ULL * j) = nw;
            }
        } else if (tag <= 0x7EFFULL) {
            for (uint64_t j = 0; j < scan && ok; j++) {
                uint64_t cw = *(const uint64_t *)(uintptr_t)(sp + 8ULL + 8ULL * j);
                uint64_t nw = 0ULL;
                ok = evac_map_word(&ec, cw, &nw);
                if (ok) *(uint64_t *)(uintptr_t)(dp + 8ULL + 8ULL * j) = nw;
            }
        }
    }

    free(ec.old_extra_set);
    free(ec.reloc);
    free(ec.work);

    if (!ok) {
        mon_raw_free_region(new_region, new_region_bytes);
        for (size_t i = 0; i < ec.n_new_extra_slabs; i++) {
            mon_raw_free_slab((void *)(uintptr_t)ec.new_extra_slabs[i]);
        }
        free(ec.new_extra_slabs);
        return false;
    }

    /* Finalize fresh IxCC context block on `new_region`. */
    uint64_t *dctx = (uint64_t *)(new_region + 64);
    dctx[-6] = MON_STACK_BUDGET;
    dctx[-5] = ec.cur_dst_bump;
    dctx[-4] = ec.cur_dst_limit;
    dctx[-3] = new_region_base;
    dctx[-2] = 0ULL;
    dctx[-1] = ec.extra_chain_head;

    /* Release old primary region + ALL old overflow slabs and swap in compacted heap. */
    mon_raw_free_region(G_MON_HEAP.region, G_MON_HEAP.region_bytes);
    for (size_t i = 0; i < G_MON_HEAP.n_extra_slabs; i++) {
        mon_raw_free_slab((void *)(uintptr_t)G_MON_HEAP.extra_slabs[i]);
    }
    free(G_MON_HEAP.extra_slabs);

    G_MON_HEAP.region          = new_region;
    G_MON_HEAP.region_bytes    = new_region_bytes;
    G_MON_HEAP.extra_slabs     = ec.new_extra_slabs;
    G_MON_HEAP.n_extra_slabs   = ec.n_new_extra_slabs;
    G_MON_HEAP.cap_extra_slabs = ec.cap_new_extra_slabs;
    *state_word                = new_root;
    return true;
}

static size_t mon_estimate_step_headroom(size_t byte_len) {
    size_t base = (size_t)MON_STEP_MIN_HEADROOM;
    if (byte_len == 0u) return base;
    /* Each `List UInt8` byte is a 24B cons cell; `IxOS.Format` passes may transiently
     * materialize up to ~4x copies before Perceus frees them. */
    size_t mul = 96u;
    size_t max_extra = (size_t)MON_MAX_PRIMARY_BYTES - base;
    size_t extra = (byte_len > max_extra / mul) ? max_extra : (byte_len * mul);
    return base + extra;
}

static void mon_heap_ensure_headroom(uint64_t *state_word, size_t need_bytes,
                                     size_t *compact_used_thresh) {
    if (need_bytes < (size_t)MON_STEP_MIN_HEADROOM) {
        need_bytes = (size_t)MON_STEP_MIN_HEADROOM;
    }
    if (G_MON_HEAP.n_extra_slabs == 0u && mon_heap_remaining() >= need_bytes) {
        return;
    }
    if (mon_compact_state(state_word, need_bytes)) {
        size_t live = mon_heap_approx_used();
        size_t next_th = (live > SIZE_MAX / 2u) ? SIZE_MAX : (live * 2u);
        *compact_used_thresh =
            (next_th > (size_t)MON_COMPACT_MIN_BYTES) ? next_th : (size_t)MON_COMPACT_MIN_BYTES;
    } else {
        fprintf(stderr,
                "[ixosd-native] WARNING: pre-step compaction failed "
                "(slabs=%zu, rem=%zu, need=%zu)\n",
                mon_heap_total_slabs(), mon_heap_remaining(), need_bytes);
    }
}

/* ==================== Monitor Heap Marshaling Helpers ==================== */

static uint64_t mon_alloc_cell(uint8_t scan, uint8_t cls, uint16_t tag) {
    uint64_t cbytes = ixcc_class_bytes((uint64_t)cls);
    if (cbytes == 0ULL || cbytes > (MON_SLAB_BYTES - MON_OBJ_START)) return 0ULL;

    uint64_t *ctx = (uint64_t *)(G_MON_HEAP.region + 64);
    uint64_t ptr  = ctx[cls];
    if (ptr != 0ULL) {
        ctx[cls] = *(const uint64_t *)(uintptr_t)ptr;
    } else {
        uint64_t bump  = ctx[-5];
        uint64_t limit = ctx[-4];
        if (bump + cbytes > limit) {
            void *ns = ixos_slab_alloc_c(4ULL);
            if (!ns) return 0ULL;
            uint64_t nbase = (uint64_t)(uintptr_t)ns;
            *(uint64_t *)ns = ctx[-1];
            ctx[-1]         = nbase;
            bump            = nbase + MON_OBJ_START;
            limit           = nbase + MON_SLAB_BYTES;
            ctx[-4]         = limit;
        }
        ptr     = bump;
        ctx[-5] = bump + cbytes;
    }
    /* Header word: scan | (cls << 8) | (tag << 16), upper 32 bits rc = 0 (unique). */
    *(uint64_t *)(uintptr_t)ptr =
        (uint64_t)scan | ((uint64_t)cls << 8) | ((uint64_t)tag << 16);
    return ptr;
}

static uint64_t mon_mk_word64(uint64_t v) {
    uint64_t p = mon_alloc_cell((uint8_t)MON_WORD64_SCAN, 3u, (uint16_t)MON_WORD64_TAG);
    if (!p) return 0ULL;
    uint64_t *c = (uint64_t *)(uintptr_t)p;
    c[1] = IXCC_IMM(v >> 32);
    c[2] = IXCC_IMM(v & 0xFFFFFFFFULL);
    return p;
}

static bool mon_read_imm(uint64_t w, uint64_t *out) {
    if (!IXCC_IS_IMM(w)) return false;
    *out = IXCC_UNIMM(w);
    return true;
}

static bool mon_read_word64(uint64_t ptr, uint64_t *out) {
    if (IXCC_IS_IMM(ptr) || ptr == 0ULL || (ptr & 7ULL) != 0ULL) return false;
    const uint64_t *c = (const uint64_t *)(uintptr_t)ptr;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    if (scan != (uint64_t)MON_WORD64_SCAN || tag != (uint64_t)MON_WORD64_TAG) return false;
    if (!IXCC_IS_IMM(c[1]) || !IXCC_IS_IMM(c[2])) return false;
    uint64_t hi = IXCC_UNIMM(c[1]) & 0xFFFFFFFFULL;
    uint64_t lo = IXCC_UNIMM(c[2]) & 0xFFFFFFFFULL;
    *out = (hi << 32) | lo;
    return true;
}

/* Build `List UInt8` in reverse order: O(len) time, O(1) C stack. Returns 0 on OOM. */
static uint64_t mon_mk_bytes_list(const uint8_t *buf, size_t len) {
    uint64_t cur = IXCC_LIST_NIL;
    if (!buf || len == 0u) return cur;
    for (size_t i = len; i > 0u; i--) {
        uint64_t node = mon_alloc_cell(2u, 3u, (uint16_t)IXCC_LIST_CONS_TAG);
        if (!node) return 0ULL;
        uint64_t *c = (uint64_t *)(uintptr_t)node;
        c[1] = IXCC_IMM((uint64_t)buf[i - 1u]);
        c[2] = cur;
        cur  = node;
    }
    return cur;
}

/* Read `List UInt8` into a freshly `malloc`'d NUL-terminated buffer (`O(1)` stack). */
static bool mon_read_bytes_list(uint64_t list_word, uint8_t **out_buf, size_t *out_len) {
    size_t len   = 0u;
    uint64_t cur = list_word;
    while (cur != IXCC_LIST_NIL) {
        if (IXCC_IS_IMM(cur) || cur == 0ULL || (cur & 7ULL) != 0ULL) return false;
        const uint64_t *c = (const uint64_t *)(uintptr_t)cur;
        uint64_t hdr  = c[0];
        uint64_t scan = hdr & 0xFFULL;
        uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
        if (scan != 2ULL || tag != (uint64_t)IXCC_LIST_CONS_TAG) return false;
        if (!IXCC_IS_IMM(c[1])) return false;
        len++;
        cur = c[2];
    }
    uint8_t *buf = (uint8_t *)malloc(len + 1u);
    if (!buf) return false;
    cur = list_word;
    for (size_t i = 0u; i < len; i++) {
        const uint64_t *c = (const uint64_t *)(uintptr_t)cur;
        buf[i] = (uint8_t)(IXCC_UNIMM(c[1]) & 0xFFULL);
        cur    = c[2];
    }
    buf[len] = 0u;
    *out_buf = buf;
    *out_len = len;
    return true;
}

static inline void store64_le(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
    p[4] = (uint8_t)((v >> 32) & 0xFFu);
    p[5] = (uint8_t)((v >> 40) & 0xFFu);
    p[6] = (uint8_t)((v >> 48) & 0xFFu);
    p[7] = (uint8_t)((v >> 56) & 0xFFu);
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

/* Exact mirror of `IxOSCompile.parseDigestHex?` / `IxOSDaemon.parseDigestHex?`:
 * optional 0x/0X prefix followed by 64 hex chars parsed as 4 big-endian u64 words. */
static bool parse_digest_hex64(const char *raw, uint64_t out[4]) {
    if (!raw || !out) return false;
    const char *s = raw;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) s += 2;
    if (strlen(s) != 64u) return false;
    for (int wi = 0; wi < 4; wi++) {
        uint64_t acc = 0ULL;
        for (int j = 0; j < 16; j++) {
            int nib = hex_nibble(s[wi * 16 + j]);
            if (nib < 0) return false;
            acc = (acc << 4) | (uint64_t)nib;
        }
        out[wi] = acc;
    }
    return true;
}

/* ==================== Event Constructors (`MON_EV_*`) ==================== */

static uint64_t mon_mk_init_cfg(uint64_t num_cores, uint64_t num_slabs,
                                uint64_t sip_quota, bool dev_unsigned,
                                uint64_t window_base, uint64_t pool_base,
                                const uint64_t pinned_vk[4]) {
    uint64_t w_win  = mon_mk_word64(window_base);
    uint64_t w_pool = mon_mk_word64(pool_base);
    uint64_t w_vk0  = mon_mk_word64(pinned_vk[0]);
    uint64_t w_vk1  = mon_mk_word64(pinned_vk[1]);
    uint64_t w_vk2  = mon_mk_word64(pinned_vk[2]);
    uint64_t w_vk3  = mon_mk_word64(pinned_vk[3]);
    if (!w_win || !w_pool || !w_vk0 || !w_vk1 || !w_vk2 || !w_vk3) return 0ULL;
    uint64_t p = mon_alloc_cell((uint8_t)MON_INIT_CFG_SCAN, 11u, (uint16_t)MON_INIT_CFG_TAG);
    if (!p) return 0ULL;
    uint64_t *c = (uint64_t *)(uintptr_t)p;
    c[1]  = IXCC_IMM(num_cores);
    c[2]  = IXCC_IMM(num_slabs);
    c[3]  = IXCC_IMM(sip_quota);
    c[4]  = IXCC_IMM(dev_unsigned ? 1ULL : 0ULL);
    c[5]  = w_win;
    c[6]  = w_pool;
    c[7]  = w_vk0;
    c[8]  = w_vk1;
    c[9]  = w_vk2;
    c[10] = w_vk3;
    return p;
}

static uint64_t mon_mk_ev_rpc(const IxosTenderReq *req) {
    uint64_t w_req = mon_mk_word64(req->req_id);
    uint64_t w_a0  = mon_mk_word64(req->a0);
    uint64_t w_a1  = mon_mk_word64(req->a1);
    uint64_t w_a2  = mon_mk_word64(req->a2);
    uint64_t w_a3  = mon_mk_word64(req->a3);
    uint64_t w_a4  = mon_mk_word64(req->a4);
    uint64_t w_a5  = mon_mk_word64(req->a5);
    uint64_t w_pay = mon_mk_bytes_list(req->payload, req->payload_len);
    if (!w_req || !w_a0 || !w_a1 || !w_a2 || !w_a3 || !w_a4 || !w_a5 || !w_pay) {
        return 0ULL;
    }
    uint64_t p = mon_alloc_cell((uint8_t)MON_EV_RPC_SCAN, 12u, (uint16_t)MON_EV_RPC);
    if (!p) return 0ULL;
    uint64_t *c = (uint64_t *)(uintptr_t)p;
    c[1]  = w_req;
    c[2]  = IXCC_IMM((uint64_t)req->kind);
    c[3]  = IXCC_IMM(req->core_id);
    c[4]  = IXCC_IMM(req->sip_id);
    c[5]  = w_a0;
    c[6]  = w_a1;
    c[7]  = w_a2;
    c[8]  = w_a3;
    c[9]  = w_a4;
    c[10] = w_a5;
    c[11] = w_pay;
    return p;
}

static uint64_t mon_mk_ev_file_res(bool ok, const uint8_t *bytes, size_t len) {
    uint64_t w_bytes = mon_mk_bytes_list(bytes, len);
    if (!w_bytes) return 0ULL;
    uint64_t p = mon_alloc_cell((uint8_t)MON_EV_FILE_SCAN, 3u, (uint16_t)MON_EV_FILE_RES);
    if (!p) return 0ULL;
    uint64_t *c = (uint64_t *)(uintptr_t)p;
    c[1] = IXCC_IMM(ok ? 1ULL : 0ULL);
    c[2] = w_bytes;
    return p;
}

static uint64_t mon_mk_ev_blake3_res(const uint64_t w[4]) {
    uint64_t w0 = mon_mk_word64(w[0]);
    uint64_t w1 = mon_mk_word64(w[1]);
    uint64_t w2 = mon_mk_word64(w[2]);
    uint64_t w3 = mon_mk_word64(w[3]);
    if (!w0 || !w1 || !w2 || !w3) return 0ULL;
    uint64_t p = mon_alloc_cell((uint8_t)MON_EV_BLAKE3_SCAN, 5u, (uint16_t)MON_EV_BLAKE3_RES);
    if (!p) return 0ULL;
    uint64_t *c = (uint64_t *)(uintptr_t)p;
    c[1] = w0;
    c[2] = w1;
    c[3] = w2;
    c[4] = w3;
    return p;
}

static uint64_t mon_mk_ev_loadbase_res(uint64_t load_base) {
    uint64_t w_lb = mon_mk_word64(load_base);
    if (!w_lb) return 0ULL;
    uint64_t p = mon_alloc_cell((uint8_t)MON_EV_LOADBASE_SCAN, 2u,
                                (uint16_t)MON_EV_LOADBASE_RES);
    if (!p) return 0ULL;
    uint64_t *c = (uint64_t *)(uintptr_t)p;
    c[1] = w_lb;
    return p;
}

static uint64_t mon_mk_ev_map_res(bool ok) {
    uint64_t p = mon_alloc_cell((uint8_t)MON_EV_MAP_SCAN, 2u, (uint16_t)MON_EV_MAP_RES);
    if (!p) return 0ULL;
    uint64_t *c = (uint64_t *)(uintptr_t)p;
    c[1] = IXCC_IMM(ok ? 1ULL : 0ULL);
    return p;
}

static uint64_t mon_mk_ev_prepare_res(bool ok) {
    uint64_t p = mon_alloc_cell((uint8_t)MON_EV_PREPARE_SCAN, 2u, (uint16_t)MON_EV_PREPARE_RES);
    if (!p) return 0ULL;
    uint64_t *c = (uint64_t *)(uintptr_t)p;
    c[1] = IXCC_IMM(ok ? 1ULL : 0ULL);
    return p;
}

static uint64_t mon_mk_ev_verify_proof_res(bool ok) {
    uint64_t p = mon_alloc_cell((uint8_t)MON_EV_VERIFY_PROOF_SCAN, 2u,
                                (uint16_t)MON_EV_VERIFY_PROOF_RES);
    if (!p) return 0ULL;
    uint64_t *c = (uint64_t *)(uintptr_t)p;
    c[1] = IXCC_IMM(ok ? 1ULL : 0ULL);
    return p;
}

/* ==================== Hardware Effects & File I/O ==================== */

static bool mon_exec_effects(uint64_t list_word) {
    uint64_t cur = list_word;
    while (cur != IXCC_LIST_NIL) {
        if (IXCC_IS_IMM(cur) || cur == 0ULL || (cur & 7ULL) != 0ULL) return false;
        const uint64_t *node = (const uint64_t *)(uintptr_t)cur;
        if ((node[0] & 0xFFULL) != 2ULL ||
            ((node[0] >> 16) & 0xFFFFULL) != (uint64_t)IXCC_LIST_CONS_TAG) {
            return false;
        }
        uint64_t eff = node[1];
        cur          = node[2];

        if (IXCC_IS_IMM(eff) || eff == 0ULL || (eff & 7ULL) != 0ULL) return false;
        const uint64_t *ec = (const uint64_t *)(uintptr_t)eff;
        uint64_t escan = ec[0] & 0xFFULL;
        uint64_t etag  = (ec[0] >> 16) & 0xFFFFULL;

        if (etag == (uint64_t)MON_EFF_SLAB_PROTECT) {
            uint64_t slab_idx = 0, prot_mode = 0, scrub = 0;
            if (escan != 3ULL ||
                !mon_read_imm(ec[1], &slab_idx) ||
                !mon_read_imm(ec[2], &prot_mode) ||
                !mon_read_imm(ec[3], &scrub)) {
                return false;
            }
            ixos_tender_slab_protect_c(slab_idx, prot_mode, scrub != 0ULL);
        } else if (etag == (uint64_t)MON_EFF_SET_FS_HOLDER) {
            uint64_t has_holder = 0, sip_id = 0;
            if (escan != 2ULL ||
                !mon_read_imm(ec[1], &has_holder) ||
                !mon_read_imm(ec[2], &sip_id)) {
                return false;
            }
            ixos_tender_set_fs_holder_c(has_holder != 0ULL, sip_id);
        } else if (etag == (uint64_t)MON_EFF_DESTROY_SIP) {
            uint64_t sip_id = 0;
            if (escan != 1ULL || !mon_read_imm(ec[1], &sip_id)) return false;
            ixos_tender_destroy_sip_c(sip_id);
        } else if (etag == (uint64_t)MON_EFF_SET_NET_HOLDER) {
            uint64_t has_holder = 0, sip_id = 0;
            if (escan != 2ULL ||
                !mon_read_imm(ec[1], &has_holder) ||
                !mon_read_imm(ec[2], &sip_id)) {
                return false;
            }
            ixos_tender_set_net_holder_c(has_holder != 0ULL, sip_id);
        } else if (etag == (uint64_t)MON_EFF_SET_GPU_HOLDER) {
            uint64_t has_holder = 0, sip_id = 0;
            if (escan != 2ULL ||
                !mon_read_imm(ec[1], &has_holder) ||
                !mon_read_imm(ec[2], &sip_id)) {
                return false;
            }
            ixos_tender_set_gpu_holder_c((int)(has_holder != 0ULL), sip_id);
        } else {
            return false;
        }
    }
    return true;
}

static bool mon_read_file_all(const char *path, uint8_t **out_buf, size_t *out_len,
                              int *out_errno) {
    *out_buf = NULL;
    *out_len = 0u;
    if (out_errno) *out_errno = 0;

    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        if (out_errno) *out_errno = errno;
        return false;
    }

    struct stat st;
    if (fstat(fd, &st) != 0) {
        int e = errno;
        close(fd);
        if (out_errno) *out_errno = e;
        return false;
    }
    if (S_ISDIR(st.st_mode)) {
        close(fd);
        if (out_errno) *out_errno = EISDIR;
        return false;
    }

    size_t cap = 4096u;
    if (S_ISREG(st.st_mode) && st.st_size > 0) {
        if ((uint64_t)st.st_size > MON_MAX_FILE_BYTES) {
            close(fd);
            if (out_errno) *out_errno = EFBIG;
            return false;
        }
        cap = (size_t)st.st_size;
    }

    uint8_t *buf = (uint8_t *)malloc(cap > 0u ? cap : 1u);
    if (!buf) {
        close(fd);
        if (out_errno) *out_errno = ENOMEM;
        return false;
    }

    size_t len = 0u;
    for (;;) {
        if (len == cap) {
            if ((uint64_t)cap >= MON_MAX_FILE_BYTES) {
                free(buf);
                close(fd);
                if (out_errno) *out_errno = EFBIG;
                return false;
            }
            size_t ncap = cap * 2u;
            if (ncap < 4096u) ncap = 4096u;
            if ((uint64_t)ncap > MON_MAX_FILE_BYTES) ncap = (size_t)MON_MAX_FILE_BYTES;
            uint8_t *nb = (uint8_t *)realloc(buf, ncap);
            if (!nb) {
                free(buf);
                close(fd);
                if (out_errno) *out_errno = ENOMEM;
                return false;
            }
            buf = nb;
            cap = ncap;
        }
        ssize_t n = read(fd, buf + len, cap - len);
        if (n < 0) {
            if (errno == EINTR) continue;
            int e = errno;
            free(buf);
            close(fd);
            if (out_errno) *out_errno = e;
            return false;
        }
        if (n == 0) break;
        len += (size_t)n;
    }

    close(fd);
    *out_buf = buf;
    *out_len = len;
    return true;
}

/* ==================== Monitor Reactor Thread ==================== */

typedef struct {
    uint64_t    num_cores;
    uint64_t    num_slabs;
    uint64_t    sip_quota;
    bool        dev_unsigned;
    uint64_t    window_base;
    uint64_t    pool_base;
    uint64_t    pinned_vk[4];
    const char *socket_path;
    int         exit_code;
} MonitorThreadArgs;

static void *monitor_thread_main(void *arg) {
    MonitorThreadArgs *cfg = (MonitorThreadArgs *)arg;
    cfg->exit_code = 1;

    /* 1. Initialize primary demand-paged Monitor heap region via `cx_init`. */
    uint8_t *region = (uint8_t *)mon_raw_alloc_region((size_t)MON_PRIMARY_BYTES);
    if (!region) {
        fprintf(stderr, "[ixosd-native] FATAL: failed to allocate initial Monitor region\n");
        return NULL;
    }
    G_MON_HEAP.region       = region;
    G_MON_HEAP.region_bytes = (size_t)MON_PRIMARY_BYTES;

    uint64_t ist = ixos_call_ixcc_init((uint64_t)(uintptr_t)&ixos_mon_cx_init,
                                       (uint64_t)(uintptr_t)G_MON_HEAP.region,
                                       (uint64_t)G_MON_HEAP.region_bytes,
                                       MON_STACK_BUDGET);
    if (ist != 0ULL) {
        fprintf(stderr, "[ixosd-native] FATAL: cx_init failed (status=%" PRIu64 ")\n", ist);
        return NULL;
    }

    /* 2. Construct `NativeInitCfg` and invoke `nativeMonitorInit`. */
    uint64_t cfg_word = mon_mk_init_cfg(cfg->num_cores, cfg->num_slabs, cfg->sip_quota,
                                        cfg->dev_unsigned, cfg->window_base, cfg->pool_base,
                                        cfg->pinned_vk);
    if (!cfg_word) {
        fprintf(stderr, "[ixosd-native] FATAL: OOM marshaling NativeInitCfg\n");
        return NULL;
    }

    *(uint64_t *)(G_MON_HEAP.region + 16ULL) = MON_STACK_BUDGET;
    uint64_t init_args[4] = { cfg_word, 0ULL, 0ULL, 0ULL };
    uint64_t state_word   = 0ULL;
    uint64_t st = ixos_call_ixcc_pure((uint64_t)(uintptr_t)&ixos_mon_init,
                                      (uint64_t)(uintptr_t)G_MON_HEAP.region,
                                      init_args, &state_word);
    if (st != 0ULL) {
        fprintf(stderr, "[ixosd-native] FATAL: nativeMonitorInit trapped (status=%" PRIu64 ")\n",
                st);
        return NULL;
    }

    printf("[ixosd-native] ready: cores=%" PRIu64 " slabs=%" PRIu64
           " (64 KiB each) socket=%s (self-hosted IxCC Monitor, zero Lean runtime)\n",
           cfg->num_cores, cfg->num_slabs, cfg->socket_path);
    fflush(stdout);

    /* 3. Main Monitor RPC reactor loop. */
    size_t compact_used_thresh = (size_t)MON_COMPACT_MIN_BYTES;
    bool running = true;

    while (running) {
        IxosTenderReq req;
        memset(&req, 0, sizeof(req));
        ixos_tender_next_req_c(&req);

        uint64_t active_req_id = req.req_id;
        mon_heap_ensure_headroom(&state_word, mon_estimate_step_headroom(req.payload_len),
                                 &compact_used_thresh);
        uint64_t ev_word = mon_mk_ev_rpc(&req);
        free(req.payload);
        req.payload = NULL;

        if (!ev_word) {
            fprintf(stderr, "[ixosd-native] FATAL: OOM marshaling RPC kind=%u\n", req.kind);
            ixos_tender_reply_c(active_req_id, -12LL, 0ULL, 0ULL, 0ULL, "ERR monitor OOM", false);
            return NULL;
        }

        /* Inner continuation loop for multi-step host I/O actions (`READ_FILE`, `BLAKE3`, etc.). */
        for (;;) {
            *(uint64_t *)(G_MON_HEAP.region + 16ULL) = MON_STACK_BUDGET;
            uint64_t step_args[4] = { state_word, ev_word, 0ULL, 0ULL };
            uint64_t res_word     = 0ULL;
            st = ixos_call_ixcc_pure((uint64_t)(uintptr_t)&ixos_mon_step,
                                     (uint64_t)(uintptr_t)G_MON_HEAP.region,
                                     step_args, &res_word);
            if (st != 0ULL) {
                fprintf(stderr,
                        "[ixosd-native] FATAL: nativeMonitorStep trapped (status=%" PRIu64
                        ", slabs=%zu, rem=%zu, region=%zu, kind=%u)\n",
                        st, mon_heap_total_slabs(), mon_heap_remaining(),
                        G_MON_HEAP.region_bytes, req.kind);
                ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                    "ERR monitor trap", false);
                return NULL;
            }

            /* Decode `NativeStepRes { state, effects, action }` (tag=0, scan=3). */
            if (IXCC_IS_IMM(res_word) || res_word == 0ULL || (res_word & 7ULL) != 0ULL) {
                fprintf(stderr, "[ixosd-native] FATAL: invalid NativeStepRes pointer\n");
                ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                    "ERR bad step result", false);
                return NULL;
            }
            const uint64_t *rc = (const uint64_t *)(uintptr_t)res_word;
            if ((rc[0] & 0xFFULL) != (uint64_t)MON_STEP_RES_SCAN ||
                ((rc[0] >> 16) & 0xFFFFULL) != (uint64_t)MON_STEP_RES_TAG) {
                fprintf(stderr, "[ixosd-native] FATAL: malformed NativeStepRes header\n");
                ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                    "ERR malformed step result", false);
                return NULL;
            }

            state_word           = rc[1];
            uint64_t effects_w   = rc[2];
            uint64_t action_w    = rc[3];

            /* Execute hardware side effects in exact order before handling `NativeAction`. */
            if (!mon_exec_effects(effects_w)) {
                fprintf(stderr, "[ixosd-native] FATAL: malformed HwEffect list\n");
                ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                    "ERR bad hw effect", false);
                return NULL;
            }

            if (IXCC_IS_IMM(action_w) || action_w == 0ULL || (action_w & 7ULL) != 0ULL) {
                fprintf(stderr, "[ixosd-native] FATAL: invalid NativeAction pointer\n");
                ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                    "ERR bad action", false);
                return NULL;
            }
            const uint64_t *ac = (const uint64_t *)(uintptr_t)action_w;
            uint64_t ascan = ac[0] & 0xFFULL;
            uint64_t atag  = (ac[0] >> 16) & 0xFFFFULL;

            if (atag == (uint64_t)MON_ACT_REPLY) {
                uint64_t r_req_id = 0, err_neg = 0, status_mag = 0;
                uint64_t r0 = 0, r1 = 0, r2 = 0, wake = 0, stop = 0;
                uint8_t *text_buf = NULL;
                size_t   text_len = 0u;
                if (ascan != 9ULL ||
                    !mon_read_word64(ac[1], &r_req_id) ||
                    !mon_read_imm(ac[2], &err_neg) ||
                    !mon_read_imm(ac[3], &status_mag) ||
                    !mon_read_word64(ac[4], &r0) ||
                    !mon_read_word64(ac[5], &r1) ||
                    !mon_read_word64(ac[6], &r2) ||
                    !mon_read_bytes_list(ac[7], &text_buf, &text_len) ||
                    !mon_read_imm(ac[8], &wake) ||
                    !mon_read_imm(ac[9], &stop)) {
                    free(text_buf);
                    fprintf(stderr, "[ixosd-native] FATAL: malformed MON_ACT_REPLY\n");
                    ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                        "ERR bad reply", false);
                    return NULL;
                }
                int64_t status = (err_neg != 0ULL)
                                     ? -(int64_t)status_mag
                                     : (int64_t)status_mag;
                ixos_tender_reply_c(r_req_id, status, r0, r1, r2,
                                    (const char *)text_buf, wake != 0ULL);
                free(text_buf);

                if (stop != 0ULL) {
                    running = false;
                } else {
                    size_t used = mon_heap_approx_used();
                    if (G_MON_HEAP.n_extra_slabs > 0u ||
                        mon_heap_remaining() < (size_t)MON_STEP_MIN_HEADROOM ||
                        used >= compact_used_thresh) {
                        if (mon_compact_state(&state_word, (size_t)MON_PRIMARY_BYTES)) {
                            size_t live = mon_heap_approx_used();
                            size_t next_th = (live > SIZE_MAX / 2u) ? SIZE_MAX : (live * 2u);
                            compact_used_thresh =
                                (next_th > (size_t)MON_COMPACT_MIN_BYTES)
                                    ? next_th
                                    : (size_t)MON_COMPACT_MIN_BYTES;
                        } else {
                            fprintf(stderr,
                                    "[ixosd-native] WARNING: boundary compaction failed "
                                    "(slabs=%zu, used=%zu); deferring\n",
                                    mon_heap_total_slabs(), used);
                            compact_used_thresh =
                                (used > SIZE_MAX / 2u) ? SIZE_MAX : (used * 2u);
                        }
                    }
                }
                break;

            } else if (atag == (uint64_t)MON_ACT_READ_FILE) {
                uint8_t *path_buf = NULL;
                size_t   path_len = 0u;
                if (ascan != 1ULL || !mon_read_bytes_list(ac[1], &path_buf, &path_len)) {
                    free(path_buf);
                    fprintf(stderr, "[ixosd-native] FATAL: malformed MON_ACT_READ_FILE\n");
                    ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                        "ERR bad read action", false);
                    return NULL;
                }
                uint8_t *file_buf = NULL;
                size_t   file_len = 0u;
                int      file_err = 0;
                bool     fok      = mon_read_file_all((const char *)path_buf,
                                                      &file_buf, &file_len, &file_err);
                free(path_buf);
                if (fok) {
                    mon_heap_ensure_headroom(&state_word, mon_estimate_step_headroom(file_len),
                                             &compact_used_thresh);
                    ev_word = mon_mk_ev_file_res(true, file_buf, file_len);
                } else {
                    const char *emsg = strerror(file_err);
                    size_t elen = emsg ? strlen(emsg) : 0u;
                    mon_heap_ensure_headroom(&state_word, mon_estimate_step_headroom(elen),
                                             &compact_used_thresh);
                    ev_word = mon_mk_ev_file_res(false, (const uint8_t *)emsg, elen);
                }
                free(file_buf);
                if (!ev_word) {
                    fprintf(stderr, "[ixosd-native] FATAL: OOM marshaling MON_EV_FILE_RES\n");
                    ixos_tender_reply_c(active_req_id, -12LL, 0ULL, 0ULL, 0ULL,
                                        "ERR monitor OOM", false);
                    return NULL;
                }

            } else if (atag == (uint64_t)MON_ACT_BLAKE3) {
                uint8_t *in_buf = NULL;
                size_t   in_len = 0u;
                if (ascan != 1ULL || !mon_read_bytes_list(ac[1], &in_buf, &in_len)) {
                    free(in_buf);
                    fprintf(stderr, "[ixosd-native] FATAL: malformed MON_ACT_BLAKE3\n");
                    ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                        "ERR bad blake3 action", false);
                    return NULL;
                }
                uint8_t digest[32];
                ixos_blake3_256(in_buf, in_len, digest);
                free(in_buf);
                uint64_t w[4];
                memcpy(w, digest, sizeof(w));
                mon_heap_ensure_headroom(&state_word, (size_t)MON_STEP_MIN_HEADROOM,
                                         &compact_used_thresh);
                ev_word = mon_mk_ev_blake3_res(w);
                if (!ev_word) {
                    fprintf(stderr, "[ixosd-native] FATAL: OOM marshaling MON_EV_BLAKE3_RES\n");
                    ixos_tender_reply_c(active_req_id, -12LL, 0ULL, 0ULL, 0ULL,
                                        "ERR monitor OOM", false);
                    return NULL;
                }

            } else if (atag == (uint64_t)MON_ACT_NEXT_LOADBASE) {
                if (ascan != 1ULL) {
                    fprintf(stderr, "[ixosd-native] FATAL: malformed MON_ACT_NEXT_LOADBASE\n");
                    ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                        "ERR bad loadbase action", false);
                    return NULL;
                }
                uint64_t lb = ixos_tender_next_load_base_c();
                mon_heap_ensure_headroom(&state_word, (size_t)MON_STEP_MIN_HEADROOM,
                                         &compact_used_thresh);
                ev_word = mon_mk_ev_loadbase_res(lb);
                if (!ev_word) {
                    fprintf(stderr, "[ixosd-native] FATAL: OOM marshaling MON_EV_LOADBASE_RES\n");
                    ixos_tender_reply_c(active_req_id, -12LL, 0ULL, 0ULL, 0ULL,
                                        "ERR monitor OOM", false);
                    return NULL;
                }

            } else if (atag == (uint64_t)MON_ACT_MAP_MODULE) {
                uint64_t load_base = 0ULL;
                uint8_t *text_buf  = NULL;
                size_t   text_len  = 0u;
                uint8_t *ro_buf    = NULL;
                size_t   ro_len    = 0u;
                if (ascan != 3ULL ||
                    !mon_read_word64(ac[1], &load_base) ||
                    !mon_read_bytes_list(ac[2], &text_buf, &text_len) ||
                    !mon_read_bytes_list(ac[3], &ro_buf, &ro_len)) {
                    free(text_buf);
                    free(ro_buf);
                    fprintf(stderr, "[ixosd-native] FATAL: malformed MON_ACT_MAP_MODULE\n");
                    ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                        "ERR bad map action", false);
                    return NULL;
                }
                bool mok = ixos_tender_map_module_c(load_base, text_buf, text_len,
                                                    ro_buf, ro_len);
                free(text_buf);
                free(ro_buf);
                mon_heap_ensure_headroom(&state_word, (size_t)MON_STEP_MIN_HEADROOM,
                                         &compact_used_thresh);
                ev_word = mon_mk_ev_map_res(mok);
                if (!ev_word) {
                    fprintf(stderr, "[ixosd-native] FATAL: OOM marshaling MON_EV_MAP_RES\n");
                    ixos_tender_reply_c(active_req_id, -12LL, 0ULL, 0ULL, 0ULL,
                                        "ERR monitor OOM", false);
                    return NULL;
                }

            } else if (atag == (uint64_t)MON_ACT_PREPARE_SIP) {
                uint64_t sip_id = 0, entry_addr = 0, init_addr = 0, region_base = 0;
                uint64_t stack_size = 0, a0 = 0, a1 = 0, a2 = 0, a3 = 0, a4 = 0;
                uint64_t entry_kind = 0;
                uint8_t *blob_buf   = NULL;
                size_t   blob_len   = 0u;
                if (ascan != 12ULL ||
                    !mon_read_imm(ac[1], &sip_id) ||
                    !mon_read_word64(ac[2], &entry_addr) ||
                    !mon_read_word64(ac[3], &init_addr) ||
                    !mon_read_word64(ac[4], &region_base) ||
                    !mon_read_imm(ac[5], &stack_size) ||
                    !mon_read_word64(ac[6], &a0) ||
                    !mon_read_word64(ac[7], &a1) ||
                    !mon_read_word64(ac[8], &a2) ||
                    !mon_read_word64(ac[9], &a3) ||
                    !mon_read_word64(ac[10], &a4) ||
                    !mon_read_imm(ac[11], &entry_kind) ||
                    !mon_read_bytes_list(ac[12], &blob_buf, &blob_len)) {
                    free(blob_buf);
                    fprintf(stderr, "[ixosd-native] FATAL: malformed MON_ACT_PREPARE_SIP\n");
                    ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                        "ERR bad prepare action", false);
                    return NULL;
                }
                uint64_t st_base = ixos_tender_prepare_sip_c(
                    sip_id, entry_addr, init_addr, region_base, stack_size,
                    a0, a1, a2, a3, a4, entry_kind, (const char *)blob_buf);
                free(blob_buf);
                mon_heap_ensure_headroom(&state_word, (size_t)MON_STEP_MIN_HEADROOM,
                                         &compact_used_thresh);
                ev_word = mon_mk_ev_prepare_res(st_base != 0ULL);
                if (!ev_word) {
                    fprintf(stderr, "[ixosd-native] FATAL: OOM marshaling MON_EV_PREPARE_RES\n");
                    ixos_tender_reply_c(active_req_id, -12LL, 0ULL, 0ULL, 0ULL,
                                        "ERR monitor OOM", false);
                    return NULL;
                }

            } else if (atag == (uint64_t)MON_ACT_VERIFY_PROOF) {
                uint64_t proof_tag = 0ULL;
                uint64_t ch_w[4]   = { 0ULL, 0ULL, 0ULL, 0ULL };
                uint64_t vk_w[4]   = { 0ULL, 0ULL, 0ULL, 0ULL };
                uint8_t *claim_buf = NULL;
                size_t   claim_len = 0u;
                uint8_t *proof_buf = NULL;
                size_t   proof_len = 0u;
                if (ascan != 11ULL ||
                    !mon_read_imm(ac[1], &proof_tag) ||
                    !mon_read_word64(ac[2], &ch_w[0]) ||
                    !mon_read_word64(ac[3], &ch_w[1]) ||
                    !mon_read_word64(ac[4], &ch_w[2]) ||
                    !mon_read_word64(ac[5], &ch_w[3]) ||
                    !mon_read_word64(ac[6], &vk_w[0]) ||
                    !mon_read_word64(ac[7], &vk_w[1]) ||
                    !mon_read_word64(ac[8], &vk_w[2]) ||
                    !mon_read_word64(ac[9], &vk_w[3]) ||
                    !mon_read_bytes_list(ac[10], &claim_buf, &claim_len) ||
                    !mon_read_bytes_list(ac[11], &proof_buf, &proof_len)) {
                    free(claim_buf);
                    free(proof_buf);
                    fprintf(stderr, "[ixosd-native] FATAL: malformed MON_ACT_VERIFY_PROOF\n");
                    ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                        "ERR bad verify proof action", false);
                    return NULL;
                }
                bool vok = false;
                if (proof_tag == 1ULL) {
                    /* .recheckCert: strict RFC 8032 Ed25519 attestation over
                     * "IXOS-RECHECK-V1" || vk_le32 || codeHash_le32 || claim. */
                    uint8_t ch32[32];
                    uint8_t pub32[32];
                    for (int wi = 0; wi < 4; wi++) {
                        store64_le(ch32 + 8 * wi, ch_w[wi]);
                        store64_le(pub32 + 8 * wi, vk_w[wi]);
                    }
                    if (claim_len >= 32u && proof_len == 64u &&
                        memcmp(claim_buf, ch32, 32u) == 0) {
                        static const uint8_t DOMAIN[15] = {
                            'I','X','O','S','-','R','E','C','H','E','C','K','-','V','1'
                        };
                        const size_t prefix_len = sizeof(DOMAIN) + 32u + 32u;
                        if (claim_len <= SIZE_MAX - prefix_len) {
                            size_t msg_len = prefix_len + claim_len;
                            uint8_t *msg = (uint8_t *)malloc(msg_len);
                            if (msg) {
                                memcpy(msg, DOMAIN, sizeof(DOMAIN));
                                memcpy(msg + sizeof(DOMAIN), pub32, 32u);
                                memcpy(msg + sizeof(DOMAIN) + 32u, ch32, 32u);
                                memcpy(msg + prefix_len, claim_buf, claim_len);
                                vok = ixos_ed25519_verify(pub32, msg, msg_len, proof_buf);
                                free(msg);
                            }
                        }
                    }
                } else {
                    /* .starkProof (proof_tag == 2) or unknown tag: strictly fail closed
                     * in static zero-libc ixosd-native when no STARK verifier is attached. */
                    vok = false;
                }
                free(claim_buf);
                free(proof_buf);
                mon_heap_ensure_headroom(&state_word, (size_t)MON_STEP_MIN_HEADROOM,
                                         &compact_used_thresh);
                ev_word = mon_mk_ev_verify_proof_res(vok);
                if (!ev_word) {
                    fprintf(stderr,
                            "[ixosd-native] FATAL: OOM marshaling MON_EV_VERIFY_PROOF_RES\n");
                    ixos_tender_reply_c(active_req_id, -12LL, 0ULL, 0ULL, 0ULL,
                                        "ERR monitor OOM", false);
                    return NULL;
                }

            } else {
                fprintf(stderr,
                        "[ixosd-native] FATAL: unknown NativeAction tag=%" PRIu64 "\n", atag);
                ixos_tender_reply_c(active_req_id, -5LL, 0ULL, 0ULL, 0ULL,
                                    "ERR unknown action", false);
                return NULL;
            }
        }
    }

    cfg->exit_code = 0;
    return NULL;
}

/* ==================== CLI Parsing & Process Entry Point ==================== */

static bool parse_u64_strict(const char *s, uint64_t *out) {
    if (!s || s[0] < '0' || s[0] > '9') return false;
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || !end || *end != '\0') return false;
    *out = (uint64_t)v;
    return true;
}

int main(int argc, char **argv) {
    uint64_t    num_cores    = ixos_tender_nproc_c();
    if (num_cores < 1ULL) num_cores = 1ULL;
    uint64_t    num_slabs    = 256ULL;
    uint64_t    sip_quota    = 16ULL;
    uint64_t    fuel_quantum = 4096ULL;
    const char *socket_path  = "/tmp/ixosd.sock";
    const char *store_dir    = "";
    const char *mount_dir    = "";
    bool        mount_ro     = false;
    const char *gpu_dev      = "";
    bool        net_enabled  = false;
    bool        net_allow_external = false;
    uint64_t    net_port_min = 1ULL;
    uint64_t    net_port_max = 65535ULL;
    bool        dev_unsigned = false;
    uint64_t    pinned_vk[4] = { 0x51ULL, 0x52ULL, 0x53ULL, 0x54ULL };

    for (int i = 1; i < argc; i++) {
        const char *flag = argv[i];
        if (strcmp(flag, "--cores") == 0) {
            uint64_t k = 0;
            if (i + 1 >= argc || !parse_u64_strict(argv[i + 1], &k) || k > UINT32_MAX) {
                fprintf(stderr, "invalid --cores '%s'\n", (i + 1 < argc) ? argv[i + 1] : "");
                return 2;
            }
            num_cores = (k >= 1ULL) ? k : 1ULL;
            i++;
        } else if (strcmp(flag, "--slabs") == 0) {
            uint64_t k = 0;
            if (i + 1 >= argc || !parse_u64_strict(argv[i + 1], &k) || k > UINT32_MAX) {
                fprintf(stderr, "invalid --slabs '%s'\n", (i + 1 < argc) ? argv[i + 1] : "");
                return 2;
            }
            num_slabs = (k >= 4ULL) ? k : 4ULL;
            i++;
        } else if (strcmp(flag, "--sip-quota") == 0) {
            uint64_t k = 0;
            if (i + 1 >= argc || !parse_u64_strict(argv[i + 1], &k) || k > UINT32_MAX) {
                fprintf(stderr, "invalid --sip-quota '%s'\n", (i + 1 < argc) ? argv[i + 1] : "");
                return 2;
            }
            sip_quota = (k >= 2ULL) ? k : 2ULL;
            i++;
        } else if (strcmp(flag, "--fuel-quantum") == 0) {
            uint64_t k = 0;
            if (i + 1 >= argc || !parse_u64_strict(argv[i + 1], &k)) {
                fprintf(stderr, "invalid --fuel-quantum '%s'\n",
                        (i + 1 < argc) ? argv[i + 1] : "");
                return 2;
            }
            fuel_quantum = (k >= 1ULL) ? k : 1ULL;
            i++;
        } else if (strcmp(flag, "--socket") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "missing argument for --socket\n");
                return 2;
            }
            socket_path = argv[++i];
        } else if (strcmp(flag, "--store-dir") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "missing argument for --store-dir\n");
                return 2;
            }
            store_dir = argv[++i];
        } else if (strcmp(flag, "--mount") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "missing argument for --mount\n");
                return 2;
            }
            mount_dir = argv[++i];
        } else if (strcmp(flag, "--mount-ro") == 0) {
            mount_ro = true;
        } else if (strcmp(flag, "--gpu-dev") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "missing argument for --gpu-dev\n");
                return 2;
            }
            gpu_dev = argv[++i];
        } else if (strcmp(flag, "--net-loopback") == 0) {
            net_enabled        = true;
            net_allow_external = false;
        } else if (strcmp(flag, "--net-allow-all") == 0) {
            net_enabled        = true;
            net_allow_external = true;
        } else if (strcmp(flag, "--net-port-range") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "missing argument for --net-port-range\n");
                return 2;
            }
            const char *spec  = argv[++i];
            const char *colon = strchr(spec, ':');
            if (!colon || colon == spec || colon[1] == '\0') {
                fprintf(stderr, "invalid --net-port-range '%s' (expected MIN:MAX)\n", spec);
                return 2;
            }
            size_t min_len = (size_t)(colon - spec);
            char min_buf[32];
            if (min_len >= sizeof(min_buf)) {
                fprintf(stderr, "invalid --net-port-range '%s'\n", spec);
                return 2;
            }
            memcpy(min_buf, spec, min_len);
            min_buf[min_len] = '\0';
            uint64_t pmin = 0, pmax = 0;
            if (!parse_u64_strict(min_buf, &pmin) ||
                !parse_u64_strict(colon + 1, &pmax) ||
                pmin > pmax || pmax > 65535ULL) {
                fprintf(stderr,
                        "invalid --net-port-range '%s' (must satisfy 0 <= MIN <= MAX <= 65535)\n",
                        spec);
                return 2;
            }
            net_port_min = pmin;
            net_port_max = pmax;
        } else if (strcmp(flag, "--pinned-vk") == 0) {
            if (i + 1 >= argc || !parse_digest_hex64(argv[i + 1], pinned_vk)) {
                fprintf(stderr, "invalid 64-hex --pinned-vk '%s'\n",
                        (i + 1 < argc) ? argv[i + 1] : "");
                return 2;
            }
            i++;
        } else if (strcmp(flag, "--dev-allow-unsigned") == 0) {
            dev_unsigned = true;
        } else {
            fprintf(stderr, "unknown flag '%s'\n", flag);
            return 2;
        }
    }

    if (dev_unsigned) {
        fprintf(stderr,
                "[ixosd-native] WARNING: --dev-allow-unsigned enabled "
                "(Stage 1 dev mode; NOT a production verification build)\n");
    }

    uint64_t window_base = 0ULL;
    uint64_t pool_base   = 0ULL;
    if (!ixos_tender_start_c(num_cores, num_slabs, socket_path, store_dir,
                             &window_base, &pool_base) ||
        window_base == 0ULL || pool_base == 0ULL) {
        fprintf(stderr, "[ixosd-native] FATAL: failed to initialize platform tender\n");
        return 1;
    }

    ixos_tender_set_fuel_quantum_c(fuel_quantum);
    if (mount_dir[0] != '\0') {
        if (!ixos_tender_set_mount_c(mount_dir, mount_ro)) {
            fprintf(stderr, "[ixosd-native] FATAL: failed to open --mount directory '%s'\n",
                    mount_dir);
            ixos_tender_stop_c();
            return 1;
        }
    }
    if (gpu_dev[0] != '\0') {
        if (ixos_tender_set_gpu_dev_c(gpu_dev) != 0) {
            fprintf(stderr, "[ixosd-native] FATAL: failed to open --gpu-dev '%s'\n",
                    gpu_dev);
            ixos_tender_stop_c();
            return 1;
        }
    }
    if (net_enabled) {
        if (!ixos_tender_set_net_config_c(true, net_allow_external,
                                          net_port_min, net_port_max)) {
            fprintf(stderr,
                    "[ixosd-native] FATAL: failed to configure networking (ports %" PRIu64 ":%" PRIu64 ")\n",
                    net_port_min, net_port_max);
            ixos_tender_stop_c();
            return 1;
        }
    }

    /* Run the Monitor reactor on a dedicated pthread with guaranteed 64 MiB stack. */
    MonitorThreadArgs mon_args;
    memset(&mon_args, 0, sizeof(mon_args));
    mon_args.num_cores    = num_cores;
    mon_args.num_slabs    = num_slabs;
    mon_args.sip_quota    = sip_quota;
    mon_args.dev_unsigned = dev_unsigned;
    mon_args.window_base  = window_base;
    mon_args.pool_base    = pool_base;
    memcpy(mon_args.pinned_vk, pinned_vk, sizeof(pinned_vk));
    mon_args.socket_path  = socket_path;
    mon_args.exit_code    = 1;

    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0 ||
        pthread_attr_setstacksize(&attr, (size_t)MON_STACK_SIZE) != 0) {
        fprintf(stderr, "[ixosd-native] FATAL: failed to configure 64 MiB Monitor stack\n");
        ixos_tender_stop_c();
        return 1;
    }

    pthread_t mon_thread;
    int rc = pthread_create(&mon_thread, &attr, monitor_thread_main, &mon_args);
    pthread_attr_destroy(&attr);
    if (rc != 0) {
        fprintf(stderr, "[ixosd-native] FATAL: pthread_create failed (%s)\n", strerror(rc));
        ixos_tender_stop_c();
        return 1;
    }

    pthread_join(mon_thread, NULL);
    ixos_tender_stop_c();
    mon_heap_destroy();

    if (mon_args.exit_code == 0) {
        printf("[ixosd-native] shutdown complete\n");
        fflush(stdout);
    }
    return mon_args.exit_code;
}

/*
 * Freestanding Zero-Libc, D20-Clean Uniform Dev Runtime (`ixdev_rt.c`)
 *
 * Compiled with:
 *   gcc -O2 -ffreestanding -fno-builtin -mno-red-zone -fno-jump-tables \
 *       -fno-stack-protector -fno-asynchronous-unwind-tables -ffixed-r15 -fPIE -c
 *
 * Invariants:
 *   - ZERO libc calls, ZERO syscalls, ZERO indirect jumps/calls (D20 clean!).
 *   - Exact IxCC / IxOS uniform heap layout:
 *       * Immediate word (odd): `2*n + 1` (`Nat < 2^63`, 0-field ctor tag `cidx`, `□ = 1`)
 *       * Heap cell (8-aligned even ptr): `[header:u64, payload...]`
 *           - Ctor cell:     `scan=k, cls=0, tag=cidx,   rc=0x80000000`
 *           - Array cell:    `scan=0xFF,     tag=0x7F01, rc=0x80000000`, [+8]=sz, [+16]=cap, [+24..]=words
 *           - ByteArray/Str: `scan=0,        tag=0x7F02, rc=0x80000000`, [+8]=sz, [+16]=cap, [+24..]=bytes
 *           - BigNat cell:   `scan=0,        tag=0x7F03, rc=0x80000000`, [+8]=n,  [+16]=cap, [+24..]=u64 limbs
 *           - Closure PAP:   `scan=0xFE,     tag=0x7F10, rc=0x80000000`, [+8]=fnId, [+16]=arity, [+24]=nCap, [+32..]=caps
 *   - `r15` = `ctx` = `region + 64`:
 *       [r15 - 64] = entrySp, [r15 - 56] = stackLimit, [r15 - 48] = stackBudget,
 *       [r15 - 40] = bump,    [r15 - 32] = limit,      [r15 - 24] = regionBase,
 *       [r15 - 16] = fuel,    [r15 - 8]  = slabChainHead
 */

#include <stdint.h>
#include <stddef.h>

register uint64_t ixdev_ctx __asm__("r15");

/* Linker-synthesized D20 binary-search closure dispatcher (ZERO indirect branches!). */
extern uint64_t ixdev_dispatch(uint64_t fn_id, const uint64_t *argv);

/* Optional IxOS multi-slab refill stub (only patched when `--ixos-slab` is active). */
extern uint64_t ixos_slab_alloc(uint64_t cls);

#define HDR_IMMORTAL_BASE 0x8000000000000000ULL
#define HDR_ARRAY_BOXED   0x800000007F0100FFULL
#define HDR_BYTE_ARRAY    0x800000007F020000ULL
#define HDR_BIG_NAT       0x800000007F030000ULL
#define HDR_PAP           0x800000007F1000FEULL
#define HDR_LIST_CONS     0x8000000000010002ULL

#define WORD_FALSE 1ULL /* Bool.false = cidx 0 -> 2*0+1 */
#define WORD_TRUE  3ULL /* Bool.true  = cidx 1 -> 2*1+1 */
#define WORD_NIL   1ULL /* List.nil   = cidx 0 -> 2*0+1 */

static inline uint64_t *ctx_slot(int64_t off) {
    return (uint64_t *)(ixdev_ctx + (uint64_t)off);
}

static inline uint64_t tag_nat_small(uint64_t n) {
    return (n << 1) | 1ULL;
}

static inline int is_imm(uint64_t w) {
    return (int)(w & 1ULL);
}

static inline uint64_t untag_imm(uint64_t w) {
    return w >> 1;
}

/* Unwind back to the top-level `cx_<root>` wrapper with status code in `rax` and `rdx = 0`. */
__attribute__((naked, noreturn))
void ixdev_unwind(uint64_t status __attribute__((unused))) {
    __asm__ volatile(
        "movq %%rdi, %%rax\n\t"
        "xorl %%edx, %%edx\n\t"
        "movq -64(%%r15), %%rsp\n\t"
        "popq %%r15\n\t"
        "popq %%r14\n\t"
        "popq %%r13\n\t"
        "popq %%r12\n\t"
        "popq %%rbp\n\t"
        "popq %%rbx\n\t"
        "ret\n\t"
        ::: "memory"
    );
}

__attribute__((noreturn))
void ixdev_trap(void) {
    ixdev_unwind(4ULL);
}

/* Standard IxCC `cx_init(region, size, budget) -> status (0 = ok, 1 = heap)`. */
uint64_t cx_init(uint64_t region, uint64_t size, uint64_t budget) {
    if (size < 4096ULL || (region & 7ULL) != 0ULL) {
        return 1ULL;
    }
    uint64_t *p = (uint64_t *)region;
    for (uint64_t i = 0; i < 80ULL; i++) {
        p[i] = 0ULL;
    }
    uint64_t ctx = region + 64ULL;
    uint64_t start = (region + 640ULL + 63ULL) & ~63ULL;
    if (start > region + size) {
        return 1ULL;
    }
    *(uint64_t *)(ctx - 48) = budget;
    *(uint64_t *)(ctx - 40) = start;
    *(uint64_t *)(ctx - 32) = region + size;
    *(uint64_t *)(ctx - 24) = region;
    return 0ULL;
}

/* Standard IxCC `cx_drop(region, word) -> 0` (no-op in immortal dev mode). */
uint64_t cx_drop(uint64_t region, uint64_t word) {
    (void)region;
    (void)word;
    return 0ULL;
}

/* Bump allocator slow path (normal mode: OOM unwinds with status 1). */
__attribute__((noinline))
uint64_t ixdev_alloc_slow(uint64_t total_bytes, uint64_t header_word) {
    uint64_t sz = (total_bytes + 7ULL) & ~7ULL;
    uint64_t bump = *ctx_slot(-40);
    uint64_t limit = *ctx_slot(-32);
    if (sz > limit || bump > limit - sz) {
        ixdev_unwind(1ULL);
    }
    *ctx_slot(-40) = bump + sz;
    *(uint64_t *)bump = header_word;
    return bump;
}

/* Multi-slab bump allocator slow path (linked in place of `ixdev_alloc_slow` when `--ixos-slab`). */
__attribute__((noinline))
uint64_t ixdev_alloc_slow_slab(uint64_t total_bytes, uint64_t header_word) {
    uint64_t sz = (total_bytes + 7ULL) & ~7ULL;
    uint64_t bump = *ctx_slot(-40);
    uint64_t limit = *ctx_slot(-32);
    if (sz <= limit && bump <= limit - sz) {
        *ctx_slot(-40) = bump + sz;
        *(uint64_t *)bump = header_word;
        return bump;
    }
    /* Request fresh 64 KiB slab from IxOS Monitor (`ixos_slab_alloc(0)` -> base or 0). */
    uint64_t new_slab = ixos_slab_alloc(0ULL);
    if (new_slab == 0ULL) {
        ixdev_unwind(1ULL);
    }
    /* Intrusive chain head at `[r15 - 8]`; store old head at `[new_slab + 0]`. */
    uint64_t prev_head = *ctx_slot(-8);
    *(uint64_t *)new_slab = prev_head;
    *ctx_slot(-8) = new_slab;
    uint64_t new_bump = new_slab + 64ULL;
    uint64_t new_limit = new_slab + 65536ULL;
    if (sz > new_limit - new_bump) {
        ixdev_unwind(1ULL);
    }
    *ctx_slot(-40) = new_bump + sz;
    *ctx_slot(-32) = new_limit;
    *(uint64_t *)new_bump = header_word;
    return new_bump;
}

static inline uint64_t alloc_raw(uint64_t total_bytes, uint64_t header_word) {
    uint64_t sz = (total_bytes + 7ULL) & ~7ULL;
    uint64_t bump = *ctx_slot(-40);
    uint64_t limit = *ctx_slot(-32);
    if (__builtin_expect(sz <= limit && bump <= limit - sz, 1)) {
        *ctx_slot(-40) = bump + sz;
        *(uint64_t *)bump = header_word;
        return bump;
    }
    return ixdev_alloc_slow(sz, header_word);
}

/* =========================== Closures & PAP Application =========================== */

uint64_t ixdev_mk_pap(uint64_t fn_id, uint64_t arity, uint64_t n_cap, const uint64_t *caps) {
    uint64_t ptr = alloc_raw((4ULL + n_cap) * 8ULL, HDR_PAP);
    uint64_t *c = (uint64_t *)ptr;
    c[1] = fn_id;
    c[2] = arity;
    c[3] = n_cap;
    for (uint64_t i = 0; i < n_cap; i++) {
        c[4 + i] = caps[i];
    }
    return ptr;
}

uint64_t ixdev_apply1(uint64_t cls, uint64_t arg) {
    if (is_imm(cls)) {
        ixdev_trap();
    }
    uint64_t *c = (uint64_t *)cls;
    uint64_t fn_id = c[1];
    uint64_t arity = c[2];
    uint64_t n_cap = c[3];
    if (n_cap + 1ULL < arity) {
        uint64_t ptr = alloc_raw((5ULL + n_cap) * 8ULL, HDR_PAP);
        uint64_t *nc = (uint64_t *)ptr;
        nc[1] = fn_id;
        nc[2] = arity;
        nc[3] = n_cap + 1ULL;
        for (uint64_t i = 0; i < n_cap; i++) {
            nc[4 + i] = c[4 + i];
        }
        nc[4 + n_cap] = arg;
        return ptr;
    }
    uint64_t argv[64];
    if (arity > 64ULL) {
        ixdev_trap();
    }
    for (uint64_t i = 0; i < n_cap; i++) {
        argv[i] = c[4 + i];
    }
    argv[n_cap] = arg;
    return ixdev_dispatch(fn_id, argv);
}

uint64_t ixdev_apply2(uint64_t cls, uint64_t a0, uint64_t a1) {
    return ixdev_apply1(ixdev_apply1(cls, a0), a1);
}

uint64_t ixdev_apply3(uint64_t cls, uint64_t a0, uint64_t a1, uint64_t a2) {
    return ixdev_apply1(ixdev_apply1(ixdev_apply1(cls, a0), a1), a2);
}

uint64_t ixdev_apply4(uint64_t cls, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) {
    return ixdev_apply1(ixdev_apply1(ixdev_apply1(ixdev_apply1(cls, a0), a1), a2), a3);
}

uint64_t ixdev_apply_n(uint64_t cls, uint64_t n, const uint64_t *args) {
    uint64_t cur = cls;
    for (uint64_t i = 0; i < n; i++) {
        cur = ixdev_apply1(cur, args[i]);
    }
    return cur;
}

/* =========================== Nat & Arbitrary-Precision BigNat (`0x7F03`) =========================== */

static uint64_t nat_limbs(uint64_t x, uint64_t *tmp_limb, const uint64_t **out_ptr) {
    if (is_imm(x)) {
        uint64_t v = untag_imm(x);
        if (v == 0ULL) {
            *out_ptr = tmp_limb;
            return 0ULL;
        }
        *tmp_limb = v;
        *out_ptr = tmp_limb;
        return 1ULL;
    }
    uint64_t *c = (uint64_t *)x;
    *out_ptr = c + 3;
    return c[1];
}

static uint64_t nat_from_limbs(const uint64_t *limbs, uint64_t n) {
    while (n > 0ULL && limbs[n - 1ULL] == 0ULL) {
        n--;
    }
    if (n == 0ULL) {
        return 1ULL; /* 0 -> 2*0 + 1 */
    }
    if (n == 1ULL && (limbs[0] >> 63) == 0ULL) {
        return tag_nat_small(limbs[0]);
    }
    uint64_t ptr = alloc_raw((3ULL + n) * 8ULL, HDR_BIG_NAT);
    uint64_t *c = (uint64_t *)ptr;
    c[1] = n;
    c[2] = n;
    for (uint64_t i = 0; i < n; i++) {
        c[3 + i] = limbs[i];
    }
    return ptr;
}

static uint64_t nat_from_u64(uint64_t v) {
    if ((v >> 63) == 0ULL) {
        return tag_nat_small(v);
    }
    return nat_from_limbs(&v, 1ULL);
}

static uint64_t nat_to_u64_low(uint64_t x) {
    if (is_imm(x)) {
        return untag_imm(x);
    }
    uint64_t *c = (uint64_t *)x;
    return c[1] > 0ULL ? c[3] : 0ULL;
}

static int nat_cmp_limbs(const uint64_t *a, uint64_t na, const uint64_t *b, uint64_t nb) {
    if (na != nb) return na < nb ? -1 : 1;
    for (uint64_t i = na; i > 0ULL; i--) {
        uint64_t va = a[i - 1ULL], vb = b[i - 1ULL];
        if (va != vb) return va < vb ? -1 : 1;
    }
    return 0;
}

uint64_t ixdev_nat_succ(uint64_t a) {
    if (__builtin_expect(is_imm(a), 1)) {
        uint64_t v = untag_imm(a);
        if (__builtin_expect(v < 0x7FFFFFFFFFFFFFFFULL, 1)) {
            return tag_nat_small(v + 1ULL);
        }
        uint64_t limb = 0x8000000000000000ULL;
        return nat_from_limbs(&limb, 1ULL);
    }
    uint64_t ta; const uint64_t *pa;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t ptr = alloc_raw((3ULL + na + 1ULL) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    uint64_t carry = 1ULL;
    for (uint64_t i = 0; i < na; i++) {
        uint64_t s = pa[i] + carry;
        carry = (s < pa[i]) ? 1ULL : 0ULL;
        out[i] = s;
    }
    uint64_t n = na;
    if (carry) out[n++] = 1ULL;
    ((uint64_t *)ptr)[1] = n;
    ((uint64_t *)ptr)[2] = na + 1ULL;
    return ptr;
}

uint64_t ixdev_nat_pred(uint64_t a) {
    if (__builtin_expect(is_imm(a), 1)) {
        uint64_t v = untag_imm(a);
        return v == 0ULL ? 1ULL : tag_nat_small(v - 1ULL);
    }
    uint64_t ta; const uint64_t *pa;
    uint64_t na = nat_limbs(a, &ta, &pa);
    if (na == 0ULL) return 1ULL;
    uint64_t ptr = alloc_raw((3ULL + na) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    uint64_t borrow = 1ULL;
    for (uint64_t i = 0; i < na; i++) {
        uint64_t d = pa[i] - borrow;
        borrow = (pa[i] < borrow) ? 1ULL : 0ULL;
        out[i] = d;
    }
    return nat_from_limbs(out, na);
}

uint64_t ixdev_nat_add(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        uint64_t va = untag_imm(a), vb = untag_imm(b);
        uint64_t s = va + vb;
        if (__builtin_expect((s >> 63) == 0ULL, 1)) {
            return tag_nat_small(s);
        }
        return nat_from_limbs(&s, 1ULL);
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    uint64_t m = na > nb ? na : nb;
    uint64_t ptr = alloc_raw((3ULL + m + 1ULL) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    uint64_t carry = 0ULL;
    for (uint64_t i = 0; i < m; i++) {
        uint64_t va = i < na ? pa[i] : 0ULL;
        uint64_t vb = i < nb ? pb[i] : 0ULL;
        __uint128_t s = (__uint128_t)va + (__uint128_t)vb + (__uint128_t)carry;
        out[i] = (uint64_t)s;
        carry = (uint64_t)(s >> 64);
    }
    uint64_t n = m;
    if (carry) out[n++] = carry;
    return nat_from_limbs(out, n);
}

uint64_t ixdev_nat_sub(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        uint64_t va = untag_imm(a), vb = untag_imm(b);
        return va <= vb ? 1ULL : tag_nat_small(va - vb);
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    if (nat_cmp_limbs(pa, na, pb, nb) <= 0) {
        return 1ULL;
    }
    uint64_t ptr = alloc_raw((3ULL + na) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    uint64_t borrow = 0ULL;
    for (uint64_t i = 0; i < na; i++) {
        uint64_t va = pa[i];
        uint64_t vb = i < nb ? pb[i] : 0ULL;
        uint64_t d = va - vb - borrow;
        borrow = (va < vb || (borrow && va == vb)) ? 1ULL : 0ULL;
        out[i] = d;
    }
    return nat_from_limbs(out, na);
}

uint64_t ixdev_nat_mul(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        __uint128_t p = (__uint128_t)untag_imm(a) * (__uint128_t)untag_imm(b);
        if (__builtin_expect((p >> 63) == 0ULL, 1)) {
            return tag_nat_small((uint64_t)p);
        }
        uint64_t limbs[2] = { (uint64_t)p, (uint64_t)(p >> 64) };
        return nat_from_limbs(limbs, 2ULL);
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    if (na == 0ULL || nb == 0ULL) return 1ULL;
    uint64_t n = na + nb;
    uint64_t ptr = alloc_raw((3ULL + n) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    for (uint64_t i = 0; i < n; i++) out[i] = 0ULL;
    for (uint64_t i = 0; i < na; i++) {
        uint64_t carry = 0ULL;
        for (uint64_t j = 0; j < nb; j++) {
            __uint128_t cur = (__uint128_t)pa[i] * (__uint128_t)pb[j] +
                              (__uint128_t)out[i + j] + (__uint128_t)carry;
            out[i + j] = (uint64_t)cur;
            carry = (uint64_t)(cur >> 64);
        }
        out[i + nb] = carry;
    }
    return nat_from_limbs(out, n);
}

/* Exact binary long division for arbitrary-precision `BigNat`: computes `(q, r)`. */
static void nat_divmod_big(const uint64_t *pa, uint64_t na,
                           const uint64_t *pb, uint64_t nb,
                           uint64_t *out_q, uint64_t *out_r) {
    if (nb == 0ULL) {
        *out_q = 1ULL;
        *out_r = nat_from_limbs(pa, na);
        return;
    }
    int cmp = nat_cmp_limbs(pa, na, pb, nb);
    if (cmp < 0) {
        *out_q = 1ULL;
        *out_r = nat_from_limbs(pa, na);
        return;
    }
    if (cmp == 0) {
        *out_q = tag_nat_small(1ULL);
        *out_r = 1ULL;
        return;
    }
    uint64_t qptr = alloc_raw((3ULL + na) * 8ULL, HDR_BIG_NAT);
    uint64_t rptr = alloc_raw((3ULL + nb + 1ULL) * 8ULL, HDR_BIG_NAT);
    uint64_t *q = (uint64_t *)qptr + 3;
    uint64_t *r = (uint64_t *)rptr + 3;
    for (uint64_t i = 0; i < na; i++) q[i] = 0ULL;
    for (uint64_t i = 0; i <= nb; i++) r[i] = 0ULL;
    uint64_t rn = 0ULL;
    uint64_t total_bits = na * 64ULL;
    for (uint64_t bi = total_bits; bi > 0ULL; bi--) {
        uint64_t bit_pos = bi - 1ULL;
        uint64_t bit = (pa[bit_pos >> 6] >> (bit_pos & 63ULL)) & 1ULL;
        /* r = (r << 1) | bit */
        uint64_t carry = bit;
        for (uint64_t j = 0; j < rn; j++) {
            uint64_t nc = r[j] >> 63;
            r[j] = (r[j] << 1) | carry;
            carry = nc;
        }
        if (carry) r[rn++] = carry;
        if (nat_cmp_limbs(r, rn, pb, nb) >= 0) {
            /* r -= b */
            uint64_t borrow = 0ULL;
            for (uint64_t j = 0; j < rn; j++) {
                uint64_t vb = j < nb ? pb[j] : 0ULL;
                uint64_t d = r[j] - vb - borrow;
                borrow = (r[j] < vb || (borrow && r[j] == vb)) ? 1ULL : 0ULL;
                r[j] = d;
            }
            while (rn > 0ULL && r[rn - 1ULL] == 0ULL) rn--;
            q[bit_pos >> 6] |= (1ULL << (bit_pos & 63ULL));
        }
    }
    *out_q = nat_from_limbs(q, na);
    *out_r = nat_from_limbs(r, rn);
}

uint64_t ixdev_nat_div(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        uint64_t va = untag_imm(a), vb = untag_imm(b);
        return vb == 0ULL ? 1ULL : tag_nat_small(va / vb);
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    uint64_t q, r;
    nat_divmod_big(pa, na, pb, nb, &q, &r);
    return q;
}

uint64_t ixdev_nat_mod(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        uint64_t va = untag_imm(a), vb = untag_imm(b);
        return vb == 0ULL ? a : tag_nat_small(va % vb);
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    uint64_t q, r;
    nat_divmod_big(pa, na, pb, nb, &q, &r);
    return r;
}

uint64_t ixdev_nat_pow(uint64_t a, uint64_t b) {
    uint64_t exp = nat_to_u64_low(b);
    uint64_t res = tag_nat_small(1ULL);
    uint64_t base = a;
    while (exp > 0ULL) {
        if (exp & 1ULL) res = ixdev_nat_mul(res, base);
        exp >>= 1;
        if (exp > 0ULL) base = ixdev_nat_mul(base, base);
    }
    return res;
}

uint64_t ixdev_nat_gcd(uint64_t a, uint64_t b) {
    while (b != 1ULL) {
        uint64_t r = ixdev_nat_mod(a, b);
        a = b;
        b = r;
    }
    return a;
}

uint64_t ixdev_nat_beq(uint64_t a, uint64_t b) {
    if (a == b) return WORD_TRUE;
    if (is_imm(a) || is_imm(b)) return WORD_FALSE;
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    return nat_cmp_limbs(pa, na, pb, nb) == 0 ? WORD_TRUE : WORD_FALSE;
}

uint64_t ixdev_nat_ble(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        return a <= b ? WORD_TRUE : WORD_FALSE;
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    return nat_cmp_limbs(pa, na, pb, nb) <= 0 ? WORD_TRUE : WORD_FALSE;
}

uint64_t ixdev_nat_blt(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        return a < b ? WORD_TRUE : WORD_FALSE;
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    return nat_cmp_limbs(pa, na, pb, nb) < 0 ? WORD_TRUE : WORD_FALSE;
}

uint64_t ixdev_nat_land(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        return tag_nat_small(untag_imm(a) & untag_imm(b));
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    uint64_t m = na < nb ? na : nb;
    if (m == 0ULL) return 1ULL;
    uint64_t ptr = alloc_raw((3ULL + m) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    for (uint64_t i = 0; i < m; i++) out[i] = pa[i] & pb[i];
    return nat_from_limbs(out, m);
}

uint64_t ixdev_nat_lor(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        return tag_nat_small(untag_imm(a) | untag_imm(b));
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    uint64_t m = na > nb ? na : nb;
    if (m == 0ULL) return 1ULL;
    uint64_t ptr = alloc_raw((3ULL + m) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    for (uint64_t i = 0; i < m; i++) {
        out[i] = (i < na ? pa[i] : 0ULL) | (i < nb ? pb[i] : 0ULL);
    }
    return nat_from_limbs(out, m);
}

uint64_t ixdev_nat_xor(uint64_t a, uint64_t b) {
    if (__builtin_expect(is_imm(a) && is_imm(b), 1)) {
        return tag_nat_small(untag_imm(a) ^ untag_imm(b));
    }
    uint64_t ta, tb; const uint64_t *pa, *pb;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t nb = nat_limbs(b, &tb, &pb);
    uint64_t m = na > nb ? na : nb;
    if (m == 0ULL) return 1ULL;
    uint64_t ptr = alloc_raw((3ULL + m) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    for (uint64_t i = 0; i < m; i++) {
        out[i] = (i < na ? pa[i] : 0ULL) ^ (i < nb ? pb[i] : 0ULL);
    }
    return nat_from_limbs(out, m);
}

uint64_t ixdev_nat_shl(uint64_t a, uint64_t b) {
    uint64_t sh = nat_to_u64_low(b);
    if (sh == 0ULL || a == 1ULL) return a;
    uint64_t ta; const uint64_t *pa;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t word_sh = sh >> 6;
    uint64_t bit_sh = sh & 63ULL;
    uint64_t n = na + word_sh + (bit_sh ? 1ULL : 0ULL);
    uint64_t ptr = alloc_raw((3ULL + n) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    for (uint64_t i = 0; i < n; i++) out[i] = 0ULL;
    if (bit_sh == 0ULL) {
        for (uint64_t i = 0; i < na; i++) out[i + word_sh] = pa[i];
    } else {
        uint64_t carry = 0ULL;
        for (uint64_t i = 0; i < na; i++) {
            out[i + word_sh] = (pa[i] << bit_sh) | carry;
            carry = pa[i] >> (64ULL - bit_sh);
        }
        if (carry) out[na + word_sh] = carry;
    }
    return nat_from_limbs(out, n);
}

uint64_t ixdev_nat_shr(uint64_t a, uint64_t b) {
    uint64_t sh = nat_to_u64_low(b);
    if (sh == 0ULL || a == 1ULL) return a;
    if (is_imm(a)) {
        return sh >= 64ULL ? 1ULL : tag_nat_small(untag_imm(a) >> sh);
    }
    uint64_t ta; const uint64_t *pa;
    uint64_t na = nat_limbs(a, &ta, &pa);
    uint64_t word_sh = sh >> 6;
    if (word_sh >= na) return 1ULL;
    uint64_t bit_sh = sh & 63ULL;
    uint64_t n = na - word_sh;
    uint64_t ptr = alloc_raw((3ULL + n) * 8ULL, HDR_BIG_NAT);
    uint64_t *out = (uint64_t *)ptr + 3;
    if (bit_sh == 0ULL) {
        for (uint64_t i = 0; i < n; i++) out[i] = pa[i + word_sh];
    } else {
        for (uint64_t i = 0; i < n; i++) {
            uint64_t lo = pa[i + word_sh] >> bit_sh;
            uint64_t hi = (i + word_sh + 1ULL < na) ? (pa[i + word_sh + 1ULL] << (64ULL - bit_sh)) : 0ULL;
            out[i] = lo | hi;
        }
    }
    return nat_from_limbs(out, n);
}

/* =========================== Word Ops (`UInt8/16/32/64` & `Char`) =========================== */

static inline uint64_t word_mask(uint64_t bits) {
    return bits >= 64ULL ? ~0ULL : ((1ULL << bits) - 1ULL);
}

uint64_t ixdev_word_of_nat(uint64_t bits, uint64_t x) {
    return nat_from_u64(nat_to_u64_low(x) & word_mask(bits));
}

uint64_t ixdev_word_to_nat(uint64_t bits, uint64_t x) {
    return nat_from_u64(nat_to_u64_low(x) & word_mask(bits));
}

uint64_t ixdev_word_add(uint64_t bits, uint64_t a, uint64_t b) {
    return nat_from_u64((nat_to_u64_low(a) + nat_to_u64_low(b)) & word_mask(bits));
}

uint64_t ixdev_word_sub(uint64_t bits, uint64_t a, uint64_t b) {
    return nat_from_u64((nat_to_u64_low(a) - nat_to_u64_low(b)) & word_mask(bits));
}

uint64_t ixdev_word_mul(uint64_t bits, uint64_t a, uint64_t b) {
    return nat_from_u64((nat_to_u64_low(a) * nat_to_u64_low(b)) & word_mask(bits));
}

uint64_t ixdev_word_div(uint64_t bits, uint64_t a, uint64_t b) {
    uint64_t m = word_mask(bits);
    uint64_t va = nat_to_u64_low(a) & m, vb = nat_to_u64_low(b) & m;
    return vb == 0ULL ? 1ULL : nat_from_u64(va / vb);
}

uint64_t ixdev_word_mod(uint64_t bits, uint64_t a, uint64_t b) {
    uint64_t m = word_mask(bits);
    uint64_t va = nat_to_u64_low(a) & m, vb = nat_to_u64_low(b) & m;
    return vb == 0ULL ? nat_from_u64(va) : nat_from_u64(va % vb);
}

uint64_t ixdev_word_land(uint64_t bits, uint64_t a, uint64_t b) {
    return nat_from_u64((nat_to_u64_low(a) & nat_to_u64_low(b)) & word_mask(bits));
}

uint64_t ixdev_word_lor(uint64_t bits, uint64_t a, uint64_t b) {
    return nat_from_u64((nat_to_u64_low(a) | nat_to_u64_low(b)) & word_mask(bits));
}

uint64_t ixdev_word_xor(uint64_t bits, uint64_t a, uint64_t b) {
    return nat_from_u64((nat_to_u64_low(a) ^ nat_to_u64_low(b)) & word_mask(bits));
}

uint64_t ixdev_word_shl(uint64_t bits, uint64_t a, uint64_t b) {
    uint64_t m = word_mask(bits);
    uint64_t sh = (nat_to_u64_low(b) & m) % bits;
    return nat_from_u64(((nat_to_u64_low(a) & m) << sh) & m);
}

uint64_t ixdev_word_shr(uint64_t bits, uint64_t a, uint64_t b) {
    uint64_t m = word_mask(bits);
    uint64_t sh = (nat_to_u64_low(b) & m) % bits;
    return nat_from_u64((nat_to_u64_low(a) & m) >> sh);
}

uint64_t ixdev_word_comp(uint64_t bits, uint64_t a) {
    uint64_t m = word_mask(bits);
    return nat_from_u64((~nat_to_u64_low(a)) & m);
}

uint64_t ixdev_word_neg(uint64_t bits, uint64_t a) {
    uint64_t m = word_mask(bits);
    return nat_from_u64((0ULL - (nat_to_u64_low(a) & m)) & m);
}

uint64_t ixdev_word_beq(uint64_t bits, uint64_t a, uint64_t b) {
    uint64_t m = word_mask(bits);
    return (nat_to_u64_low(a) & m) == (nat_to_u64_low(b) & m) ? WORD_TRUE : WORD_FALSE;
}

uint64_t ixdev_word_blt(uint64_t bits, uint64_t a, uint64_t b) {
    uint64_t m = word_mask(bits);
    return (nat_to_u64_low(a) & m) < (nat_to_u64_low(b) & m) ? WORD_TRUE : WORD_FALSE;
}

uint64_t ixdev_word_ble(uint64_t bits, uint64_t a, uint64_t b) {
    uint64_t m = word_mask(bits);
    return (nat_to_u64_low(a) & m) <= (nat_to_u64_low(b) & m) ? WORD_TRUE : WORD_FALSE;
}

uint64_t ixdev_char_of_nat(uint64_t n) {
    uint64_t v = nat_to_u64_low(n);
    if (v >= 0x110000ULL || (v >= 0xD800ULL && v <= 0xDFFFULL)) {
        v = 0ULL;
    }
    return tag_nat_small(v);
}

/* =========================== Contiguous Array (`0x7F01`) =========================== */

uint64_t ixdev_arr_empty_cap(uint64_t cap_w) {
    uint64_t cap = nat_to_u64_low(cap_w);
    uint64_t ptr = alloc_raw((3ULL + cap) * 8ULL, HDR_ARRAY_BOXED);
    uint64_t *c = (uint64_t *)ptr;
    c[1] = 0ULL;
    c[2] = cap;
    return ptr;
}

uint64_t ixdev_arr_mk(uint64_t list_w) {
    uint64_t len = 0ULL;
    uint64_t cur = list_w;
    while (!is_imm(cur)) {
        len++;
        cur = ((uint64_t *)cur)[2];
    }
    uint64_t ptr = alloc_raw((3ULL + len) * 8ULL, HDR_ARRAY_BOXED);
    uint64_t *c = (uint64_t *)ptr;
    c[1] = len;
    c[2] = len;
    cur = list_w;
    for (uint64_t i = 0; i < len; i++) {
        uint64_t *node = (uint64_t *)cur;
        c[3 + i] = node[1];
        cur = node[2];
    }
    return ptr;
}

uint64_t ixdev_arr_to_list(uint64_t arr_w) {
    uint64_t *c = (uint64_t *)arr_w;
    uint64_t len = c[1];
    uint64_t acc = WORD_NIL;
    for (uint64_t i = len; i > 0ULL; i--) {
        uint64_t ptr = alloc_raw(24ULL, HDR_LIST_CONS);
        uint64_t *node = (uint64_t *)ptr;
        node[1] = c[3 + i - 1ULL];
        node[2] = acc;
        acc = ptr;
    }
    return acc;
}

uint64_t ixdev_arr_size(uint64_t arr_w) {
    return nat_from_u64(((uint64_t *)arr_w)[1]);
}

uint64_t ixdev_arr_get(uint64_t arr_w, uint64_t idx_w) {
    uint64_t *c = (uint64_t *)arr_w;
    uint64_t idx = nat_to_u64_low(idx_w);
    if (idx >= c[1]) return 1ULL;
    return c[3 + idx];
}

uint64_t ixdev_arr_get_d(uint64_t arr_w, uint64_t idx_w, uint64_t dflt) {
    uint64_t *c = (uint64_t *)arr_w;
    uint64_t idx = nat_to_u64_low(idx_w);
    if (idx >= c[1]) return dflt;
    return c[3 + idx];
}

uint64_t ixdev_arr_set(uint64_t arr_w, uint64_t idx_w, uint64_t val) {
    uint64_t *c = (uint64_t *)arr_w;
    uint64_t len = c[1];
    uint64_t idx = nat_to_u64_low(idx_w);
    if (idx >= len) return arr_w;
    uint64_t ptr = alloc_raw((3ULL + len) * 8ULL, HDR_ARRAY_BOXED);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = len;
    nc[2] = len;
    for (uint64_t i = 0; i < len; i++) nc[3 + i] = c[3 + i];
    nc[3 + idx] = val;
    return ptr;
}

uint64_t ixdev_arr_push(uint64_t arr_w, uint64_t val) {
    uint64_t *c = (uint64_t *)arr_w;
    uint64_t len = c[1];
    uint64_t cap = c[2];
    uint64_t new_cap = cap > len ? cap : (len < 4ULL ? 4ULL : len * 2ULL);
    uint64_t ptr = alloc_raw((3ULL + new_cap) * 8ULL, HDR_ARRAY_BOXED);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = len + 1ULL;
    nc[2] = new_cap;
    for (uint64_t i = 0; i < len; i++) nc[3 + i] = c[3 + i];
    nc[3 + len] = val;
    return ptr;
}

uint64_t ixdev_arr_pop(uint64_t arr_w) {
    uint64_t *c = (uint64_t *)arr_w;
    uint64_t len = c[1];
    if (len == 0ULL) return arr_w;
    uint64_t nlen = len - 1ULL;
    uint64_t ptr = alloc_raw((3ULL + nlen) * 8ULL, HDR_ARRAY_BOXED);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = nlen;
    nc[2] = nlen;
    for (uint64_t i = 0; i < nlen; i++) nc[3 + i] = c[3 + i];
    return ptr;
}

uint64_t ixdev_arr_extract(uint64_t arr_w, uint64_t b_w, uint64_t e_w) {
    uint64_t *c = (uint64_t *)arr_w;
    uint64_t len = c[1];
    uint64_t b = nat_to_u64_low(b_w);
    uint64_t e = nat_to_u64_low(e_w);
    if (e > len) e = len;
    if (b >= e) return ixdev_arr_empty_cap(1ULL);
    uint64_t n = e - b;
    uint64_t ptr = alloc_raw((3ULL + n) * 8ULL, HDR_ARRAY_BOXED);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = n;
    nc[2] = n;
    for (uint64_t i = 0; i < n; i++) nc[3 + i] = c[3 + b + i];
    return ptr;
}

uint64_t ixdev_arr_swap(uint64_t arr_w, uint64_t i_w, uint64_t j_w) {
    uint64_t *c = (uint64_t *)arr_w;
    uint64_t len = c[1];
    uint64_t ii = nat_to_u64_low(i_w), jj = nat_to_u64_low(j_w);
    if (ii >= len || jj >= len || ii == jj) return arr_w;
    uint64_t ptr = alloc_raw((3ULL + len) * 8ULL, HDR_ARRAY_BOXED);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = len;
    nc[2] = len;
    for (uint64_t k = 0; k < len; k++) nc[3 + k] = c[3 + k];
    uint64_t tmp = nc[3 + ii];
    nc[3 + ii] = nc[3 + jj];
    nc[3 + jj] = tmp;
    return ptr;
}

/* =========================== Contiguous ByteArray (`0x7F02`) =========================== */

/* Note: supports BOTH packed `0x7F02` ByteArrays AND legacy `--stdin` `List UInt8` (`tag=1` cons)! */
static inline int is_packed_bytes(uint64_t w) {
    if (is_imm(w)) return 0;
    uint16_t tag = (uint16_t)((*(uint64_t *)w >> 16) & 0xFFFFULL);
    return tag == 0x7F02u;
}

static uint64_t ensure_packed_bytes(uint64_t w) {
    if (__builtin_expect(is_packed_bytes(w), 1)) return w;
    if (!is_imm(w)) {
        uint16_t tag = (uint16_t)((*(uint64_t *)w >> 16) & 0xFFFFULL);
        if (tag == 0x7F01u) {
            /* Convert `0x7F01` boxed array of tagged UInt8 into `0x7F02` ByteArray! */
            uint64_t *a = (uint64_t *)w;
            uint64_t len = a[1];
            uint64_t ptr = alloc_raw(24ULL + len, HDR_BYTE_ARRAY);
            uint64_t *c = (uint64_t *)ptr;
            c[1] = len;
            c[2] = len;
            uint8_t *dst = (uint8_t *)(c + 3);
            for (uint64_t i = 0; i < len; i++) {
                dst[i] = (uint8_t)(nat_to_u64_low(a[3 + i]) & 0xFFULL);
            }
            return ptr;
        }
    }
    /* Convert `List UInt8` (from `StageExe` `--stdin` list shell) into `0x7F02` ByteArray! */
    uint64_t len = 0ULL;
    uint64_t cur = w;
    while (!is_imm(cur)) {
        len++;
        cur = ((uint64_t *)cur)[2];
    }
    uint64_t ptr = alloc_raw(24ULL + len, HDR_BYTE_ARRAY);
    uint64_t *c = (uint64_t *)ptr;
    c[1] = len;
    c[2] = len;
    uint8_t *dst = (uint8_t *)(c + 3);
    cur = w;
    for (uint64_t i = 0; i < len; i++) {
        uint64_t *node = (uint64_t *)cur;
        dst[i] = (uint8_t)(nat_to_u64_low(node[1]) & 0xFFULL);
        cur = node[2];
    }
    return ptr;
}

uint64_t ixdev_bytes_empty_cap(uint64_t cap_w) {
    uint64_t cap = nat_to_u64_low(cap_w);
    uint64_t ptr = alloc_raw(24ULL + cap, HDR_BYTE_ARRAY);
    uint64_t *c = (uint64_t *)ptr;
    c[1] = 0ULL;
    c[2] = cap;
    return ptr;
}

uint64_t ixdev_bytes_empty(void) {
    return ixdev_bytes_empty_cap(1ULL);
}

uint64_t ixdev_bytes_mk(uint64_t arr_w) {
    if (is_packed_bytes(arr_w)) return arr_w;
    uint64_t *a = (uint64_t *)arr_w;
    uint64_t len = a[1];
    uint64_t ptr = alloc_raw(24ULL + len, HDR_BYTE_ARRAY);
    uint64_t *c = (uint64_t *)ptr;
    c[1] = len;
    c[2] = len;
    uint8_t *dst = (uint8_t *)(c + 3);
    for (uint64_t i = 0; i < len; i++) {
        dst[i] = (uint8_t)(nat_to_u64_low(a[3 + i]) & 0xFFULL);
    }
    return ptr;
}

uint64_t ixdev_bytes_data(uint64_t ba_w) {
    ba_w = ensure_packed_bytes(ba_w);
    uint64_t *c = (uint64_t *)ba_w;
    uint64_t len = c[1];
    const uint8_t *src = (const uint8_t *)(c + 3);
    uint64_t ptr = alloc_raw((3ULL + len) * 8ULL, HDR_ARRAY_BOXED);
    uint64_t *a = (uint64_t *)ptr;
    a[1] = len;
    a[2] = len;
    for (uint64_t i = 0; i < len; i++) {
        a[3 + i] = tag_nat_small((uint64_t)src[i]);
    }
    return ptr;
}

uint64_t ixdev_bytes_size(uint64_t ba_w) {
    ba_w = ensure_packed_bytes(ba_w);
    return nat_from_u64(((uint64_t *)ba_w)[1]);
}

uint64_t ixdev_bytes_get(uint64_t ba_w, uint64_t idx_w) {
    ba_w = ensure_packed_bytes(ba_w);
    uint64_t *c = (uint64_t *)ba_w;
    uint64_t idx = nat_to_u64_low(idx_w);
    if (idx >= c[1]) return 1ULL;
    const uint8_t *src = (const uint8_t *)(c + 3);
    return tag_nat_small((uint64_t)src[idx]);
}

uint64_t ixdev_bytes_set(uint64_t ba_w, uint64_t idx_w, uint64_t b_w) {
    ba_w = ensure_packed_bytes(ba_w);
    uint64_t *c = (uint64_t *)ba_w;
    uint64_t len = c[1];
    uint64_t idx = nat_to_u64_low(idx_w);
    if (idx >= len) return ba_w;
    uint64_t ptr = alloc_raw(24ULL + len, HDR_BYTE_ARRAY);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = len;
    nc[2] = len;
    const uint8_t *src = (const uint8_t *)(c + 3);
    uint8_t *dst = (uint8_t *)(nc + 3);
    for (uint64_t i = 0; i < len; i++) dst[i] = src[i];
    dst[idx] = (uint8_t)(nat_to_u64_low(b_w) & 0xFFULL);
    return ptr;
}

uint64_t ixdev_bytes_push(uint64_t ba_w, uint64_t b_w) {
    ba_w = ensure_packed_bytes(ba_w);
    uint64_t *c = (uint64_t *)ba_w;
    uint64_t len = c[1];
    uint64_t cap = len < 8ULL ? 8ULL : len * 2ULL;
    uint64_t ptr = alloc_raw(24ULL + cap, HDR_BYTE_ARRAY);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = len + 1ULL;
    nc[2] = cap;
    const uint8_t *src = (const uint8_t *)(c + 3);
    uint8_t *dst = (uint8_t *)(nc + 3);
    for (uint64_t i = 0; i < len; i++) dst[i] = src[i];
    dst[len] = (uint8_t)(nat_to_u64_low(b_w) & 0xFFULL);
    return ptr;
}

uint64_t ixdev_bytes_extract(uint64_t ba_w, uint64_t b_w, uint64_t e_w) {
    ba_w = ensure_packed_bytes(ba_w);
    uint64_t *c = (uint64_t *)ba_w;
    uint64_t len = c[1];
    uint64_t b = nat_to_u64_low(b_w), e = nat_to_u64_low(e_w);
    if (e > len) e = len;
    if (b >= e) return ixdev_bytes_empty();
    uint64_t n = e - b;
    uint64_t ptr = alloc_raw(24ULL + n, HDR_BYTE_ARRAY);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = n;
    nc[2] = n;
    const uint8_t *src = (const uint8_t *)(c + 3);
    uint8_t *dst = (uint8_t *)(nc + 3);
    for (uint64_t i = 0; i < n; i++) dst[i] = src[b + i];
    return ptr;
}

uint64_t ixdev_bytes_copy_slice(uint64_t src_w, uint64_t soff_w,
                                uint64_t dst_w, uint64_t doff_w, uint64_t len_w) {
    src_w = ensure_packed_bytes(src_w);
    dst_w = ensure_packed_bytes(dst_w);
    uint64_t *sc = (uint64_t *)src_w, *dc = (uint64_t *)dst_w;
    uint64_t slen = sc[1], dlen = dc[1];
    uint64_t soff = nat_to_u64_low(soff_w);
    uint64_t doff = nat_to_u64_low(doff_w);
    uint64_t n = nat_to_u64_low(len_w);
    if (soff >= slen) n = 0ULL;
    else if (n > slen - soff) n = slen - soff;
    uint64_t out_len = (doff + n > dlen) ? (doff + n) : dlen;
    uint64_t ptr = alloc_raw(24ULL + out_len, HDR_BYTE_ARRAY);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = out_len;
    nc[2] = out_len;
    const uint8_t *sb = (const uint8_t *)(sc + 3);
    const uint8_t *db = (const uint8_t *)(dc + 3);
    uint8_t *ob = (uint8_t *)(nc + 3);
    for (uint64_t i = 0; i < dlen; i++) ob[i] = db[i];
    for (uint64_t i = dlen; i < out_len; i++) ob[i] = 0u;
    for (uint64_t i = 0; i < n; i++) ob[doff + i] = sb[soff + i];
    return ptr;
}

/* =========================== UTF-8 String (`0x7F02`) =========================== */

uint64_t ixdev_str_id(uint64_t w) {
    return ensure_packed_bytes(w);
}

static uint64_t utf8_encode_len(uint32_t cp) {
    if (cp < 0x80u) return 1ULL;
    if (cp < 0x800u) return 2ULL;
    if (cp < 0x10000u) return 3ULL;
    return 4ULL;
}

static uint64_t utf8_encode_one(uint8_t *dst, uint32_t cp) {
    if (cp < 0x80u) {
        dst[0] = (uint8_t)cp;
        return 1ULL;
    } else if (cp < 0x800u) {
        dst[0] = (uint8_t)(0xC0u | (cp >> 6));
        dst[1] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 2ULL;
    } else if (cp < 0x10000u) {
        dst[0] = (uint8_t)(0xE0u | (cp >> 12));
        dst[1] = (uint8_t)(0x80u | ((cp >> 6) & 0x3Fu));
        dst[2] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 3ULL;
    } else {
        dst[0] = (uint8_t)(0xF0u | (cp >> 18));
        dst[1] = (uint8_t)(0x80u | ((cp >> 12) & 0x3Fu));
        dst[2] = (uint8_t)(0x80u | ((cp >> 6) & 0x3Fu));
        dst[3] = (uint8_t)(0x80u | (cp & 0x3Fu));
        return 4ULL;
    }
}

uint64_t ixdev_str_of_list(uint64_t list_w) {
    uint64_t total = 0ULL;
    uint64_t cur = list_w;
    while (!is_imm(cur)) {
        uint64_t *node = (uint64_t *)cur;
        total += utf8_encode_len((uint32_t)nat_to_u64_low(node[1]));
        cur = node[2];
    }
    uint64_t ptr = alloc_raw(24ULL + total, HDR_BYTE_ARRAY);
    uint64_t *c = (uint64_t *)ptr;
    c[1] = total;
    c[2] = total;
    uint8_t *dst = (uint8_t *)(c + 3);
    uint64_t pos = 0ULL;
    cur = list_w;
    while (!is_imm(cur)) {
        uint64_t *node = (uint64_t *)cur;
        pos += utf8_encode_one(dst + pos, (uint32_t)nat_to_u64_low(node[1]));
        cur = node[2];
    }
    return ptr;
}

uint64_t ixdev_str_to_list(uint64_t s_w) {
    s_w = ensure_packed_bytes(s_w);
    uint64_t *c = (uint64_t *)s_w;
    uint64_t len = c[1];
    const uint8_t *src = (const uint8_t *)(c + 3);
    /* Decode forward into temporary word array, then cons backwards. */
    uint64_t tmp_arr = alloc_raw((3ULL + len) * 8ULL, HDR_ARRAY_BOXED);
    uint64_t *ta = (uint64_t *)tmp_arr;
    uint64_t n = 0ULL;
    uint64_t i = 0ULL;
    while (i < len) {
        uint8_t b0 = src[i];
        uint32_t cp = b0;
        if (b0 < 0x80u) {
            i += 1ULL;
        } else if ((b0 & 0xE0u) == 0xC0u && i + 1ULL < len) {
            cp = ((uint32_t)(b0 & 0x1Fu) << 6) | (uint32_t)(src[i + 1ULL] & 0x3Fu);
            i += 2ULL;
        } else if ((b0 & 0xF0u) == 0xE0u && i + 2ULL < len) {
            cp = ((uint32_t)(b0 & 0x0Fu) << 12) |
                 ((uint32_t)(src[i + 1ULL] & 0x3Fu) << 6) |
                 (uint32_t)(src[i + 2ULL] & 0x3Fu);
            i += 3ULL;
        } else if ((b0 & 0xF8u) == 0xF0u && i + 3ULL < len) {
            cp = ((uint32_t)(b0 & 0x07u) << 18) |
                 ((uint32_t)(src[i + 1ULL] & 0x3Fu) << 12) |
                 ((uint32_t)(src[i + 2ULL] & 0x3Fu) << 6) |
                 (uint32_t)(src[i + 3ULL] & 0x3Fu);
            i += 4ULL;
        } else {
            i += 1ULL;
        }
        ta[3 + n++] = tag_nat_small((uint64_t)cp);
    }
    ta[1] = n;
    ta[2] = len;
    return ixdev_arr_to_list(tmp_arr);
}

uint64_t ixdev_str_push(uint64_t s_w, uint64_t c_w) {
    s_w = ensure_packed_bytes(s_w);
    uint64_t *sc = (uint64_t *)s_w;
    uint64_t len = sc[1];
    uint32_t cp = (uint32_t)nat_to_u64_low(c_w);
    uint64_t add = utf8_encode_len(cp);
    uint64_t ptr = alloc_raw(24ULL + len + add, HDR_BYTE_ARRAY);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = len + add;
    nc[2] = len + add;
    const uint8_t *sb = (const uint8_t *)(sc + 3);
    uint8_t *db = (uint8_t *)(nc + 3);
    for (uint64_t i = 0; i < len; i++) db[i] = sb[i];
    utf8_encode_one(db + len, cp);
    return ptr;
}

uint64_t ixdev_str_append(uint64_t a_w, uint64_t b_w) {
    a_w = ensure_packed_bytes(a_w);
    b_w = ensure_packed_bytes(b_w);
    uint64_t *ac = (uint64_t *)a_w, *bc = (uint64_t *)b_w;
    uint64_t la = ac[1], lb = bc[1];
    uint64_t ptr = alloc_raw(24ULL + la + lb, HDR_BYTE_ARRAY);
    uint64_t *nc = (uint64_t *)ptr;
    nc[1] = la + lb;
    nc[2] = la + lb;
    const uint8_t *ab = (const uint8_t *)(ac + 3);
    const uint8_t *bb = (const uint8_t *)(bc + 3);
    uint8_t *db = (uint8_t *)(nc + 3);
    for (uint64_t i = 0; i < la; i++) db[i] = ab[i];
    for (uint64_t i = 0; i < lb; i++) db[la + i] = bb[i];
    return ptr;
}

uint64_t ixdev_str_beq(uint64_t a_w, uint64_t b_w) {
    if (a_w == b_w) return WORD_TRUE;
    a_w = ensure_packed_bytes(a_w);
    b_w = ensure_packed_bytes(b_w);
    uint64_t *ac = (uint64_t *)a_w, *bc = (uint64_t *)b_w;
    uint64_t la = ac[1], lb = bc[1];
    if (la != lb) return WORD_FALSE;
    const uint8_t *ab = (const uint8_t *)(ac + 3);
    const uint8_t *bb = (const uint8_t *)(bc + 3);
    for (uint64_t i = 0; i < la; i++) {
        if (ab[i] != bb[i]) return WORD_FALSE;
    }
    return WORD_TRUE;
}

uint64_t ixdev_list_length(uint64_t list_w) {
    uint64_t len = 0ULL;
    uint64_t cur = list_w;
    while (!is_imm(cur)) {
        len++;
        cur = ((uint64_t *)cur)[2];
    }
    return nat_from_u64(len);
}

/* If a root returns a static `.rodata` `BigNat` (`0x7F03`) directly, materialize a mutable
 * copy inside the bump region so `StageExe` `CellsCode`'s in-place decimal renderer accepts it. */
uint64_t ixdev_materialize_ret(uint64_t w) {
    if (__builtin_expect(is_imm(w) || w == 0ULL, 1)) {
        return w;
    }
    uint64_t rbase = *ctx_slot(-24);
    uint64_t rlim  = *ctx_slot(-32);
    if (__builtin_expect(w >= rbase && w < rlim, 1)) {
        return w;
    }
    uint64_t hdr = *(uint64_t *)w;
    uint16_t tag = (uint16_t)((hdr >> 16) & 0xFFFFULL);
    if (tag == 0x7F03u) {
        uint64_t *c = (uint64_t *)w;
        return nat_from_limbs(c + 3, c[1]);
    }
    return w;
}

/*
 * Empirical x86-64 silicon FP determinism sanity oracle.
 *
 * Compiles with:
 *   gcc -O2 -std=c11 -mfma -mavx2 -mavx512f -fno-fast-math -ffp-contract=off \
 *       -Wall -Wextra -Werror verify_x86_silicon_fp.c -o verify_x86_silicon_fp
 *
 * Validates MXCSR = 0x1F80 contract:
 *   1. Exact MXCSR bits (FTZ=0, DAZ=0, RC=RNE, all 6 masked, flags clear).
 *   2. Subnormal preservation under FTZ=0 / DAZ=0.
 *   3. vfmadd213sd / vfmadd213ss corner cases (single rounding, no intermediate
 *      overflow, (0, Inf, qNaN), (0, Inf, 0), sNaN quieting, RNE subnormals).
 *   4. cvttsd2si / cvttss2si exact boundaries (±0, ±0.999..., ±2^63, ±2^31,
 *      ±Inf, qNaN, sNaN) and MXCSR.IE semantics.
 *   5. xorpd/andpd (neg/abs) sNaN non-quieting and MXCSR.IE == 0.
 *   6. minsd/maxsd/minss/maxss x86 asymmetric tie & NaN semantics (returns b).
 *   7. AVX-512 512-bit (8xf64) vfmadd213pd / vminpd / vmaxpd lane parity.
 */
#include <immintrin.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#ifndef MXCSR_CANONICAL
#define MXCSR_CANONICAL 0x1F80u
#endif

#define MXCSR_IE 0x0001u
#define MXCSR_DE 0x0002u
#define MXCSR_ZE 0x0004u
#define MXCSR_OE 0x0008u
#define MXCSR_UE 0x0010u
#define MXCSR_PE 0x0020u
#define MXCSR_FLAG_MASK 0x003Fu

static int g_checks = 0;
static int g_failures = 0;

static void fail_u64(const char *name, uint64_t got, uint64_t exp) {
    fprintf(stderr, "FAIL %s: got=0x%016" PRIx64 " expected=0x%016" PRIx64 "\n",
            name, got, exp);
    g_failures++;
}

static void fail_u32(const char *name, uint32_t got, uint32_t exp) {
    fprintf(stderr, "FAIL %s: got=0x%08" PRIx32 " expected=0x%08" PRIx32 "\n",
            name, got, exp);
    g_failures++;
}

static void check_u64(const char *name, uint64_t got, uint64_t exp) {
    g_checks++;
    if (got != exp) {
        fail_u64(name, got, exp);
    }
}

static void check_u32(const char *name, uint32_t got, uint32_t exp) {
    g_checks++;
    if (got != exp) {
        fail_u32(name, got, exp);
    }
}

static void check_flag(const char *name, uint32_t csr, uint32_t mask, uint32_t exp) {
    g_checks++;
    uint32_t got = csr & mask;
    if (got != exp) {
        fprintf(stderr, "FAIL %s: mxcsr_flags=0x%02" PRIx32 " expected_bits=0x%02" PRIx32 "\n",
                name, got, exp);
        g_failures++;
    }
}

static inline void reset_mxcsr(void) {
    _mm_setcsr(MXCSR_CANONICAL);
}

static inline __m128d f64_bits_to_xmm(uint64_t b) {
    __m128d v = _mm_castsi128_pd(_mm_cvtsi64_si128((long long)b));
    __asm__ volatile("" : "+x"(v));
    return v;
}

static inline uint64_t xmm_to_f64_bits(__m128d v) {
    __asm__ volatile("" : "+x"(v));
    return (uint64_t)_mm_cvtsi128_si64(_mm_castpd_si128(v));
}

static inline __m128 f32_bits_to_xmm(uint32_t b) {
    __m128 v = _mm_castsi128_ps(_mm_cvtsi32_si128((int)b));
    __asm__ volatile("" : "+x"(v));
    return v;
}

static inline uint32_t xmm_to_f32_bits(__m128 v) {
    __asm__ volatile("" : "+x"(v));
    return (uint32_t)_mm_cvtsi128_si32(_mm_castps_si128(v));
}

static uint64_t hw_fma_f64(uint64_t a, uint64_t b, uint64_t c, uint32_t *flags) {
    reset_mxcsr();
    __m128d va = f64_bits_to_xmm(a);
    __m128d vb = f64_bits_to_xmm(b);
    __m128d vc = f64_bits_to_xmm(c);
    __m128d vr = _mm_fmadd_sd(va, vb, vc);
    uint64_t out = xmm_to_f64_bits(vr);
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return out;
}

static uint32_t hw_fma_f32(uint32_t a, uint32_t b, uint32_t c, uint32_t *flags) {
    reset_mxcsr();
    __m128 va = f32_bits_to_xmm(a);
    __m128 vb = f32_bits_to_xmm(b);
    __m128 vc = f32_bits_to_xmm(c);
    __m128 vr = _mm_fmadd_ss(va, vb, vc);
    uint32_t out = xmm_to_f32_bits(vr);
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return out;
}

static uint64_t hw_cvttsd2si(uint64_t a, uint32_t *flags) {
    reset_mxcsr();
    __m128d va = f64_bits_to_xmm(a);
    int64_t r = _mm_cvttsd_si64(va);
    __asm__ volatile("" : "+r"(r));
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return (uint64_t)r;
}

static uint32_t hw_cvttss2si(uint32_t a, uint32_t *flags) {
    reset_mxcsr();
    __m128 va = f32_bits_to_xmm(a);
    int32_t r = _mm_cvttss_si32(va);
    __asm__ volatile("" : "+r"(r));
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return (uint32_t)r;
}

static uint64_t hw_minsd(uint64_t a, uint64_t b, uint32_t *flags) {
    reset_mxcsr();
    __m128d va = f64_bits_to_xmm(a);
    __m128d vb = f64_bits_to_xmm(b);
    __m128d vr = _mm_min_sd(va, vb);
    uint64_t out = xmm_to_f64_bits(vr);
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return out;
}

static uint64_t hw_maxsd(uint64_t a, uint64_t b, uint32_t *flags) {
    reset_mxcsr();
    __m128d va = f64_bits_to_xmm(a);
    __m128d vb = f64_bits_to_xmm(b);
    __m128d vr = _mm_max_sd(va, vb);
    uint64_t out = xmm_to_f64_bits(vr);
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return out;
}

static uint64_t hw_neg_f64(uint64_t a, uint32_t *flags) {
    reset_mxcsr();
    __m128d va = f64_bits_to_xmm(a);
    __m128d sign = f64_bits_to_xmm(0x8000000000000000ULL);
    __m128d vr = _mm_xor_pd(va, sign);
    uint64_t out = xmm_to_f64_bits(vr);
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return out;
}

static uint64_t hw_abs_f64(uint64_t a, uint32_t *flags) {
    reset_mxcsr();
    __m128d va = f64_bits_to_xmm(a);
    __m128d mask = f64_bits_to_xmm(0x7FFFFFFFFFFFFFFFULL);
    __m128d vr = _mm_and_pd(va, mask);
    uint64_t out = xmm_to_f64_bits(vr);
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return out;
}

static uint32_t hw_neg_f32(uint32_t a, uint32_t *flags) {
    reset_mxcsr();
    __m128 va = f32_bits_to_xmm(a);
    __m128 sign = f32_bits_to_xmm(0x80000000u);
    __m128 vr = _mm_xor_ps(va, sign);
    uint32_t out = xmm_to_f32_bits(vr);
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return out;
}

static uint32_t hw_abs_f32(uint32_t a, uint32_t *flags) {
    reset_mxcsr();
    __m128 va = f32_bits_to_xmm(a);
    __m128 mask = f32_bits_to_xmm(0x7FFFFFFFu);
    __m128 vr = _mm_and_ps(va, mask);
    uint32_t out = xmm_to_f32_bits(vr);
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return out;
}

static uint64_t hw_add_f64(uint64_t a, uint64_t b, uint32_t *flags) {
    reset_mxcsr();
    __m128d va = f64_bits_to_xmm(a);
    __m128d vb = f64_bits_to_xmm(b);
    __m128d vr = _mm_add_sd(va, vb);
    uint64_t out = xmm_to_f64_bits(vr);
    *flags = _mm_getcsr() & MXCSR_FLAG_MASK;
    return out;
}

int main(void) {
    uint32_t flags = 0;

    /* 1. MXCSR canonical 0x1F80 check */
    uint32_t init_csr = _mm_getcsr();
    reset_mxcsr();
    uint32_t csr = _mm_getcsr();
    printf("mxcsr_initial=0x%04" PRIx32 " mxcsr_canonical=0x%04" PRIx32 " mxcsr_readback=0x%04" PRIx32 "\n",
           init_csr, (uint32_t)MXCSR_CANONICAL, csr);
    check_u32("mxcsr_eq_0x1f80", csr, 0x1F80u);

    /* 2. Subnormal preservation (FTZ=0, DAZ=0) */
    uint64_t sub_r = hw_add_f64(0x0000000000000001ULL, 0x0000000000000001ULL, &flags);
    check_u64("subnormal_add_ftz0", sub_r, 0x0000000000000002ULL);
    check_flag("subnormal_add_no_ie_ue", flags, MXCSR_IE | MXCSR_UE, 0u);
    uint64_t sub_zero = hw_add_f64(0x0000000000000001ULL, 0x0000000000000000ULL, &flags);
    check_u64("subnormal_plus_zero_daz0", sub_zero, 0x0000000000000001ULL);

    /* 3. FMA corner cases */
    const uint64_t f64_pzero = 0x0000000000000000ULL;
    const uint64_t f64_nzero = 0x8000000000000000ULL;
    const uint64_t f64_one = 0x3FF0000000000000ULL;
    const uint64_t f64_mone = 0xBFF0000000000000ULL;
    const uint64_t f64_two = 0x4000000000000000ULL;
    const uint64_t f64_pinf = 0x7FF0000000000000ULL;
    const uint64_t f64_ninf = 0xFFF0000000000000ULL;
    const uint64_t f64_qnan = 0x7FF8000000000000ULL;
    const uint64_t f64_qnan_pay = 0x7FF8000000000123ULL;
    const uint64_t f64_indef = 0xFFF8000000000000ULL;
    const uint64_t f64_snan = 0x7FF0000000000001ULL;
    const uint64_t f64_nsnan = 0xFFF0000000000042ULL;
    const uint64_t f64_max = 0x7FEFFFFFFFFFFFFFULL;
    const uint64_t f64_one_p_eps = 0x3FF0000000000001ULL; /* 1 + 2^-52 */
    const uint64_t f64_one_m_eps = 0x3FEFFFFFFFFFFFFFULL; /* 1 - 2^-53 */

    /* (1 + 2^-52) * (1 - 2^-53) - 1 = 2^-53 - 2^-105 = 0x3C9FFFFFFFFFFFFE (exact, PE=0) */
    uint64_t r = hw_fma_f64(f64_one_p_eps, f64_one_m_eps, f64_mone, &flags);
    check_u64("fma_f64_exact_cancel", r, 0x3C9FFFFFFFFFFFFEULL);
    check_flag("fma_f64_exact_cancel_pe", flags, MXCSR_PE, 0u);

    /* (1 + 2^-52) * (1 + 2^-52) - 1 = 2^-51 + 2^-104 -> 2^-51 (0x3CC...), PE=1 */
    r = hw_fma_f64(f64_one_p_eps, f64_one_p_eps, f64_mone, &flags);
    check_u64("fma_f64_double_eps", r, 0x3CC0000000000000ULL);
    check_flag("fma_f64_double_eps_pe", flags, MXCSR_PE, MXCSR_PE);

    /* No intermediate overflow: DBL_MAX * 2 - DBL_MAX = DBL_MAX */
    r = hw_fma_f64(f64_max, f64_two, f64_max ^ 0x8000000000000000ULL, &flags);
    check_u64("fma_f64_no_interm_ovf", r, f64_max);
    check_flag("fma_f64_no_interm_ovf_oe", flags, MXCSR_OE, 0u);

    /* fma(0, +Inf, qNaN_payload): x86 propagates c (qNaN_payload) and check IE flag */
    r = hw_fma_f64(f64_pzero, f64_pinf, f64_qnan_pay, &flags);
    printf("obs fma(0, +Inf, 0x%016" PRIx64 ") = 0x%016" PRIx64 " flags=0x%02" PRIx32 "\n",
           f64_qnan_pay, r, flags);
    check_u64("fma_f64_0_inf_qnan_pay", r, f64_qnan_pay);
    /* Intel SDM: vfmadd213sd(0, +Inf, qNaN) returns qNaN without raising IE on x86. */
    check_flag("fma_f64_0_inf_qnan_pay_ie_clear", flags, MXCSR_IE, 0u);

    /* fma(0, +Inf, 0): returns x86 indefinite -qNaN and raises IE */
    r = hw_fma_f64(f64_pzero, f64_pinf, f64_pzero, &flags);
    check_u64("fma_f64_0_inf_0", r, f64_indef);
    check_flag("fma_f64_0_inf_0_ie", flags, MXCSR_IE, MXCSR_IE);

    /* fma(sNaN, 1, 2): quiets sNaN and raises IE */
    r = hw_fma_f64(f64_snan, f64_one, f64_two, &flags);
    check_u64("fma_f64_snan_quiet", r, f64_snan | 0x0008000000000000ULL);
    check_flag("fma_f64_snan_ie", flags, MXCSR_IE, MXCSR_IE);

    /* fma_f32 subnormal RNE ties: min_subnormal * 1.5 + 0 -> 2 * min_subnormal */
    uint32_t rf = hw_fma_f32(0x00000001u, 0x3FC00000u, 0x00000000u, &flags);
    check_u32("fma_f32_subnorm_rne_up", rf, 0x00000002u);
    /* min_subnormal * 0.5 + 0 -> +0.0 (tie to even) */
    rf = hw_fma_f32(0x00000001u, 0x3F000000u, 0x00000000u, &flags);
    check_u32("fma_f32_subnorm_rne_even0", rf, 0x00000000u);

    /* 4. cvttsd2si / cvttss2si boundaries */
    const uint64_t int64_indef = 0x8000000000000000ULL;
    const uint32_t int32_indef = 0x80000000u;

    check_u64("cvttsd2si_pzero", hw_cvttsd2si(f64_pzero, &flags), 0ULL);
    check_flag("cvttsd2si_pzero_flags", flags, MXCSR_FLAG_MASK, 0u);
    check_u64("cvttsd2si_nzero", hw_cvttsd2si(f64_nzero, &flags), 0ULL);
    check_flag("cvttsd2si_nzero_flags", flags, MXCSR_FLAG_MASK, 0u);
    check_u64("cvttsd2si_0_999", hw_cvttsd2si(0x3FEFFFFFFFFFFFFFULL, &flags), 0ULL);
    check_flag("cvttsd2si_0_999_pe", flags, MXCSR_PE | MXCSR_IE, MXCSR_PE);
    check_u64("cvttsd2si_m1_999", hw_cvttsd2si(0xBFFFFFFFFFFFFFFFULL, &flags), (uint64_t)(int64_t)(-1));
    check_flag("cvttsd2si_m1_999_pe", flags, MXCSR_PE | MXCSR_IE, MXCSR_PE);
    /* Largest f64 < 2^63: 2^63 - 1024 = 0x43DFFFFFFFFFFFFF */
    check_u64("cvttsd2si_max_in_range", hw_cvttsd2si(0x43DFFFFFFFFFFFFFULL, &flags), 0x7FFFFFFFFFFFFC00ULL);
    check_flag("cvttsd2si_max_in_range_flags", flags, MXCSR_IE, 0u);
    /* +2^63 overflows i64 -> indefinite + IE */
    check_u64("cvttsd2si_p2p63_ovf", hw_cvttsd2si(0x43E0000000000000ULL, &flags), int64_indef);
    check_flag("cvttsd2si_p2p63_ie", flags, MXCSR_IE, MXCSR_IE);
    /* -2^63 is exact INT64_MIN, NO IE */
    check_u64("cvttsd2si_m2p63_exact", hw_cvttsd2si(0xC3E0000000000000ULL, &flags), int64_indef);
    check_flag("cvttsd2si_m2p63_no_ie", flags, MXCSR_IE, 0u);
    /* nextafter(-2^63, -Inf) overflows i64 -> indefinite + IE */
    check_u64("cvttsd2si_below_m2p63", hw_cvttsd2si(0xC3E0000000000001ULL, &flags), int64_indef);
    check_flag("cvttsd2si_below_m2p63_ie", flags, MXCSR_IE, MXCSR_IE);
    check_u64("cvttsd2si_pinf", hw_cvttsd2si(f64_pinf, &flags), int64_indef);
    check_flag("cvttsd2si_pinf_ie", flags, MXCSR_IE, MXCSR_IE);
    check_u64("cvttsd2si_ninf", hw_cvttsd2si(f64_ninf, &flags), int64_indef);
    check_flag("cvttsd2si_ninf_ie", flags, MXCSR_IE, MXCSR_IE);
    check_u64("cvttsd2si_qnan", hw_cvttsd2si(f64_qnan, &flags), int64_indef);
    check_flag("cvttsd2si_qnan_ie", flags, MXCSR_IE, MXCSR_IE);
    check_u64("cvttsd2si_snan", hw_cvttsd2si(f64_snan, &flags), int64_indef);
    check_flag("cvttsd2si_snan_ie", flags, MXCSR_IE, MXCSR_IE);

    /* f32 cvttss2si ±2^31 boundaries */
    check_u32("cvttss2si_max_in_range", hw_cvttss2si(0x4EFFFFFFu, &flags), 0x7FFFFF80u);
    check_flag("cvttss2si_max_in_range_no_ie", flags, MXCSR_IE, 0u);
    check_u32("cvttss2si_p2p31_ovf", hw_cvttss2si(0x4F000000u, &flags), int32_indef);
    check_flag("cvttss2si_p2p31_ie", flags, MXCSR_IE, MXCSR_IE);
    check_u32("cvttss2si_m2p31_exact", hw_cvttss2si(0xCF000000u, &flags), int32_indef);
    check_flag("cvttss2si_m2p31_no_ie", flags, MXCSR_IE, 0u);
    check_u32("cvttss2si_below_m2p31", hw_cvttss2si(0xCF000001u, &flags), int32_indef);
    check_flag("cvttss2si_below_m2p31_ie", flags, MXCSR_IE, MXCSR_IE);

    /* 5. neg/abs sNaN non-quieting */
    check_u64("neg_f64_snan_nonquiet", hw_neg_f64(f64_snan, &flags), 0xFFF0000000000001ULL);
    check_flag("neg_f64_snan_no_flags", flags, MXCSR_FLAG_MASK, 0u);
    check_u64("abs_f64_nsnan_nonquiet", hw_abs_f64(f64_nsnan, &flags), 0x7FF0000000000042ULL);
    check_flag("abs_f64_nsnan_no_flags", flags, MXCSR_FLAG_MASK, 0u);
    check_u32("neg_f32_snan_nonquiet", hw_neg_f32(0x7F800001u, &flags), 0xFF800001u);
    check_flag("neg_f32_snan_no_flags", flags, MXCSR_FLAG_MASK, 0u);
    check_u32("abs_f32_nsnan_nonquiet", hw_abs_f32(0xFF800042u, &flags), 0x7F800042u);
    check_flag("abs_f32_nsnan_no_flags", flags, MXCSR_FLAG_MASK, 0u);

    /* 6. minsd/maxsd x86 tie & NaN semantics (always selects second operand on tie/NaN) */
    check_u64("minsd_p0_n0", hw_minsd(f64_pzero, f64_nzero, &flags), f64_nzero);
    check_u64("minsd_n0_p0", hw_minsd(f64_nzero, f64_pzero, &flags), f64_pzero);
    check_u64("maxsd_p0_n0", hw_maxsd(f64_pzero, f64_nzero, &flags), f64_nzero);
    check_u64("maxsd_n0_p0", hw_maxsd(f64_nzero, f64_pzero, &flags), f64_pzero);
    check_u64("minsd_qnan_1", hw_minsd(f64_qnan_pay, f64_one, &flags), f64_one);
    check_flag("minsd_qnan_1_ie", flags, MXCSR_IE, MXCSR_IE);
    check_u64("minsd_1_qnan", hw_minsd(f64_one, f64_qnan_pay, &flags), f64_qnan_pay);
    check_flag("minsd_1_qnan_ie", flags, MXCSR_IE, MXCSR_IE);
    check_u64("maxsd_snan_1", hw_maxsd(f64_snan, f64_one, &flags), f64_one);
    check_flag("maxsd_snan_1_ie", flags, MXCSR_IE, MXCSR_IE);
    r = hw_maxsd(f64_one, f64_snan, &flags);
    printf("obs maxsd(1.0, sNaN) = 0x%016" PRIx64 " flags=0x%02" PRIx32 "\n", r, flags);
    check_u64("maxsd_1_snan_returns_src2_unquiet", r, f64_snan);
    check_flag("maxsd_1_snan_ie", flags, MXCSR_IE, MXCSR_IE);

    /* 7. AVX-512 8-lane parity check */
    reset_mxcsr();
    uint64_t va_bits[8] = {
        f64_pzero, f64_nzero, f64_one_p_eps, f64_max,
        f64_qnan_pay, f64_one, f64_snan, f64_pzero
    };
    uint64_t vb_bits[8] = {
        f64_nzero, f64_pzero, f64_one_m_eps, f64_two,
        f64_one, f64_qnan_pay, f64_one, f64_pinf
    };
    uint64_t vc_bits[8] = {
        f64_pzero, f64_pzero, f64_mone, f64_max ^ 0x8000000000000000ULL,
        f64_two, f64_two, f64_two, f64_pzero
    };
    __m512d z_a = _mm512_loadu_pd((const double *)va_bits);
    __m512d z_b = _mm512_loadu_pd((const double *)vb_bits);
    __m512d z_c = _mm512_loadu_pd((const double *)vc_bits);
    __asm__ volatile("" : "+v"(z_a), "+v"(z_b), "+v"(z_c));
    __m512d z_fma = _mm512_fmadd_pd(z_a, z_b, z_c);
    __m512d z_min = _mm512_min_pd(z_a, z_b);
    __m512d z_max = _mm512_max_pd(z_a, z_b);
    uint64_t fma_out[8], min_out[8], max_out[8];
    _mm512_storeu_pd((double *)fma_out, z_fma);
    _mm512_storeu_pd((double *)min_out, z_min);
    _mm512_storeu_pd((double *)max_out, z_max);
    for (int lane = 0; lane < 8; lane++) {
        uint32_t lf = 0;
        char label[64];
        snprintf(label, sizeof(label), "avx512_fma_lane%d", lane);
        check_u64(label, fma_out[lane], hw_fma_f64(va_bits[lane], vb_bits[lane], vc_bits[lane], &lf));
        snprintf(label, sizeof(label), "avx512_min_lane%d", lane);
        check_u64(label, min_out[lane], hw_minsd(va_bits[lane], vb_bits[lane], &lf));
        snprintf(label, sizeof(label), "avx512_max_lane%d", lane);
        check_u64(label, max_out[lane], hw_maxsd(va_bits[lane], vb_bits[lane], &lf));
    }

    printf("silicon_fp_summary checks=%d failures=%d\n", g_checks, g_failures);
    return g_failures == 0 ? 0 : 1;
}

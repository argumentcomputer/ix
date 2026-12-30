/*
 * Multi-threaded exhaustive binary32 (2^32) differential FP oracle sweep.
 *
 * Tests: expf, rsqrtf, tanhf, siluf, geluf, sinf, cosf.
 *
 * Reference backend:
 *   - Compiled with -DHAVE_MPFR: 256-bit MPFR (MPFR_RNDN) rounded once to f32.
 *   - Fallback (no mpfr.h headers): IEEE-754 binary64 (double, -lm) rounded
 *     once to f32. Reported explicitly as "binary64_fallback" in output.
 */
#define _GNU_SOURCE

#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#ifdef HAVE_MPFR
#include <mpfr.h>
#define REF_BACKEND_NAME "mpfr_256"
#else
#define REF_BACKEND_NAME "binary64_fallback"
#endif

#define INV_SQRT2_F 0.7071067811865475f
#define INV_SQRT2_D 0.70710678118654752440084436210485
#define F32_QNAN_BITS 0x7FC00000u
#define TOTAL_F32_INPUTS UINT64_C(0x100000000)

typedef enum {
    OP_EXPF = 0,
    OP_RSQRTF,
    OP_TANHF,
    OP_SILUF,
    OP_GELUF,
    OP_SINF,
    OP_COSF,
    OP_COUNT
} fp_op_t;

static const char *const OP_NAMES[OP_COUNT] = {
    "expf", "rsqrtf", "tanhf", "siluf", "geluf", "sinf", "cosf"
};

static inline float u32_to_f32(uint32_t u) {
    float f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline uint32_t f32_to_u32(float f) {
    uint32_t u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

static inline int f32_is_nan(uint32_t u) {
    return ((u & 0x7F800000u) == 0x7F800000u) && ((u & 0x007FFFFFu) != 0u);
}

static inline int f32_is_inf(uint32_t u) {
    return (u & 0x7FFFFFFFu) == 0x7F800000u;
}

static inline int f32_is_zero(uint32_t u) {
    return (u & 0x7FFFFFFFu) == 0u;
}

static inline int f32_is_subnormal(uint32_t u) {
    return ((u & 0x7F800000u) == 0u) && ((u & 0x007FFFFFu) != 0u);
}

static inline uint32_t f32_order(uint32_t u) {
    if (u & 0x80000000u) {
        return 0x80000000u - (u & 0x7FFFFFFFu);
    }
    return u + 0x80000000u;
}

static inline uint64_t f32_ulp_dist(uint32_t a, uint32_t b) {
    uint32_t oa = f32_order(a);
    uint32_t ob = f32_order(b);
    return (oa >= ob) ? (uint64_t)(oa - ob) : (uint64_t)(ob - oa);
}

static inline uint32_t eval_dut(fp_op_t op, uint32_t in_bits) {
    float x = u32_to_f32(in_bits);
    float y = 0.0f;
    switch (op) {
    case OP_EXPF:
        y = expf(x);
        break;
    case OP_RSQRTF:
        /* IEEE 754-2019 rSqrt edge rules: ±0 -> ±Inf, <0 -> qNaN, +Inf -> +0 */
        if (f32_is_zero(in_bits)) {
            return (in_bits & 0x80000000u) ? 0xFF800000u : 0x7F800000u;
        }
        if (f32_is_nan(in_bits)) {
            return in_bits | 0x00400000u;
        }
        if (in_bits & 0x80000000u) {
            return F32_QNAN_BITS;
        }
        if (in_bits == 0x7F800000u) {
            return 0x00000000u;
        }
        y = 1.0f / sqrtf(x);
        break;
    case OP_TANHF:
        y = tanhf(x);
        break;
    case OP_SILUF:
        if (f32_is_nan(in_bits)) {
            return in_bits | 0x00400000u;
        }
        y = x / (1.0f + expf(-x));
        break;
    case OP_GELUF:
        if (f32_is_nan(in_bits)) {
            return in_bits | 0x00400000u;
        }
        y = 0.5f * x * (1.0f + erff(x * INV_SQRT2_F));
        break;
    case OP_SINF:
        y = sinf(x);
        break;
    case OP_COSF:
        y = cosf(x);
        break;
    default:
        return F32_QNAN_BITS;
    }
    return f32_to_u32(y);
}

#ifdef HAVE_MPFR
typedef struct {
    mpfr_t x;
    mpfr_t y;
    mpfr_t t1;
    mpfr_t t2;
    mpfr_t inv_sqrt2;
} mpfr_scratch_t;

static void mpfr_scratch_init(mpfr_scratch_t *s) {
    const mpfr_prec_t prec = 256;
    mpfr_init2(s->x, prec);
    mpfr_init2(s->y, prec);
    mpfr_init2(s->t1, prec);
    mpfr_init2(s->t2, prec);
    mpfr_init2(s->inv_sqrt2, prec);
    mpfr_set_ui(s->t1, 2, MPFR_RNDN);
    mpfr_sqrt(s->t2, s->t1, MPFR_RNDN);
    mpfr_ui_div(s->inv_sqrt2, 1, s->t2, MPFR_RNDN);
}

static void mpfr_scratch_clear(mpfr_scratch_t *s) {
    mpfr_clear(s->x);
    mpfr_clear(s->y);
    mpfr_clear(s->t1);
    mpfr_clear(s->t2);
    mpfr_clear(s->inv_sqrt2);
}

static uint32_t eval_ref(fp_op_t op, uint32_t in_bits, mpfr_scratch_t *s) {
    if (f32_is_nan(in_bits)) {
        return F32_QNAN_BITS;
    }
    if (op == OP_RSQRTF) {
        if (f32_is_zero(in_bits)) {
            return (in_bits & 0x80000000u) ? 0xFF800000u : 0x7F800000u;
        }
        if (in_bits & 0x80000000u) {
            return F32_QNAN_BITS;
        }
        if (in_bits == 0x7F800000u) {
            return 0x00000000u;
        }
    }
    mpfr_set_flt(s->x, u32_to_f32(in_bits), MPFR_RNDN);
    switch (op) {
    case OP_EXPF:
        mpfr_exp(s->y, s->x, MPFR_RNDN);
        break;
    case OP_RSQRTF:
        mpfr_sqrt(s->t1, s->x, MPFR_RNDN);
        mpfr_ui_div(s->y, 1, s->t1, MPFR_RNDN);
        break;
    case OP_TANHF:
        mpfr_tanh(s->y, s->x, MPFR_RNDN);
        break;
    case OP_SILUF:
        mpfr_neg(s->t1, s->x, MPFR_RNDN);
        mpfr_exp(s->t2, s->t1, MPFR_RNDN);
        mpfr_add_ui(s->t2, s->t2, 1, MPFR_RNDN);
        mpfr_div(s->y, s->x, s->t2, MPFR_RNDN);
        break;
    case OP_GELUF:
        mpfr_mul(s->t1, s->x, s->inv_sqrt2, MPFR_RNDN);
        mpfr_erf(s->t2, s->t1, MPFR_RNDN);
        mpfr_add_ui(s->t2, s->t2, 1, MPFR_RNDN);
        mpfr_mul(s->y, s->x, s->t2, MPFR_RNDN);
        mpfr_mul_2si(s->y, s->y, -1, MPFR_RNDN);
        break;
    case OP_SINF:
        mpfr_sin(s->y, s->x, MPFR_RNDN);
        break;
    case OP_COSF:
        mpfr_cos(s->y, s->x, MPFR_RNDN);
        break;
    default:
        return F32_QNAN_BITS;
    }
    return f32_to_u32(mpfr_get_flt(s->y, MPFR_RNDN));
}
#else
typedef struct {
    int unused;
} mpfr_scratch_t;

static inline void mpfr_scratch_init(mpfr_scratch_t *s) { s->unused = 0; }
static inline void mpfr_scratch_clear(mpfr_scratch_t *s) { (void)s; }

static inline uint32_t eval_ref(fp_op_t op, uint32_t in_bits, mpfr_scratch_t *s) {
    (void)s;
    if (f32_is_nan(in_bits)) {
        return F32_QNAN_BITS;
    }
    double x = (double)u32_to_f32(in_bits);
    double y = 0.0;
    switch (op) {
    case OP_EXPF:
        y = exp(x);
        break;
    case OP_RSQRTF:
        if (f32_is_zero(in_bits)) {
            return (in_bits & 0x80000000u) ? 0xFF800000u : 0x7F800000u;
        }
        if (in_bits & 0x80000000u) {
            return F32_QNAN_BITS;
        }
        if (in_bits == 0x7F800000u) {
            return 0x00000000u;
        }
        y = 1.0 / sqrt(x);
        break;
    case OP_TANHF:
        y = tanh(x);
        break;
    case OP_SILUF:
        y = x / (1.0 + exp(-x));
        break;
    case OP_GELUF:
        y = 0.5 * x * (1.0 + erf(x * INV_SQRT2_D));
        break;
    case OP_SINF:
        y = sin(x);
        break;
    case OP_COSF:
        y = cos(x);
        break;
    default:
        return F32_QNAN_BITS;
    }
    return f32_to_u32((float)y);
}
#endif

typedef struct {
    uint64_t total;
    uint64_t finite;
    uint64_t zero;
    uint64_t subnormal;
    uint64_t inf;
    uint64_t nan;
    uint64_t ulp_gt_0;
    uint64_t ulp_gt_1;
    uint64_t ulp_gt_4;
    uint64_t nonfinite_mismatch;
    uint64_t sign_zero_mismatch;
    uint64_t max_ulp;
    uint32_t worst_in;
    uint32_t worst_dut;
    uint32_t worst_ref;
    int has_worst;
} sweep_stats_t;

typedef struct {
    fp_op_t op;
    uint64_t start;
    uint64_t end;
    uint64_t stride;
    sweep_stats_t stats;
} worker_arg_t;

static void merge_stats(sweep_stats_t *dst, const sweep_stats_t *src) {
    dst->total += src->total;
    dst->finite += src->finite;
    dst->zero += src->zero;
    dst->subnormal += src->subnormal;
    dst->inf += src->inf;
    dst->nan += src->nan;
    dst->ulp_gt_0 += src->ulp_gt_0;
    dst->ulp_gt_1 += src->ulp_gt_1;
    dst->ulp_gt_4 += src->ulp_gt_4;
    dst->nonfinite_mismatch += src->nonfinite_mismatch;
    dst->sign_zero_mismatch += src->sign_zero_mismatch;
    if (src->has_worst) {
        int replace = !dst->has_worst
            || (src->max_ulp > dst->max_ulp)
            || (src->max_ulp == dst->max_ulp && src->worst_in < dst->worst_in);
        if (replace) {
            dst->has_worst = 1;
            dst->max_ulp = src->max_ulp;
            dst->worst_in = src->worst_in;
            dst->worst_dut = src->worst_dut;
            dst->worst_ref = src->worst_ref;
        }
    }
}

static void *worker_fn(void *ptr) {
    worker_arg_t *arg = (worker_arg_t *)ptr;
    sweep_stats_t st;
    memset(&st, 0, sizeof(st));
    mpfr_scratch_t scratch;
    mpfr_scratch_init(&scratch);

    uint64_t stride = arg->stride;
    uint64_t first = ((arg->start + stride - 1u) / stride) * stride;
    for (uint64_t i = first; i < arg->end; i += stride) {
        uint32_t in_bits = (uint32_t)i;
        st.total++;
        if (f32_is_nan(in_bits)) {
            st.nan++;
        } else if (f32_is_inf(in_bits)) {
            st.inf++;
        } else {
            st.finite++;
            if (f32_is_zero(in_bits)) {
                st.zero++;
            } else if (f32_is_subnormal(in_bits)) {
                st.subnormal++;
            }
        }

        uint32_t dut = eval_dut(arg->op, in_bits);
        uint32_t ref = eval_ref(arg->op, in_bits, &scratch);

        int dut_nan = f32_is_nan(dut);
        int ref_nan = f32_is_nan(ref);
        if (dut_nan && ref_nan) {
            continue;
        }
        if (dut_nan != ref_nan) {
            st.nonfinite_mismatch++;
            continue;
        }
        int dut_inf = f32_is_inf(dut);
        int ref_inf = f32_is_inf(ref);
        if (dut_inf || ref_inf) {
            if (dut != ref) {
                st.nonfinite_mismatch++;
            }
            continue;
        }
        if (f32_is_zero(dut) && f32_is_zero(ref) && dut != ref) {
            st.sign_zero_mismatch++;
        }
        uint64_t ulp = f32_ulp_dist(dut, ref);
        if (ulp > 0u) {
            st.ulp_gt_0++;
            if (ulp > 1u) {
                st.ulp_gt_1++;
                if (ulp > 4u) {
                    st.ulp_gt_4++;
                }
            }
        }
        if (!st.has_worst || ulp > st.max_ulp
            || (ulp == st.max_ulp && in_bits < st.worst_in)) {
            st.has_worst = 1;
            st.max_ulp = ulp;
            st.worst_in = in_bits;
            st.worst_dut = dut;
            st.worst_ref = ref;
        }
    }

    mpfr_scratch_clear(&scratch);
    arg->stats = st;
    return NULL;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static int parse_ops(const char *spec, int selected[OP_COUNT]) {
    memset(selected, 0, OP_COUNT * sizeof(int));
    if (strcmp(spec, "all") == 0) {
        for (int i = 0; i < OP_COUNT; i++) {
            selected[i] = 1;
        }
        return 0;
    }
    char *copy = strdup(spec);
    if (!copy) {
        return -1;
    }
    char *save = NULL;
    char *tok = strtok_r(copy, ",", &save);
    while (tok) {
        int found = 0;
        for (int i = 0; i < OP_COUNT; i++) {
            if (strcmp(tok, OP_NAMES[i]) == 0) {
                selected[i] = 1;
                found = 1;
                break;
            }
        }
        if (!found) {
            fprintf(stderr, "unknown op: %s\n", tok);
            free(copy);
            return -1;
        }
        tok = strtok_r(NULL, ",", &save);
    }
    free(copy);
    return 0;
}

static int parse_u64(const char *s, uint64_t *out) {
    if (!s || *s == '\0') {
        return -1;
    }
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || *end != '\0' || v == 0) {
        return -1;
    }
    *out = (uint64_t)v;
    return 0;
}

static void usage(const char *prog) {
    fprintf(stderr,
            "usage: %s [--threads N] [--stride S] [--ops all|expf,rsqrtf,...] "
            "[--json PATH]\n",
            prog);
}

int main(int argc, char **argv) {
    long nproc = sysconf(_SC_NPROCESSORS_ONLN);
    if (nproc < 1) {
        nproc = 1;
    }
    if (nproc > 256) {
        nproc = 256;
    }
    uint64_t threads = (uint64_t)nproc;
    uint64_t stride = 1u;
    const char *json_path = NULL;
    int selected[OP_COUNT];
    for (int i = 0; i < OP_COUNT; i++) {
        selected[i] = 1;
    }

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            if (parse_u64(argv[++i], &threads) != 0 || threads > 256u) {
                fprintf(stderr, "invalid --threads (must be 1..256)\n");
                return 2;
            }
        } else if (strcmp(argv[i], "--stride") == 0 && i + 1 < argc) {
            if (parse_u64(argv[++i], &stride) != 0 || stride > TOTAL_F32_INPUTS) {
                fprintf(stderr, "invalid --stride (must be 1..2^32)\n");
                return 2;
            }
        } else if (strcmp(argv[i], "--ops") == 0 && i + 1 < argc) {
            if (parse_ops(argv[++i], selected) != 0) {
                return 2;
            }
        } else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) {
            json_path = argv[++i];
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            usage(argv[0]);
            return 0;
        } else {
            usage(argv[0]);
            return 2;
        }
    }

    FILE *jf = NULL;
    if (json_path) {
        jf = fopen(json_path, "w");
        if (!jf) {
            fprintf(stderr, "failed to open %s: %s\n", json_path, strerror(errno));
            return 1;
        }
        fprintf(jf,
                "{\n  \"reference_backend\": \"%s\",\n  \"threads\": %" PRIu64
                ",\n  \"stride\": %" PRIu64 ",\n  \"results\": [\n",
                REF_BACKEND_NAME, threads, stride);
    }

    worker_arg_t *args = (worker_arg_t *)calloc((size_t)threads, sizeof(worker_arg_t));
    pthread_t *tids = (pthread_t *)calloc((size_t)threads, sizeof(pthread_t));
    if (!args || !tids) {
        fprintf(stderr, "out of memory\n");
        free(args);
        free(tids);
        if (jf) {
            fclose(jf);
        }
        return 1;
    }

    int first_json = 1;
    for (int op = 0; op < OP_COUNT; op++) {
        if (!selected[op]) {
            continue;
        }
        double t0 = now_sec();
        uint64_t chunk = (TOTAL_F32_INPUTS + threads - 1u) / threads;
        for (uint64_t t = 0; t < threads; t++) {
            uint64_t start = t * chunk;
            uint64_t end = start + chunk;
            if (start > TOTAL_F32_INPUTS) {
                start = TOTAL_F32_INPUTS;
            }
            if (end > TOTAL_F32_INPUTS) {
                end = TOTAL_F32_INPUTS;
            }
            args[t].op = (fp_op_t)op;
            args[t].start = start;
            args[t].end = end;
            args[t].stride = stride;
            memset(&args[t].stats, 0, sizeof(args[t].stats));
            if (pthread_create(&tids[t], NULL, worker_fn, &args[t]) != 0) {
                fprintf(stderr, "pthread_create failed\n");
                for (uint64_t j = 0; j < t; j++) {
                    pthread_join(tids[j], NULL);
                }
                free(args);
                free(tids);
                if (jf) {
                    fclose(jf);
                }
                return 1;
            }
        }
        sweep_stats_t total;
        memset(&total, 0, sizeof(total));
        for (uint64_t t = 0; t < threads; t++) {
            pthread_join(tids[t], NULL);
            merge_stats(&total, &args[t].stats);
        }
        double elapsed = now_sec() - t0;

        printf("op=%-6s backend=%s stride=%" PRIu64 " threads=%" PRIu64
               " total=%" PRIu64 " max_ulp=%" PRIu64
               " worst_in=0x%08" PRIx32 " dut=0x%08" PRIx32 " ref=0x%08" PRIx32
               " ulp_gt_0=%" PRIu64 " ulp_gt_1=%" PRIu64 " ulp_gt_4=%" PRIu64
               " nonfinite_mm=%" PRIu64 " sign_zero_mm=%" PRIu64 " sec=%.3f\n",
               OP_NAMES[op], REF_BACKEND_NAME, stride, threads, total.total,
               total.max_ulp, total.worst_in, total.worst_dut, total.worst_ref,
               total.ulp_gt_0, total.ulp_gt_1, total.ulp_gt_4,
               total.nonfinite_mismatch, total.sign_zero_mismatch, elapsed);
        fflush(stdout);

        if (jf) {
            fprintf(jf,
                    "%s    {\n"
                    "      \"op\": \"%s\",\n"
                    "      \"total\": %" PRIu64 ",\n"
                    "      \"finite\": %" PRIu64 ",\n"
                    "      \"zero\": %" PRIu64 ",\n"
                    "      \"subnormal\": %" PRIu64 ",\n"
                    "      \"inf\": %" PRIu64 ",\n"
                    "      \"nan\": %" PRIu64 ",\n"
                    "      \"max_ulp\": %" PRIu64 ",\n"
                    "      \"worst_in\": \"0x%08" PRIx32 "\",\n"
                    "      \"worst_dut\": \"0x%08" PRIx32 "\",\n"
                    "      \"worst_ref\": \"0x%08" PRIx32 "\",\n"
                    "      \"ulp_gt_0\": %" PRIu64 ",\n"
                    "      \"ulp_gt_1\": %" PRIu64 ",\n"
                    "      \"ulp_gt_4\": %" PRIu64 ",\n"
                    "      \"nonfinite_mismatch\": %" PRIu64 ",\n"
                    "      \"sign_zero_mismatch\": %" PRIu64 ",\n"
                    "      \"elapsed_sec\": %.6f\n"
                    "    }",
                    first_json ? "" : ",\n", OP_NAMES[op], total.total,
                    total.finite, total.zero, total.subnormal, total.inf,
                    total.nan, total.max_ulp, total.worst_in, total.worst_dut,
                    total.worst_ref, total.ulp_gt_0, total.ulp_gt_1,
                    total.ulp_gt_4, total.nonfinite_mismatch,
                    total.sign_zero_mismatch, elapsed);
            first_json = 0;
        }
    }

    if (jf) {
        fprintf(jf, "\n  ]\n}\n");
        fclose(jf);
    }
    free(args);
    free(tids);
    return 0;
}

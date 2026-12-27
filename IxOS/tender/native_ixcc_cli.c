/*
 * Freestanding Zero-Libc Multi-Stage Native CLI Host for Self-Hosted IxCC (`ixcc-native`)
 *
 * Links all 21 pure-Ix self-hosted compiler stages into ONE 100% static, zero-libc,
 * zero-Lean-runtime native x86-64 executable (`IxOS/.lake/build/bin/ixcc-native`):
 *
 *   Stage  0 (`st0_`,  `StageIxonDecode`):    .ixe          -> DecodedEnvOut
 *   Stage  1 (`st1_`,  `StageAutoHints`):     DecodedEnvOut -> HintsOut
 *   Stage  2 (`st2_`,  `StageReadConsts`):    HintsOut      -> IngressOut
 *   Stage  3 (`st3_`,  `StageNatLibCheck`):   IngressOut    -> IngressOut (+NatLib)
 *   Stage  4 (`st4_`,  `StageSrcTablePrim`):  IngressOut    -> IngressOut (prim/word/arr/limb)
 *   Stage  5 (`st5_`,  `StageSrcTableEqn`):   IngressOut    -> IngressOut (csimp/eqn/case/lazy/guess)
 *   Stage  6 (`st6_`,  `StageSrcRel`):        IngressOut    -> SrcCheckedOut
 *   Stage  7 (`st7_`,  `StageErase`):         SrcCheckedOut -> FrontOut (Lam)
 *   Stage  8 (`st8_`,  `StageAnfConvert`):    FrontOut      -> AnfOut
 *   Stage  9 (`st9_`,  `StageAnfShrink`):     mode++AnfOut  -> st++AnfOut (reusable in RAM loop)
 *   Stage 10 (`st10_`, `StageAnfSpec`):       phase++AnfOut -> st++AnfOut (reusable in RAM loop)
 *   Stage 11 (`st11_`, `StageDefun`):         AnfOut        -> AnfOut (P8 defunctionalization)
 *   Stage 12 (`st12_`, `StageDefunNarrow`):   AnfOut        -> AnfOut (0-CFA narrowing if needed)
 *   Stage 13 (`st13_`, `StageFirLower`):      AnfOut        -> FirOut
 *   Stage 14 (`st14_`, `StageShapeBox`):      FirOut        -> BoxedShapeOut
 *   Stage 15 (`st15_`, `StageOwnPlan`):       BoxedShapeOut -> CfgRawOut
 *   Stage 16 (`st16_`, `StageArrConsume`):    CfgRawOut     -> CfgOut
 *   Stage 17 (`st17_`, `StageRtLir`):         CfgOut        -> LowerOut (Lir)
 *   Stage 18 (`st18_`, `StageSelectAlloc`):   LowerOut      -> XlOut (Xv.LProgram)
 *   Stage 19 (`st19_`, `StageEmit`):          XlOut         -> ELF64 .o (or framed pack input)
 *   Stage 20 (`st20_`, `StagePack`):          pack input    -> .ixsip (only for --ixsip)
 *
 * Each stage `.o` is compiled with plain `ixcc compile --replay-only` (ZERO undefined symbols,
 * `nm -u` completely empty), symbol-prefixed with `objcopy --prefix-symbols=st<k>_`, and linked
 * alongside `start_x86_64.o`, `nolibc_pthread.o`, `nolibc_libc.o`, and `trampoline.o`.
 *
 * Memory model:
 *   - All intermediate IR buffers pass strictly in RAM via anonymous `mmap` (0 temp files!).
 *   - Each stage executes inside its own fresh `MAP_NORESERVE` virtual arena (default 8 GiB,
 *     0 KiB unused RSS) on a dedicated 128 MiB worker-thread stack, and its entire arena is
 *     unmapped cleanly immediately before the next stage begins.
 *   - Inputs are wrapped in an immortal `0x7F01` boxed `ByteArray`; outputs are dynamically
 *     decoded from either `0x7F02` (packed bytes) or `0x7F01` (boxed `UInt8` words).
 */

/* Prevent GCC's freestanding <limits.h> from #include_next'ing glibc under -nostdinc. */
#ifndef _LIBC_LIMITS_H_
#define _LIBC_LIMITS_H_ 1
#endif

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
#include <time.h>
#include <unistd.h>

/* External trampoline entrypoints from `IxOS/tender/trampoline.S`. */
extern uint64_t ixos_call_ixcc_init(uint64_t fn, uint64_t region,
                                    uint64_t size, uint64_t budget);
extern uint64_t ixos_call_ixcc_pure(uint64_t fn, uint64_t region,
                                    const uint64_t args[4], uint64_t *out_word);

/* Exported IxCC symbols from the 21 symbol-prefixed stage object files (`st0_`..`st20_`). */
extern void st0_cx_init(void)  __asm__("st0_cx_init");
extern void st0_run(void)      __asm__("st0_cx_IxOS_SelfHost_StageIxonDecode_stageIxonDecodeRun.placed");

extern void st1_cx_init(void)  __asm__("st1_cx_init");
extern void st1_run(void)      __asm__("st1_cx_IxOS_SelfHost_StageAutoHints_stageAutoHintsRun.placed");

extern void st2_cx_init(void)  __asm__("st2_cx_init");
extern void st2_run(void)      __asm__("st2_cx_IxOS_SelfHost_StageReadConsts_stageReadConstsRun.placed");

extern void st3_cx_init(void)  __asm__("st3_cx_init");
extern void st3_run(void)      __asm__("st3_cx_IxOS_SelfHost_StageNatLibCheck_stageNatLibCheckRun.placed");

extern void st4_cx_init(void)  __asm__("st4_cx_init");
extern void st4_run(void)      __asm__("st4_cx_IxOS_SelfHost_StageSrcTablePrim_stageSrcTablePrimRun.placed");

extern void st5_cx_init(void)  __asm__("st5_cx_init");
extern void st5_run(void)      __asm__("st5_cx_IxOS_SelfHost_StageSrcTableEqn_stageSrcTableEqnRun.placed");

extern void st6_cx_init(void)  __asm__("st6_cx_init");
extern void st6_run(void)      __asm__("st6_cx_IxOS_SelfHost_StageSrcRel_stageSrcRelRun.placed");

extern void st7_cx_init(void)  __asm__("st7_cx_init");
extern void st7_run(void)      __asm__("st7_cx_IxOS_SelfHost_StageErase_stageEraseRun.placed");

extern void st8_cx_init(void)  __asm__("st8_cx_init");
extern void st8_run(void)      __asm__("st8_cx_IxOS_SelfHost_StageAnfConvert_stageAnfConvertRun.placed");

extern void st9_cx_init(void)  __asm__("st9_cx_init");
extern void st9_run(void)      __asm__("st9_cx_IxOS_SelfHost_StageAnfShrink_stageAnfShrinkRun.placed");

extern void st10_cx_init(void) __asm__("st10_cx_init");
extern void st10_run(void)     __asm__("st10_cx_IxOS_SelfHost_StageAnfSpec_stageAnfSpecRun.placed");

extern void st11_cx_init(void) __asm__("st11_cx_init");
extern void st11_run(void)     __asm__("st11_cx_IxOS_SelfHost_StageDefun_stageDefunRun.placed");

extern void st12_cx_init(void) __asm__("st12_cx_init");
extern void st12_run(void)     __asm__("st12_cx_IxOS_SelfHost_StageDefunNarrow_stageDefunNarrowRun.placed");

extern void st13_cx_init(void) __asm__("st13_cx_init");
extern void st13_run(void)     __asm__("st13_cx_IxOS_SelfHost_StageFirLower_stageFirLowerRun.placed");

extern void st14_cx_init(void) __asm__("st14_cx_init");
extern void st14_run(void)     __asm__("st14_cx_IxOS_SelfHost_StageShapeBox_stageShapeBoxRun.placed");

extern void st15_cx_init(void) __asm__("st15_cx_init");
extern void st15_run(void)     __asm__("st15_cx_IxOS_SelfHost_StageOwnPlan_stageOwnPlanRun.placed");

extern void st16_cx_init(void) __asm__("st16_cx_init");
extern void st16_run(void)     __asm__("st16_cx_IxOS_SelfHost_StageArrConsume_stageArrConsumeRun.placed");

extern void st17_cx_init(void) __asm__("st17_cx_init");
extern void st17_run(void)     __asm__("st17_cx_IxOS_SelfHost_StageRtLir_stageRtLirRun.placed");

extern void st18_cx_init(void) __asm__("st18_cx_init");
extern void st18_run(void)     __asm__("st18_cx_IxOS_SelfHost_StageSelectAlloc_stageSelectAllocRun.placed");

extern void st19_cx_init(void) __asm__("st19_cx_init");
extern void st19_run(void)     __asm__("st19_cx_IxOS_SelfHost_StageEmit_stageEmitRun.placed");

extern void st20_cx_init(void) __asm__("st20_cx_init");
extern void st20_run(void)     __asm__("st20_cx_IxOS_SelfHost_StagePack_stagePackRun.placed");

/* IxCC array header constants (`IxCC.Rt.Rc.Array.Layout`). */
#define IXCC_TAG_BOXED_ARR  0x7F01u
#define IXCC_TAG_BYTE_ARR   0x7F02u
#define IXCC_IMMORTAL_BOXED ((0x80000000ULL << 32) | ((uint64_t)IXCC_TAG_BOXED_ARR << 16) | 0xFFULL)

#define DEFAULT_HEAP_MB     49152ULL
#define MIN_HEAP_MB         64ULL
#define MAX_HEAP_MB         131072ULL
#define WORKER_STACK_BYTES  (2048ULL * 1024ULL * 1024ULL)
#define WORKER_STACK_BUDGET (1920ULL * 1024ULL * 1024ULL)
#define MAX_ROOTS           128u
#define MAX_ENTRIES         128u
#define MAX_IXE_BYTES       (256ULL * 1024ULL * 1024ULL)

typedef struct {
    const char *sym;
    size_t      sym_len;
    uint8_t     digest[32];
    uint8_t     kind;
} PackEntryArg;

typedef struct {
    const char  *in_path;
    const char  *out_path;
    uint8_t      cmd;          /* 0 = .ixe -> .o, 1 = .ixe -> .ixsip */
    uint8_t      flags;        /* 0x01=fuel, 0x02=slab, 0x04=stats, 0x08=plainRc */
    uint64_t     heap_mb;
    const char  *roots[MAX_ROOTS];
    size_t       n_roots;
    PackEntryArg entries[MAX_ENTRIES];
    size_t       n_entries;
    const char  *init_sym;
    uint32_t     min_stack;
    bool         has_pack_opts;
} CliOpts;

static void print_usage(FILE *f) {
    fprintf(f,
        "Usage: ixcc-native compile <in.ixe> [OPTIONS] (-o <out.o> | --ixsip <out.ixsip>)\n"
        "\n"
        "Self-hosted 100%% static zero-libc 21-stage IxCC compiler backend (Ixon v6 -> x86-64 ELF64 / .ixsip).\n"
        "\n"
        "Options:\n"
        "  --root NAME|HEX|NAME=HEX   Root constant to compile (repeatable)\n"
        "  --ixos                     Enable both --ixos-fuel and --ixos-slab\n"
        "  --ixos-fuel                Instrument cooperative fuel/yield safepoints (ixos_yield)\n"
        "  --ixos-slab                Instrument dynamic multi-slab refills (ixos_slab_alloc)\n"
        "  --plain-rc                 Force plain-RC lowering (skip counted-cells NatLib)\n"
        "  --heap-mb N                Per-stage virtual arena size in MiB (default: 49152, MAP_NORESERVE)\n"
        "  --stats                    Print per-stage compilation statistics and wall-clock time\n"
        "  -o <out.o>                 Emit x86-64 ELF64 relocatable object\n"
        "  --ixsip <out.ixsip>        Compile and pack directly into validated .ixsip image\n"
        "  --entry SYM=HEX64[:kind]   Explicit .ixsip entrypoint (pure|monadic|step|actor)\n"
        "  --init SYM                 Init symbol for --ixsip (default: cx_init, '' for none)\n"
        "  --min-stack N              Minimum stack bytes for --ixsip (default: 65536)\n"
        "  --replay-only, --nat-cells, --opt, --no-opt, --rc <mode>, --workers N, --max-* N  (accepted)\n");
}

static uint64_t monotonic_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0ULL;
    }
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)(ts.tv_nsec / 1000000L);
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(c - 'a' + 10);
    if (c >= 'A' && c <= 'F') return (int)(c - 'A' + 10);
    return -1;
}

/* Parse 64-hex-char 256-bit digest into 4 little-endian u64 words matching `IxOS.Format.Digest`. */
static bool parse_hex_digest(const char *hex, size_t len, uint8_t out[32]) {
    if (len != 64u) {
        return false;
    }
    uint8_t raw[32];
    for (size_t i = 0; i < 32u; i++) {
        int hi = hex_nibble(hex[2u * i]);
        int lo = hex_nibble(hex[2u * i + 1u]);
        if (hi < 0 || lo < 0) {
            return false;
        }
        raw[i] = (uint8_t)((hi << 4) | lo);
    }
    for (size_t w = 0; w < 4u; w++) {
        uint64_t val = 0ULL;
        for (size_t b = 0; b < 8u; b++) {
            val = (val << 8) | (uint64_t)raw[w * 8u + b];
        }
        for (size_t b = 0; b < 8u; b++) {
            out[w * 8u + b] = (uint8_t)((val >> (8u * b)) & 0xFFULL);
        }
    }
    return true;
}

static bool parse_entry_spec(const char *spec, PackEntryArg *out) {
    const char *eq = strchr(spec, '=');
    if (!eq || eq == spec) {
        return false;
    }
    out->sym     = spec;
    out->sym_len = (size_t)(eq - spec);
    const char *rest  = eq + 1;
    const char *colon = strchr(rest, ':');
    size_t hex_len    = colon ? (size_t)(colon - rest) : strlen(rest);
    if (!parse_hex_digest(rest, hex_len, out->digest)) {
        return false;
    }
    out->kind = 1u; /* default: monadic */
    if (colon) {
        const char *k = colon + 1;
        if (strcmp(k, "pure") == 0) {
            out->kind = 0u;
        } else if (strcmp(k, "monadic") == 0) {
            out->kind = 1u;
        } else if (strcmp(k, "step") == 0 || strcmp(k, "monadicStep") == 0) {
            out->kind = 2u;
        } else if (strcmp(k, "actor") == 0) {
            out->kind = 3u;
        } else {
            return false;
        }
    }
    return true;
}

static bool parse_u64_arg(const char *s, uint64_t *out) {
    if (!s || !*s) return false;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (!end || *end != '\0') return false;
    *out = (uint64_t)v;
    return true;
}

static int parse_cli(int argc, char **argv, CliOpts *opts) {
    memset(opts, 0, sizeof(*opts));
    opts->heap_mb   = DEFAULT_HEAP_MB;
    opts->init_sym  = "cx_init";
    opts->min_stack = 65536u;

    if (argc < 2) {
        print_usage(stderr);
        return 2;
    }
    if (strcmp(argv[1], "-h") == 0 || strcmp(argv[1], "--help") == 0) {
        print_usage(stdout);
        return -1;
    }

    int idx = 1;
    if (strcmp(argv[idx], "compile") == 0) {
        idx++;
    } else if (argv[idx][0] == '-') {
        fprintf(stderr, "ixcc-native: expected subcommand 'compile', got '%s'\n", argv[idx]);
        return 2;
    }

    while (idx < argc) {
        const char *arg = argv[idx];
        if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
            print_usage(stdout);
            return -1;
        } else if (strcmp(arg, "-o") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: -o requires a path\n");
                return 2;
            }
            opts->cmd      = 0u;
            opts->out_path = argv[++idx];
        } else if (strcmp(arg, "--ixsip") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --ixsip requires a path\n");
                return 2;
            }
            opts->cmd      = 1u;
            opts->out_path = argv[++idx];
        } else if (strcmp(arg, "--root") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --root requires a value\n");
                return 2;
            }
            if (opts->n_roots >= MAX_ROOTS) {
                fprintf(stderr, "ixcc-native: too many --root arguments (max %u)\n", MAX_ROOTS);
                return 2;
            }
            opts->roots[opts->n_roots++] = argv[++idx];
        } else if (strcmp(arg, "--ixos") == 0) {
            opts->flags |= 0x03u;
        } else if (strcmp(arg, "--ixos-fuel") == 0) {
            opts->flags |= 0x01u;
        } else if (strcmp(arg, "--ixos-slab") == 0) {
            opts->flags |= 0x02u;
        } else if (strcmp(arg, "--stats") == 0) {
            opts->flags |= 0x04u;
        } else if (strcmp(arg, "--plain-rc") == 0) {
            opts->flags |= 0x08u;
        } else if (strcmp(arg, "--heap-mb") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --heap-mb requires a number\n");
                return 2;
            }
            uint64_t mb = 0ULL;
            if (!parse_u64_arg(argv[++idx], &mb) || mb < MIN_HEAP_MB || mb > MAX_HEAP_MB) {
                fprintf(stderr, "ixcc-native: invalid --heap-mb (expected %" PRIu64 "..%" PRIu64 ")\n",
                        MIN_HEAP_MB, MAX_HEAP_MB);
                return 2;
            }
            opts->heap_mb = mb;
        } else if (strcmp(arg, "--entry") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --entry requires SYM=HEX64[:kind]\n");
                return 2;
            }
            if (opts->n_entries >= MAX_ENTRIES) {
                fprintf(stderr, "ixcc-native: too many --entry arguments\n");
                return 2;
            }
            if (!parse_entry_spec(argv[++idx], &opts->entries[opts->n_entries])) {
                fprintf(stderr, "ixcc-native: invalid --entry specification '%s'\n", argv[idx]);
                return 2;
            }
            opts->n_entries++;
            opts->has_pack_opts = true;
        } else if (strcmp(arg, "--init") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --init requires a symbol name\n");
                return 2;
            }
            opts->init_sym      = argv[++idx];
            opts->has_pack_opts = true;
        } else if (strcmp(arg, "--min-stack") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --min-stack requires a number\n");
                return 2;
            }
            uint64_t ms = 0ULL;
            if (!parse_u64_arg(argv[++idx], &ms) || ms > 0xFFFFFFFFULL) {
                fprintf(stderr, "ixcc-native: invalid --min-stack\n");
                return 2;
            }
            opts->min_stack     = (uint32_t)ms;
            opts->has_pack_opts = true;
        } else if (strcmp(arg, "--replay-only") == 0 ||
                   strcmp(arg, "--nat-cells") == 0 ||
                   strcmp(arg, "--grounded") == 0 ||
                   strcmp(arg, "--certified") == 0 ||
                   strcmp(arg, "--uncertified") == 0 ||
                   strcmp(arg, "--opt") == 0 ||
                   strcmp(arg, "--no-opt") == 0 ||
                   strcmp(arg, "--embed-cert") == 0 ||
                   strcmp(arg, "--no-embed-cert") == 0) {
            /* Drop-in compatibility flags accepted cleanly. */
        } else if (strcmp(arg, "--max-records") == 0 ||
                   strcmp(arg, "--max-blobs") == 0 ||
                   strcmp(arg, "--max-total-bytes") == 0 ||
                   strcmp(arg, "--max-record-bytes") == 0 ||
                   strcmp(arg, "--max-record-univ-nodes") == 0 ||
                   strcmp(arg, "--max-depth") == 0 ||
                   strcmp(arg, "--level-budget") == 0 ||
                   strcmp(arg, "--workers") == 0 ||
                   strcmp(arg, "--rc") == 0 ||
                   strcmp(arg, "--isa") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: %s requires an argument\n", arg);
                return 2;
            }
            idx++;
        } else if (arg[0] == '-') {
            fprintf(stderr, "ixcc-native: unknown option '%s'\n", arg);
            return 2;
        } else {
            if (opts->in_path != NULL) {
                fprintf(stderr, "ixcc-native: multiple input files ('%s' and '%s')\n",
                        opts->in_path, arg);
                return 2;
            }
            opts->in_path = arg;
        }
        idx++;
    }

    if (!opts->in_path) {
        fprintf(stderr, "ixcc-native: missing input .ixe file\n");
        return 2;
    }
    if (!opts->out_path) {
        fprintf(stderr, "ixcc-native: missing output path (-o <out.o> or --ixsip <out.ixsip>)\n");
        return 2;
    }
    return 0;
}

static bool read_file_all(const char *path, uint8_t **out_buf, size_t *out_len) {
    int fd = open(path, O_RDONLY, 0);
    if (fd < 0) {
        fprintf(stderr, "ixcc-native: cannot open '%s': errno=%d\n", path, errno);
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < 0 || (uint64_t)st.st_size > MAX_IXE_BYTES) {
        fprintf(stderr, "ixcc-native: invalid size for '%s'\n", path);
        close(fd);
        return false;
    }
    size_t len = (size_t)st.st_size;
    size_t map_len = (len == 0u) ? 4096u : ((len + 4095u) & ~(size_t)4095u);
    uint8_t *buf = (uint8_t *)mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buf == MAP_FAILED) {
        fprintf(stderr, "ixcc-native: mmap failed for input buffer (%zu bytes)\n", map_len);
        close(fd);
        return false;
    }
    size_t pos = 0u;
    while (pos < len) {
        ssize_t n = read(fd, buf + pos, len - pos);
        if (n < 0) {
            if (errno == EINTR) continue;
            fprintf(stderr, "ixcc-native: read error on '%s': errno=%d\n", path, errno);
            munmap(buf, map_len);
            close(fd);
            return false;
        }
        if (n == 0) break;
        pos += (size_t)n;
    }
    close(fd);
    if (pos != len) {
        fprintf(stderr, "ixcc-native: short read on '%s' (%zu of %zu bytes)\n", path, pos, len);
        munmap(buf, map_len);
        return false;
    }
    *out_buf = buf;
    *out_len = len;
    return true;
}

static bool write_file_all(const char *path, const uint8_t *data, size_t len) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        fprintf(stderr, "ixcc-native: cannot create '%s': errno=%d\n", path, errno);
        return false;
    }
    size_t pos = 0u;
    while (pos < len) {
        ssize_t n = write(fd, data + pos, len - pos);
        if (n < 0) {
            if (errno == EINTR) continue;
            fprintf(stderr, "ixcc-native: write error on '%s': errno=%d\n", path, errno);
            close(fd);
            return false;
        }
        pos += (size_t)n;
    }
    if (close(fd) != 0) {
        fprintf(stderr, "ixcc-native: close error on '%s': errno=%d\n", path, errno);
        return false;
    }
    return true;
}

static inline void put_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
}

static inline void put_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline uint32_t get_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

/* Build immortal `0x7F01` boxed `ByteArray` in its own `mmap` (zero bump-heap overhead). */
static bool build_boxed_request(const uint8_t *req_bytes, size_t req_len,
                                void **out_map, size_t *out_map_len, uint64_t *out_word) {
    if (req_len == 0u) {
        *out_map     = NULL;
        *out_map_len = 0u;
        *out_word    = 1ULL; /* empty array immediate */
        return true;
    }
    size_t cell_bytes = 24u + req_len * 8u;
    size_t map_len    = (cell_bytes + 4095u) & ~(size_t)4095u;
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) {
        return false;
    }
    uint64_t *words = (uint64_t *)mem;
    words[0] = IXCC_IMMORTAL_BOXED;
    words[1] = (uint64_t)req_len;
    words[2] = (uint64_t)req_len;
    for (size_t i = 0u; i < req_len; i++) {
        words[3u + i] = ((uint64_t)req_bytes[i] << 1) | 1ULL;
    }
    *out_map     = mem;
    *out_map_len = map_len;
    *out_word    = (uint64_t)(uintptr_t)mem;
    return true;
}

/* Dynamically decode returned `ByteArray` (`0x7F02` packed OR `0x7F01` boxed OR `1ULL` empty). */
static bool decode_output_bytearray(const char *stage_name, uint64_t word,
                                    uint8_t **out_bytes, size_t *out_len, size_t *out_map_len) {
    if (word == 1ULL) {
        *out_bytes   = NULL;
        *out_len     = 0u;
        *out_map_len = 0u;
        return true;
    }
    if ((word & 1ULL) != 0ULL || word == 0ULL) {
        fprintf(stderr, "ixcc-native (%s): invalid returned ByteArray word 0x%" PRIx64 "\n",
                stage_name, word);
        return false;
    }
    const uint64_t *hdr_words = (const uint64_t *)(uintptr_t)word;
    uint64_t hdr = hdr_words[0];
    uint64_t tag = (hdr >> 16) & 0xFFFFULL;
    uint64_t sz  = hdr_words[1];
    if (sz > (512ULL * 1024ULL * 1024ULL)) {
        fprintf(stderr, "ixcc-native (%s): returned ByteArray size %" PRIu64 " out of bounds\n",
                stage_name, sz);
        return false;
    }
    size_t len = (size_t)sz;
    size_t map_len = (len == 0u) ? 4096u : ((len + 4095u) & ~(size_t)4095u);
    uint8_t *buf = (uint8_t *)mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buf == MAP_FAILED) {
        fprintf(stderr, "ixcc-native (%s): mmap failed for output copy (%zu bytes)\n",
                stage_name, map_len);
        return false;
    }
    if (tag == IXCC_TAG_BYTE_ARR) {
        const uint8_t *src = (const uint8_t *)(uintptr_t)(word + 24ULL);
        if (len > 0u) {
            memcpy(buf, src, len);
        }
    } else if (tag == IXCC_TAG_BOXED_ARR) {
        const uint64_t *src = (const uint64_t *)(uintptr_t)(word + 24ULL);
        for (size_t i = 0u; i < len; i++) {
            buf[i] = (uint8_t)((src[i] >> 1) & 0xFFULL);
        }
    } else {
        fprintf(stderr, "ixcc-native (%s): unexpected returned array tag 0x%" PRIx64 "\n",
                stage_name, tag);
        munmap(buf, map_len);
        return false;
    }
    *out_bytes   = buf;
    *out_len     = len;
    *out_map_len = map_len;
    return true;
}

typedef struct {
    uint8_t *map_base;
    size_t   map_len;
    const uint8_t *payload;
    size_t   payload_len;
} StageOutput;

/* Execute one self-hosted compiler stage inside a fresh isolated virtual arena, freeing both
   its arena and its boxed input immediately upon completion. */
static bool run_stage(const char *name,
                      void (*init_fn)(void),
                      void (*run_fn)(void),
                      uint64_t heap_mb,
                      const uint8_t *in_bytes,
                      size_t in_len,
                      bool emit_stats,
                      StageOutput *out,
                      int *err_code) {
    memset(out, 0, sizeof(*out));

    void    *boxed_map     = NULL;
    size_t   boxed_map_len = 0u;
    uint64_t req_word      = 1ULL;
    if (!build_boxed_request(in_bytes, in_len, &boxed_map, &boxed_map_len, &req_word)) {
        fprintf(stderr, "ixcc-native (%s): failed to allocate boxed input array (%zu bytes)\n",
                name, in_len);
        *err_code = 4;
        return false;
    }

    uint64_t heap_bytes = heap_mb * 1024ULL * 1024ULL;
    void *region = mmap(NULL, (size_t)heap_bytes, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (region == MAP_FAILED) {
        fprintf(stderr, "ixcc-native (%s): failed to reserve %" PRIu64 " MiB arena (errno=%d)\n",
                name, heap_mb, errno);
        if (boxed_map) munmap(boxed_map, boxed_map_len);
        *err_code = 4;
        return false;
    }

    uint64_t t0 = monotonic_ms();
    uint64_t init_rc = ixos_call_ixcc_init((uint64_t)(uintptr_t)init_fn,
                                           (uint64_t)(uintptr_t)region,
                                           heap_bytes, WORKER_STACK_BUDGET);
    if (init_rc != 0ULL) {
        fprintf(stderr, "ixcc-native (%s): cx_init failed (status=%" PRIu64 ")\n", name, init_rc);
        munmap(region, (size_t)heap_bytes);
        if (boxed_map) munmap(boxed_map, boxed_map_len);
        *err_code = 4;
        return false;
    }

    uint64_t args[4]  = { req_word, 0ULL, 0ULL, 0ULL };
    uint64_t out_word = 0ULL;
    uint64_t rc = ixos_call_ixcc_pure((uint64_t)(uintptr_t)run_fn,
                                      (uint64_t)(uintptr_t)region,
                                      args, &out_word);
    uint64_t elapsed_ms = monotonic_ms() - t0;

    if (boxed_map) {
        munmap(boxed_map, boxed_map_len);
    }

    if (rc != 0ULL) {
        const char *why = (rc == 1ULL) ? "heap exhausted (try --heap-mb N)"
                        : (rc == 2ULL) ? "stack exhausted"
                        : (rc == 3ULL) ? "natOverflow"
                        : (rc == 4ULL) ? "trap"
                                       : "unknown runtime stop";
        fprintf(stderr, "ixcc-native (%s): runtime stop status=%" PRIu64 " (%s)\n",
                name, rc, why);
        munmap(region, (size_t)heap_bytes);
        *err_code = 4;
        return false;
    }

    uint8_t *resp     = NULL;
    size_t   resp_len = 0u;
    size_t   resp_map = 0u;
    if (!decode_output_bytearray(name, out_word, &resp, &resp_len, &resp_map)) {
        munmap(region, (size_t)heap_bytes);
        *err_code = 4;
        return false;
    }

    /* Immediately release the stage's entire virtual arena! */
    munmap(region, (size_t)heap_bytes);

    if (resp_len < 5u) {
        fprintf(stderr, "ixcc-native (%s): truncated response (%zu bytes)\n", name, resp_len);
        if (resp) munmap(resp, resp_map);
        *err_code = 4;
        return false;
    }

    uint8_t  status  = resp[0];
    uint32_t msg_len = get_u32_le(resp + 1u);
    if ((size_t)5u + (size_t)msg_len > resp_len) {
        fprintf(stderr, "ixcc-native (%s): malformed response msg_len=%" PRIu32 " (total=%zu)\n",
                name, msg_len, resp_len);
        munmap(resp, resp_map);
        *err_code = 4;
        return false;
    }

    const uint8_t *msg_ptr     = resp + 5u;
    const uint8_t *payload_ptr = resp + 5u + (size_t)msg_len;
    size_t         payload_len = resp_len - (size_t)5u - (size_t)msg_len;

    if (status != 0u) {
        fprintf(stderr, "ixcc-native (%s): ", name);
        if (msg_len > 0u) {
            (void)fwrite(msg_ptr, 1u, (size_t)msg_len, stderr);
        }
        fprintf(stderr, "\n");
        munmap(resp, resp_map);
        *err_code = (int)status;
        return false;
    }

    if (emit_stats && msg_len > 0u) {
        (void)fwrite(msg_ptr, 1u, (size_t)msg_len, stdout);
        fprintf(stdout, " (%" PRIu64 " ms)\n", elapsed_ms);
        fflush(stdout);
    }

    out->map_base    = resp;
    out->map_len     = resp_map;
    out->payload     = payload_ptr;
    out->payload_len = payload_len;
    return true;
}

static void free_stage_output(StageOutput *o) {
    if (o->map_base != NULL && o->map_len > 0u) {
        munmap(o->map_base, o->map_len);
    }
    memset(o, 0, sizeof(*o));
}

typedef struct {
    const CliOpts *opts;
    uint8_t       *req_buf;
    size_t         req_len;
    size_t         req_map_len;
    int            exit_code;
} WorkerTask;

/* Run a tagged stage whose input is `tagByte ++ in_bytes` and whose output is `statusByte ++ payload`. */
static bool run_tagged_stage(const char *name,
                             void (*init_fn)(void),
                             void (*run_fn)(void),
                             uint64_t heap_mb,
                             uint8_t tag_byte,
                             const uint8_t *in_bytes,
                             size_t in_len,
                             bool emit_stats,
                             uint8_t *out_status_byte,
                             StageOutput *out,
                             int *err_code) {
    size_t tagged_len = in_len + 1u;
    size_t map_len    = (tagged_len + 4095u) & ~(size_t)4095u;
    uint8_t *buf = (uint8_t *)mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buf == MAP_FAILED) {
        fprintf(stderr, "ixcc-native (%s): mmap failed for tagged buffer (%zu bytes)\n",
                name, map_len);
        *err_code = 4;
        return false;
    }
    buf[0] = tag_byte;
    if (in_len > 0u) {
        memcpy(buf + 1u, in_bytes, in_len);
    }
    bool ok = run_stage(name, init_fn, run_fn, heap_mb, buf, tagged_len, emit_stats, out, err_code);
    munmap(buf, map_len);
    if (!ok) {
        return false;
    }
    if (out->payload_len < 1u) {
        fprintf(stderr, "ixcc-native (%s): missing status byte in tagged stage output\n", name);
        free_stage_output(out);
        *err_code = 4;
        return false;
    }
    *out_status_byte = out->payload[0];
    out->payload    += 1u;
    out->payload_len -= 1u;
    return true;
}

typedef struct {
    const char *name;
    void (*init_fn)(void);
    void (*run_fn)(void);
} StageDesc;

static const StageDesc kFrontStages[9] = {
    { "ixon",       st0_cx_init, st0_run },
    { "autohints",  st1_cx_init, st1_run },
    { "readconsts", st2_cx_init, st2_run },
    { "natlib",     st3_cx_init, st3_run },
    { "tblprim",    st4_cx_init, st4_run },
    { "tbleqn",     st5_cx_init, st5_run },
    { "srcrel",     st6_cx_init, st6_run },
    { "erase",      st7_cx_init, st7_run },
    { "anfconv",    st8_cx_init, st8_run },
};

static const StageDesc kBackStages[8] = {
    { "firlow",      st13_cx_init, st13_run },
    { "shapebox",    st14_cx_init, st14_run },
    { "ownplan",     st15_cx_init, st15_run },
    { "arrcons",     st16_cx_init, st16_run },
    { "rtlir",       st17_cx_init, st17_run },
    { "selectalloc", st18_cx_init, st18_run },
    { "emit",        st19_cx_init, st19_run },
    { "pack",        st20_cx_init, st20_run },
};

static void *compiler_worker(void *raw) {
    WorkerTask *task    = (WorkerTask *)raw;
    const CliOpts *opts = task->opts;
    bool emit_stats     = (opts->flags & 0x04u) != 0u;
    int err_code        = 4;
    uint64_t t_total0   = monotonic_ms();

    StageOutput cur;
    memset(&cur, 0, sizeof(cur));

    /* 1. Front end: st0..st8 (.ixe -> AnfOut) */
    bool ok0 = run_stage(kFrontStages[0].name, kFrontStages[0].init_fn, kFrontStages[0].run_fn,
                         opts->heap_mb, task->req_buf, task->req_len, emit_stats, &cur, &err_code);
    munmap(task->req_buf, task->req_map_len);
    task->req_buf = NULL;
    if (!ok0) {
        task->exit_code = err_code;
        return NULL;
    }
    for (size_t i = 1u; i < 9u; i++) {
        StageOutput next;
        bool ok = run_stage(kFrontStages[i].name, kFrontStages[i].init_fn, kFrontStages[i].run_fn,
                            opts->heap_mb, cur.payload, cur.payload_len, emit_stats, &next, &err_code);
        free_stage_output(&cur);
        if (!ok) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = next;
    }

    /* 2. ANF middle end: st9 (shrink+inline) <-> st10 (specialize) loop in RAM! */
    uint8_t st_byte = 0u;
    {
        StageOutput next;
        bool ok = run_tagged_stage("anfshr-init", st9_cx_init, st9_run, opts->heap_mb, 0u,
                                   cur.payload, cur.payload_len, emit_stats, &st_byte, &next, &err_code);
        free_stage_output(&cur);
        if (!ok) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = next;
    }

    bool fo = (st_byte & 0x02u) != 0u;
    for (uint8_t phase = 0u; phase < 24u && !fo; phase++) {
        uint8_t sp_st = 0u;
        StageOutput s_spec;
        bool ok_sp = run_tagged_stage("anfspec", st10_cx_init, st10_run, opts->heap_mb, phase,
                                      cur.payload, cur.payload_len, emit_stats, &sp_st, &s_spec, &err_code);
        free_stage_output(&cur);
        if (!ok_sp) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = s_spec;
        bool sp_ch = (sp_st & 0x01u) != 0u;
        fo         = (sp_st & 0x02u) != 0u;
        if (fo) break;

        uint8_t sh_st = 0u;
        StageOutput s_shr;
        bool ok_sh = run_tagged_stage("anfshr-ho", st9_cx_init, st9_run, opts->heap_mb, 1u,
                                      cur.payload, cur.payload_len, emit_stats, &sh_st, &s_shr, &err_code);
        free_stage_output(&cur);
        if (!ok_sh) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = s_shr;
        bool sh_ch = (sh_st & 0x01u) != 0u;
        fo         = (sh_st & 0x02u) != 0u;
        if (!sp_ch && !sh_ch) break;
    }

    /* Final first-order inline + shrink pass (mode=2) */
    {
        StageOutput next;
        bool ok = run_tagged_stage("anfshr-final", st9_cx_init, st9_run, opts->heap_mb, 2u,
                                   cur.payload, cur.payload_len, emit_stats, &st_byte, &next, &err_code);
        free_stage_output(&cur);
        if (!ok) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = next;
        fo = (st_byte & 0x02u) != 0u;
    }
    if (fo) {
        /* Pre-P8 root-group separation if already first-order & carrying NatLib */
        uint8_t pre_st = 0u;
        StageOutput next;
        bool ok = run_tagged_stage("anfshr-presep", st9_cx_init, st9_run, opts->heap_mb, 3u,
                                   cur.payload, cur.payload_len, emit_stats, &pre_st, &next, &err_code);
        free_stage_output(&cur);
        if (!ok) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = next;
    }

    /* 3. P8 closure defunctionalization (st11) + post-P8 root-group separation (st9 mode=3)
          + optional 0-CFA narrowing (st12) if library dispatchers remain! */
    {
        StageOutput next;
        bool ok = run_stage("defun", st11_cx_init, st11_run, opts->heap_mb,
                            cur.payload, cur.payload_len, emit_stats, &next, &err_code);
        free_stage_output(&cur);
        if (!ok) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = next;
    }
    uint8_t post_st = 0u;
    {
        StageOutput next;
        bool ok = run_tagged_stage("anfshr-post", st9_cx_init, st9_run, opts->heap_mb, 3u,
                                   cur.payload, cur.payload_len, emit_stats, &post_st, &next, &err_code);
        free_stage_output(&cur);
        if (!ok) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = next;
    }
    if ((post_st & 0x02u) != 0u) {
        StageOutput s_nar, s_post2;
        bool ok_n = run_stage("narrow", st12_cx_init, st12_run, opts->heap_mb,
                              cur.payload, cur.payload_len, emit_stats, &s_nar, &err_code);
        free_stage_output(&cur);
        if (!ok_n) {
            task->exit_code = err_code;
            return NULL;
        }
        bool ok_p2 = run_tagged_stage("anfshr-post2", st9_cx_init, st9_run, opts->heap_mb, 3u,
                                      s_nar.payload, s_nar.payload_len, emit_stats, &post_st, &s_post2, &err_code);
        free_stage_output(&s_nar);
        if (!ok_p2) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = s_post2;
    }

    /* 4. Back end: st13..st19 (and st20 if --ixsip) */
    size_t n_back = (opts->cmd == 1u) ? 8u : 7u;
    for (size_t i = 0u; i < n_back; i++) {
        StageOutput next;
        bool ok = run_stage(kBackStages[i].name, kBackStages[i].init_fn, kBackStages[i].run_fn,
                            opts->heap_mb, cur.payload, cur.payload_len, emit_stats, &next, &err_code);
        free_stage_output(&cur);
        if (!ok) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = next;
    }

    if (!write_file_all(opts->out_path, cur.payload, cur.payload_len)) {
        free_stage_output(&cur);
        task->exit_code = 2;
        return NULL;
    }

    uint64_t total_ms = monotonic_ms() - t_total0;
    if (emit_stats) {
        fprintf(stdout, "ixcc-native: wrote %s (%zu bytes) in %" PRIu64 " ms\n",
                opts->out_path, cur.payload_len, total_ms);
        fflush(stdout);
    }

    free_stage_output(&cur);
    task->exit_code = 0;
    return NULL;
}

int main(int argc, char **argv) {
    CliOpts opts;
    int prc = parse_cli(argc, argv, &opts);
    if (prc == -1) return 0;
    if (prc != 0)  return prc;

    uint8_t *ixe_buf = NULL;
    size_t   ixe_len = 0u;
    if (!read_file_all(opts.in_path, &ixe_buf, &ixe_len)) {
        return 2;
    }
    size_t ixe_map_len = (ixe_len == 0u) ? 4096u : ((ixe_len + 4095u) & ~(size_t)4095u);

    size_t req_len = 4u; /* cmd, flags, numRoots(u16) */
    for (size_t i = 0u; i < opts.n_roots; i++) {
        size_t sl = strlen(opts.roots[i]);
        if (sl > 65535u) {
            fprintf(stderr, "ixcc-native: --root string too long\n");
            munmap(ixe_buf, ixe_map_len);
            return 2;
        }
        req_len += 2u + sl;
    }
    req_len += 4u + ixe_len; /* ixeLen(u32) + ixeBytes */

    if (opts.cmd == 1u && opts.has_pack_opts) {
        req_len += 2u; /* numEntries(u16) */
        for (size_t i = 0u; i < opts.n_entries; i++) {
            req_len += 2u + opts.entries[i].sym_len + 32u + 1u;
        }
        size_t init_len = opts.init_sym ? strlen(opts.init_sym) : 0u;
        req_len += 2u + init_len + 4u; /* initLen + initSym + minStack(u32) */
    }

    size_t req_map_len = (req_len + 4095u) & ~(size_t)4095u;
    uint8_t *req_buf = (uint8_t *)mmap(NULL, req_map_len, PROT_READ | PROT_WRITE,
                                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (req_buf == MAP_FAILED) {
        fprintf(stderr, "ixcc-native: mmap failed for request buffer (%zu bytes)\n", req_map_len);
        munmap(ixe_buf, ixe_map_len);
        return 4;
    }

    size_t off = 0u;
    req_buf[off++] = opts.cmd;
    req_buf[off++] = opts.flags;
    put_u16_le(req_buf + off, (uint16_t)opts.n_roots);
    off += 2u;
    for (size_t i = 0u; i < opts.n_roots; i++) {
        size_t sl = strlen(opts.roots[i]);
        put_u16_le(req_buf + off, (uint16_t)sl);
        off += 2u;
        memcpy(req_buf + off, opts.roots[i], sl);
        off += sl;
    }
    put_u32_le(req_buf + off, (uint32_t)ixe_len);
    off += 4u;
    if (ixe_len > 0u) {
        memcpy(req_buf + off, ixe_buf, ixe_len);
        off += ixe_len;
    }
    munmap(ixe_buf, ixe_map_len);

    if (opts.cmd == 1u && opts.has_pack_opts) {
        put_u16_le(req_buf + off, (uint16_t)opts.n_entries);
        off += 2u;
        for (size_t i = 0u; i < opts.n_entries; i++) {
            put_u16_le(req_buf + off, (uint16_t)opts.entries[i].sym_len);
            off += 2u;
            memcpy(req_buf + off, opts.entries[i].sym, opts.entries[i].sym_len);
            off += opts.entries[i].sym_len;
            memcpy(req_buf + off, opts.entries[i].digest, 32u);
            off += 32u;
            req_buf[off++] = opts.entries[i].kind;
        }
        size_t init_len = opts.init_sym ? strlen(opts.init_sym) : 0u;
        put_u16_le(req_buf + off, (uint16_t)init_len);
        off += 2u;
        if (init_len > 0u) {
            memcpy(req_buf + off, opts.init_sym, init_len);
            off += init_len;
        }
        put_u32_le(req_buf + off, opts.min_stack);
        off += 4u;
    }

    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0 ||
        pthread_attr_setstacksize(&attr, (size_t)WORKER_STACK_BYTES) != 0) {
        fprintf(stderr, "ixcc-native: failed to configure 128 MiB worker thread stack\n");
        munmap(req_buf, req_map_len);
        return 4;
    }

    WorkerTask task = {
        .opts        = &opts,
        .req_buf     = req_buf,
        .req_len     = off,
        .req_map_len = req_map_len,
        .exit_code   = 4,
    };
    pthread_t th;
    int cr = pthread_create(&th, &attr, compiler_worker, &task);
    pthread_attr_destroy(&attr);
    if (cr != 0) {
        fprintf(stderr, "ixcc-native: pthread_create failed (err=%d)\n", cr);
        munmap(req_buf, req_map_len);
        return 4;
    }
    (void)pthread_join(th, NULL);

    if (task.req_buf != NULL) {
        munmap(task.req_buf, task.req_map_len);
    }
    return task.exit_code;
}

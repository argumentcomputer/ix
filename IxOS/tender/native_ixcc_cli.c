/*
 * Freestanding Zero-Libc Multi-Stage Native CLI Host for Self-Hosted IxCC (`ixcc-native`)
 *
 * Links all 32 pure-Ix self-hosted compiler stages into ONE 100% static, zero-libc,
 * zero-Lean-runtime native x86-64 executable (`IxOS/.lake/build/bin/ixcc-native`),
 * achieving full feature and optimization parity with host Lean `ixcc`:
 *
 *   Stage  0 (`st0_`,  `StageIxonDecode`):     .ixe            -> DecodedEnvOut
 *   Stage  1 (`st1_`,  `StageAutoHints`):      DecodedEnvOut   -> HintsOut
 *   Stage  2 (`st2_`,  `StageReadConsts`):     HintsOut        -> IngressOut
 *   Stage  3 (`st3_`,  `StageNatLibCheck`):    IngressOut      -> IngressOut (+NatLib)
 *   Stage  4 (`st4_`,  `StageSrcTablePrim`):   IngressOut      -> IngressOut (prim/word/arr/limb)
 *   Stage  5 (`st5_`,  `StageSrcTableEqn`):    IngressOut      -> IngressOut (csimp/eqn/case/lazy/guess)
 *   Stage  6 (`st6_`,  `StageSrcRel`):         IngressOut      -> SrcCheckedOut (+exeTail metadata)
 *   Stage  7 (`st7_`,  `StageErase`):          SrcCheckedOut   -> FrontOut (Lam)
 *   Stage  8 (`st8_`,  `StageAnfConvert`):     FrontOut        -> AnfOut
 *   Stage  9 (`st9_`,  `StageAnfShrink`):      mode++AnfOut    -> st++AnfOut (reusable in RAM loop)
 *   Stage 10 (`st10_`, `StageAnfSpec`):        phase++AnfOut   -> st++AnfOut (reusable in RAM loop)
 *   Stage 11 (`st11_`, `StageDefun`):          AnfOut          -> AnfOut (P8 defunctionalization)
 *   Stage 12 (`st12_`, `StageDefunNarrow`):    AnfOut          -> AnfOut (0-CFA narrowing if needed)
 *   Stage 13 (`st13_`, `StageFirLower`):       AnfOut          -> FirOut (Fir.lowerArr)
 *   Stage 14 (`st14_`, `StageFirOpt`):         FirOut          -> FirOut (all 17 Own.Plain.FirOpt passes)
 *   Stage 15 (`st15_`, `StageShapeBox`):       FirOut          -> BoxedShapeOut (or natcells dump)
 *   Stage 16 (`st16_`, `StageShapeBoxPacked`): FirOut          -> BoxedShapeOut (--packed-exports)
 *   Stage 17 (`st17_`, `StageOwnPlan`):        BoxedShapeOut   -> CfgRawOut (FBIP reset/reuse + borrows/uniqs)
 *   Stage 18 (`st18_`, `StageOwnPlanArr`):     BoxedShapeOut   -> CfgRawOut (array/borrow fallback cascade)
 *   Stage 19 (`st19_`, `StagePtrEq`):          CfgRawOut       -> CfgRawOut (certified PtrEq fast paths)
 *   Stage 20 (`st20_`, `StageArrConsume`):     CfgRawOut       -> CfgOut (ArrayNative.consumeAll + NatCells gates)
 *   Stage 21 (`st21_`, `StageRtLir`):          CfgOut          -> LowerOut (PtrEq + ArrayInline + tight clobbers + allowRbp)
 *   Stage 22 (`st22_`, `StageLirOptLocal`):    LowerOut        -> LowerOut (GVN/LICM/hoist/mergeJump/compact + GC)
 *   Stage 23 (`st23_`, `StageLirOptStructA`):  LowerOut        -> LowerOut (inline/versionOdd/ifConv/tailLoop/slowExit + GC)
 *   Stage 24 (`st24_`, `StageLirOptStructB`):  LowerOut        -> LowerOut (unroll/sinkLoad/tagUnswitch/guardPeel/stripMine + GC)
 *   Stage 25 (`st25_`, `StageSelect[1]`):      LowerOut        -> XvOut (SelectClean + zero16 + SinkJump + RegSimd)
 *   Stage 26 (`st26_`, `StageSelect[2]`):      XvOut           -> XvOut (RegSimdMulti + RegSimdU8)
 *   Stage 27 (`st27_`, `StageSelect[3]`):      XvOut           -> XvOut (RegSimdU64 + LoopXmm + CarryChain + retarget ISA + Schedule)
 *   Stage 28 (`st28_`, `StageRegAlloc`):       XvOut           -> XlOut (14-GPR IRC GraphColor -> LinearScan -> AllSlots, validated)
 *   Stage 29 (`st29_`, `StageEmit`):           XlOut           -> ELF64 .o (BlockSharing + RelaxShort/AlignLoops or FuelSafepoint)
 *   Stage 30 (`st30_`, `StagePack`):           packTail++.o    -> .ixsip (only for --ixsip)
 *   Stage 31 (`st31_`, `StageExe`):            exeTail++.o     -> static seccomp-confined Linux ELF64 ET_EXEC (--exe / --exe --stdin)
 *
 * Each stage `.o` is compiled with `ixcc compile --replay-only` (ZERO undefined symbols,
 * `nm -u` completely empty), symbol-prefixed with `objcopy --prefix-symbols=st<k>_`, and linked
 * alongside `start_x86_64.o`, `nolibc_pthread.o`, `nolibc_libc.o`, and `trampoline.o`.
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

/* Exported IxCC symbols from the 32 symbol-prefixed stage object files (`st0_`..`st31_`). */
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
extern void st14_run(void)     __asm__("st14_cx_IxOS_SelfHost_StageFirOpt_stageFirOptRun.placed");

extern void st15_cx_init(void) __asm__("st15_cx_init");
extern void st15_run(void)     __asm__("st15_cx_IxOS_SelfHost_StageShapeBox_stageShapeBoxRun.placed");

extern void st16_cx_init(void) __asm__("st16_cx_init");
extern void st16_run(void)     __asm__("st16_cx_IxOS_SelfHost_StageShapeBoxPacked_stageShapeBoxPackedRun.placed");

extern void st17_cx_init(void) __asm__("st17_cx_init");
extern void st17_run(void)     __asm__("st17_cx_IxOS_SelfHost_StageOwnPlan_stageOwnPlanRun.placed");

extern void st18_cx_init(void) __asm__("st18_cx_init");
extern void st18_run(void)     __asm__("st18_cx_IxOS_SelfHost_StageOwnPlanArr_stageOwnPlanArrRun.placed");

extern void st19_cx_init(void) __asm__("st19_cx_init");
extern void st19_run(void)     __asm__("st19_cx_IxOS_SelfHost_StagePtrEq_stagePtrEqRun.placed");

extern void st20_cx_init(void) __asm__("st20_cx_init");
extern void st20_run(void)     __asm__("st20_cx_IxOS_SelfHost_StageArrConsume_stageArrConsumeRun.placed");

extern void st21_cx_init(void) __asm__("st21_cx_init");
extern void st21_run(void)     __asm__("st21_cx_IxOS_SelfHost_StageRtLir_stageRtLirRun.placed");

extern void st22_cx_init(void) __asm__("st22_cx_init");
extern void st22_run(void)     __asm__("st22_cx_IxOS_SelfHost_StageLirOptLocal_stageLirOptLocalRun.placed");

extern void st23_cx_init(void) __asm__("st23_cx_init");
extern void st23_run(void)     __asm__("st23_cx_IxOS_SelfHost_StageLirOptStructA_stageLirOptStructARun.placed");

extern void st24_cx_init(void) __asm__("st24_cx_init");
extern void st24_run(void)     __asm__("st24_cx_IxOS_SelfHost_StageLirOptStructB_stageLirOptStructBRun.placed");

extern void st25_cx_init(void) __asm__("st25_cx_init");
extern void st25_run(void)     __asm__("st25_cx_IxOS_SelfHost_StageSelect_stageSelectRun.placed");

extern void st26_cx_init(void) __asm__("st26_cx_init");
extern void st26_run(void)     __asm__("st26_cx_IxOS_SelfHost_StageSelect_stageSelectSimdRun.placed");

extern void st27_cx_init(void) __asm__("st27_cx_init");
extern void st27_run(void)     __asm__("st27_cx_IxOS_SelfHost_StageSelect_stageSelectSchedRun.placed");

extern void st28_cx_init(void) __asm__("st28_cx_init");
extern void st28_run(void)     __asm__("st28_cx_IxOS_SelfHost_StageRegAlloc_stageRegAllocRun.placed");

extern void st29_cx_init(void) __asm__("st29_cx_init");
extern void st29_run(void)     __asm__("st29_cx_IxOS_SelfHost_StageEmit_stageEmitRun.placed");

extern void st30_cx_init(void) __asm__("st30_cx_init");
extern void st30_run(void)     __asm__("st30_cx_IxOS_SelfHost_StagePack_stagePackRun.placed");

extern void st31_cx_init(void) __asm__("st31_cx_init");
extern void st31_run(void)     __asm__("st31_cx_IxOS_SelfHost_StageExe_stageExeRun.placed");

/* IxCC array header constants (`IxCC.Rt.Rc.Array.Layout`). */
#define IXCC_TAG_BOXED_ARR  0x7F01u
#define IXCC_TAG_BYTE_ARR   0x7F02u
#define IXCC_IMMORTAL_BOXED ((0x80000000ULL << 32) | ((uint64_t)IXCC_TAG_BOXED_ARR << 16) | 0xFFULL)

/* Wire flags bitmask (shared across all 32 stages). */
#define FLAG_IXOS_FUEL      0x01u
#define FLAG_IXOS_SLAB      0x02u
#define FLAG_STATS          0x04u
#define FLAG_PLAIN_RC       0x08u
#define FLAG_PACKED_EXPORTS 0x10u
#define FLAG_NO_OPT         0x20u
#define FLAG_ISA_SHIFT      6u
#define FLAG_ISA_MASK       0xC0u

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
    const char  *obj_path;
    const char  *ixsip_path;
    const char  *exe_path;
    uint8_t      cmd;          /* 0 = .o, 1 = .ixsip, 2 = --exe, 3 = --exe --stdin, 4 = --dump-ir natcells */
    uint8_t      flags;        /* bit0=fuel, bit1=slab, bit2=stats, bit3=plainRc, bit4=packedExports, bit5=noOpt, bits6..7=isa */
    uint64_t     heap_mb;
    const char  *roots[MAX_ROOTS];
    size_t       n_roots;
    PackEntryArg entries[MAX_ENTRIES];
    size_t       n_entries;
    const char  *init_sym;
    uint32_t     min_stack;
    bool         has_pack_opts;
    bool         stdin_mode;
    bool         dump_natcells;
    uint64_t     exe_stack;
    uint64_t     exe_region;
} CliOpts;

static void print_usage(FILE *f) {
    fprintf(f,
        "Usage: ixcc-native compile <in.ixe> [OPTIONS] (-o <out.o> | --exe <out.elf> | --ixsip <out.ixsip> | --dump-ir natcells)\n"
        "\n"
        "Self-hosted 100%% static zero-libc 32-stage IxCC compiler (Ixon v6 -> x86-64 ELF64 / static ET_EXEC / .ixsip).\n"
        "\n"
        "Options:\n"
        "  --root NAME|HEX|NAME=HEX   Root constant to compile (repeatable)\n"
        "  --opt                      Enable validated LIR SSA optimization (default)\n"
        "  --no-opt                   Disable LIR SSA optimization (faster compile)\n"
        "  --isa base|modern|avx512   Target x86-64 ISA profile (default: base)\n"
        "  --packed-exports           Infer cross-export packed array/struct parameter shapes\n"
        "  --dump-ir natcells         Print natcells FIR/shape diagnostic dump to stdout\n"
        "  --ixos                     Enable both --ixos-fuel and --ixos-slab\n"
        "  --ixos-fuel                Instrument cooperative fuel/yield safepoints (ixos_yield)\n"
        "  --ixos-slab                Instrument dynamic multi-slab refills (ixos_slab_alloc)\n"
        "  --plain-rc                 Force plain-RC lowering (skip counted-cells NatLib)\n"
        "  --rc auto|on               Reference-counting mode (accepted; --rc off rejected)\n"
        "  --heap-mb N                Per-stage virtual arena size in MiB (default: 49152, MAP_NORESERVE)\n"
        "  --stats                    Print per-stage compilation statistics and wall-clock time\n"
        "  -o <out.o>                 Emit x86-64 ELF64 relocatable object\n"
        "  --exe <out.elf>            Emit standalone static seccomp-confined Linux x86-64 executable\n"
        "  --stdin                    Read stdin ByteArray input for --exe\n"
        "  --stack BYTES              Stack size for --exe (default: 8 MiB)\n"
        "  --region BYTES             Heap region size for --exe (default: 64 MiB)\n"
        "  --ixsip <out.ixsip>        Compile and pack directly into validated .ixsip image\n"
        "  --entry SYM=HEX64[:kind]   Explicit .ixsip entrypoint (pure|monadic|step|actor)\n"
        "  --init SYM                 Init symbol for --ixsip (default: cx_init, '' for none)\n"
        "  --min-stack N              Minimum stack bytes for --ixsip (default: 65536)\n"
        "  --replay-only, --uncertified, --nat-cells, --no-embed-cert, --workers N, --max-* N  (accepted)\n");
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
            opts->obj_path = argv[++idx];
        } else if (strcmp(arg, "--ixsip") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --ixsip requires a path\n");
                return 2;
            }
            opts->ixsip_path = argv[++idx];
        } else if (strcmp(arg, "--exe") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --exe requires a path\n");
                return 2;
            }
            opts->exe_path = argv[++idx];
        } else if (strcmp(arg, "--stdin") == 0) {
            opts->stdin_mode = true;
        } else if (strcmp(arg, "--stack") == 0) {
            if (idx + 1 >= argc || !parse_u64_arg(argv[++idx], &opts->exe_stack)) {
                fprintf(stderr, "ixcc-native: --stack requires a byte count\n");
                return 2;
            }
        } else if (strcmp(arg, "--region") == 0) {
            if (idx + 1 >= argc || !parse_u64_arg(argv[++idx], &opts->exe_region)) {
                fprintf(stderr, "ixcc-native: --region requires a byte count\n");
                return 2;
            }
        } else if (strcmp(arg, "--dump-ir") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --dump-ir requires an IR level (natcells)\n");
                return 2;
            }
            const char *lvl = argv[++idx];
            if (strcmp(lvl, "natcells") != 0) {
                fprintf(stderr, "ixcc-native: unknown IR level '%s' (supported: natcells)\n", lvl);
                return 2;
            }
            opts->dump_natcells = true;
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
            opts->flags |= (FLAG_IXOS_FUEL | FLAG_IXOS_SLAB);
        } else if (strcmp(arg, "--ixos-fuel") == 0) {
            opts->flags |= FLAG_IXOS_FUEL;
        } else if (strcmp(arg, "--ixos-slab") == 0) {
            opts->flags |= FLAG_IXOS_SLAB;
        } else if (strcmp(arg, "--stats") == 0) {
            opts->flags |= FLAG_STATS;
        } else if (strcmp(arg, "--plain-rc") == 0) {
            opts->flags |= FLAG_PLAIN_RC;
        } else if (strcmp(arg, "--packed-exports") == 0) {
            opts->flags |= FLAG_PACKED_EXPORTS;
        } else if (strcmp(arg, "--opt") == 0) {
            opts->flags = (uint8_t)(opts->flags & (uint8_t)(~FLAG_NO_OPT));
        } else if (strcmp(arg, "--no-opt") == 0) {
            opts->flags |= FLAG_NO_OPT;
        } else if (strcmp(arg, "--isa") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --isa requires base, modern, or avx512\n");
                return 2;
            }
            const char *t = argv[++idx];
            uint8_t isa_bits = 0u;
            if (strcmp(t, "base") == 0) {
                isa_bits = 0u;
            } else if (strcmp(t, "modern") == 0) {
                isa_bits = 1u;
            } else if (strcmp(t, "avx512") == 0) {
                isa_bits = 2u;
            } else {
                fprintf(stderr, "ixcc-native: --isa takes base, modern, or avx512, not '%s'\n", t);
                return 2;
            }
            opts->flags = (uint8_t)((opts->flags & (uint8_t)(~FLAG_ISA_MASK)) |
                                    (uint8_t)(isa_bits << FLAG_ISA_SHIFT));
        } else if (strcmp(arg, "--rc") == 0) {
            if (idx + 1 >= argc) {
                fprintf(stderr, "ixcc-native: --rc requires auto or on\n");
                return 2;
            }
            const char *m = argv[++idx];
            if (strcmp(m, "off") == 0) {
                fprintf(stderr, "ixcc-native: --rc off has been removed on the unified counted-cells backend\n");
                return 2;
            } else if (strcmp(m, "auto") != 0 && strcmp(m, "on") != 0) {
                fprintf(stderr, "ixcc-native: unknown --rc mode '%s'\n", m);
                return 2;
            }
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
                   strcmp(arg, "--workers") == 0) {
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
    if (opts->ixsip_path && opts->exe_path) {
        fprintf(stderr, "ixcc-native: cannot combine --ixsip with --exe\n");
        return 2;
    }
    if ((opts->stdin_mode || opts->exe_stack != 0ULL || opts->exe_region != 0ULL) &&
        !opts->exe_path) {
        fprintf(stderr, "ixcc-native: --stdin/--stack/--region apply only to --exe\n");
        return 2;
    }
    if ((opts->flags & FLAG_PACKED_EXPORTS) != 0u && opts->stdin_mode) {
        fprintf(stderr, "ixcc-native: cannot combine --packed-exports with --stdin\n");
        return 2;
    }
    if (opts->ixsip_path) {
        opts->cmd = 1u;
    } else if (opts->exe_path) {
        opts->cmd = opts->stdin_mode ? 3u : 2u;
    } else if (opts->obj_path) {
        opts->cmd = 0u;
    } else if (opts->dump_natcells) {
        opts->cmd = 4u;
    } else {
        fprintf(stderr, "ixcc-native: missing output path (-o <out.o>, --exe <out.elf>, --ixsip <out.ixsip>, or --dump-ir natcells)\n");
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

static bool write_file_all(const char *path, const uint8_t *data, size_t len, bool executable) {
    if (executable) {
        (void)unlink(path);
    }
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, executable ? 0755 : 0644);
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

static inline void put_u64_le(uint8_t *p, uint64_t v) {
    for (size_t i = 0u; i < 8u; i++) {
        p[i] = (uint8_t)((v >> (8u * i)) & 0xFFULL);
    }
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
   its arena and its boxed input immediately upon completion. When `quiet_status3` is true,
   a status-3 fallback decline sets `*err_code = 3` without printing an error to stderr. */
static bool run_stage_ex(const char *name,
                         void (*init_fn)(void),
                         void (*run_fn)(void),
                         uint64_t heap_mb,
                         const uint8_t *in_bytes,
                         size_t in_len,
                         bool emit_stats,
                         bool quiet_status3,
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
        if (!(quiet_status3 && status == 3u)) {
            fprintf(stderr, "ixcc-native (%s): ", name);
            if (msg_len > 0u) {
                (void)fwrite(msg_ptr, 1u, (size_t)msg_len, stderr);
            }
            fprintf(stderr, "\n");
        }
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

static bool run_stage(const char *name,
                      void (*init_fn)(void),
                      void (*run_fn)(void),
                      uint64_t heap_mb,
                      const uint8_t *in_bytes,
                      size_t in_len,
                      bool emit_stats,
                      StageOutput *out,
                      int *err_code) {
    return run_stage_ex(name, init_fn, run_fn, heap_mb, in_bytes, in_len,
                        emit_stats, false, out, err_code);
}

static void free_stage_output(StageOutput *o) {
    if (o->map_base != NULL && o->map_len > 0u) {
        munmap(o->map_base, o->map_len);
    }
    memset(o, 0, sizeof(*o));
}

static bool read_var_u64(const uint8_t *buf, size_t len, size_t *off, uint64_t *out) {
    uint64_t acc   = 0ULL;
    unsigned shift = 0u;
    size_t   pos   = *off;
    for (unsigned step = 0u; step < 10u; step++) {
        if (pos >= len) {
            return false;
        }
        uint8_t byte = buf[pos++];
        if (step == 9u && (byte & 0xFEu) != 0u) {
            return false;
        }
        acc |= ((uint64_t)(byte & 0x7Fu) << shift);
        if ((byte & 0x80u) == 0u) {
            *off = pos;
            *out = acc;
            return true;
        }
        shift += 7u;
    }
    return false;
}

/* Unpack the second length-prefixed byte slice from `wBytes (wBytes ... tail) elfBytes`
   (each `WireBuf.wBytes` uses an LEB128 varint `wNat64` length prefix). */
static bool unpack_framed_elf(const uint8_t *framed, size_t framed_len,
                              const uint8_t **out_elf, size_t *out_elf_len) {
    size_t   off      = 0u;
    uint64_t tail_len = 0ULL;
    if (!read_var_u64(framed, framed_len, &off, &tail_len)) {
        return false;
    }
    if (tail_len > (uint64_t)(framed_len - off)) {
        return false;
    }
    off += (size_t)tail_len;
    uint64_t elf_len = 0ULL;
    if (!read_var_u64(framed, framed_len, &off, &elf_len)) {
        return false;
    }
    if (elf_len > (uint64_t)(framed_len - off)) {
        return false;
    }
    *out_elf     = framed + off;
    *out_elf_len = (size_t)elf_len;
    return true;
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

static bool run_step(const char *name, void (*init_fn)(void), void (*run_fn)(void),
                     uint64_t heap_mb, bool emit_stats, StageOutput *cur, int *err_code) {
    StageOutput next;
    bool ok = run_stage(name, init_fn, run_fn, heap_mb,
                        cur->payload, cur->payload_len, emit_stats, &next, err_code);
    free_stage_output(cur);
    if (!ok) {
        return false;
    }
    *cur = next;
    return true;
}

static void *compiler_worker(void *raw) {
    WorkerTask *task    = (WorkerTask *)raw;
    const CliOpts *opts = task->opts;
    bool emit_stats     = (opts->flags & FLAG_STATS) != 0u;
    bool use_packed     = ((opts->flags & FLAG_PACKED_EXPORTS) != 0u) &&
                          ((opts->flags & FLAG_PLAIN_RC) == 0u);
    bool run_lir_opt    = (opts->flags & FLAG_NO_OPT) == 0u;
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
        if (!run_step(kFrontStages[i].name, kFrontStages[i].init_fn, kFrontStages[i].run_fn,
                      opts->heap_mb, emit_stats, &cur, &err_code)) {
            task->exit_code = err_code;
            return NULL;
        }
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
    for (uint8_t phase = 0u; phase < 96u && !fo; phase++) {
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

    /* Final first-order inline + shrink + separateSharedRecPreP8 pass (mode=2) */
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
    if (!run_step("defun", st11_cx_init, st11_run, opts->heap_mb, emit_stats, &cur, &err_code)) {
        task->exit_code = err_code;
        return NULL;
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
        if (!run_step("narrow", st12_cx_init, st12_run, opts->heap_mb, emit_stats, &cur, &err_code)) {
            task->exit_code = err_code;
            return NULL;
        }
        StageOutput s_post2;
        bool ok_p2 = run_tagged_stage("anfshr-post2", st9_cx_init, st9_run, opts->heap_mb, 3u,
                                      cur.payload, cur.payload_len, emit_stats, &post_st, &s_post2, &err_code);
        free_stage_output(&cur);
        if (!ok_p2) {
            task->exit_code = err_code;
            return NULL;
        }
        cur = s_post2;
    }

    /* 4. FIR lowering (st13) + full 17-pass certified FirOpt (st14) */
    if (!run_step("firlow", st13_cx_init, st13_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
        !run_step("firopt", st14_cx_init, st14_run, opts->heap_mb, emit_stats, &cur, &err_code)) {
        task->exit_code = err_code;
        return NULL;
    }

    /* Optional `--dump-ir natcells` combined with `-o` / `--exe` / `--ixsip` */
    if (opts->dump_natcells && opts->cmd != 4u && cur.payload_len >= 1u) {
        size_t dmap_len = (cur.payload_len + 4095u) & ~(size_t)4095u;
        uint8_t *dbuf = (uint8_t *)mmap(NULL, dmap_len, PROT_READ | PROT_WRITE,
                                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (dbuf == MAP_FAILED) {
            free_stage_output(&cur);
            task->exit_code = 4;
            return NULL;
        }
        memcpy(dbuf, cur.payload, cur.payload_len);
        dbuf[0] = 4u; /* FirOut.cmd = 4 (`--dump-ir natcells`) */
        StageOutput dump_out;
        bool ok_d = run_stage(use_packed ? "shapeboxp-dump" : "shapebox-dump",
                              use_packed ? st16_cx_init : st15_cx_init,
                              use_packed ? st16_run     : st15_run,
                              opts->heap_mb, dbuf, cur.payload_len, emit_stats, &dump_out, &err_code);
        munmap(dbuf, dmap_len);
        if (!ok_d) {
            free_stage_output(&cur);
            task->exit_code = err_code;
            return NULL;
        }
        if (dump_out.payload_len > 0u) {
            (void)fwrite(dump_out.payload, 1u, dump_out.payload_len, stdout);
            if (dump_out.payload[dump_out.payload_len - 1u] != '\n') {
                fprintf(stdout, "\n");
            }
            fflush(stdout);
        }
        free_stage_output(&dump_out);
    }

    /* 5. Shape inference & NatCells boxing (st15 standard or st16 --packed-exports) */
    if (!run_step(use_packed ? "shapeboxp" : "shapebox",
                  use_packed ? st16_cx_init : st15_cx_init,
                  use_packed ? st16_run     : st15_run,
                  opts->heap_mb, emit_stats, &cur, &err_code)) {
        task->exit_code = err_code;
        return NULL;
    }
    if (opts->cmd == 4u) {
        if (cur.payload_len > 0u) {
            (void)fwrite(cur.payload, 1u, cur.payload_len, stdout);
            if (cur.payload[cur.payload_len - 1u] != '\n') {
                fprintf(stdout, "\n");
            }
            fflush(stdout);
        }
        free_stage_output(&cur);
        task->exit_code = 0;
        return NULL;
    }

    /* 6. Ownership planning: st17 (FBIP reset/reuse + borrows/uniqs), silent status-3 fallback to st18 */
    {
        StageOutput next;
        int own_rc = 4;
        bool ok_own = run_stage_ex("ownplan", st17_cx_init, st17_run, opts->heap_mb,
                                   cur.payload, cur.payload_len, emit_stats, true, &next, &own_rc);
        if (!ok_own && own_rc == 3) {
            ok_own = run_stage("ownplanarr", st18_cx_init, st18_run, opts->heap_mb,
                               cur.payload, cur.payload_len, emit_stats, &next, &own_rc);
        }
        free_stage_output(&cur);
        if (!ok_own) {
            task->exit_code = own_rc;
            return NULL;
        }
        cur = next;
    }

    /* 7. PtrEq analysis (st19) -> ArrayNative consumption & NatCells gates (st20) ->
          Runtime lowering + PtrEq + ArrayInline + tight clobbers/allowRbp (st21) */
    if (!run_step("ptreq",   st19_cx_init, st19_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
        !run_step("arrcons", st20_cx_init, st20_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
        !run_step("rtlir",   st21_cx_init, st21_run, opts->heap_mb, emit_stats, &cur, &err_code)) {
        task->exit_code = err_code;
        return NULL;
    }

    /* 8. Validated LIR SSA optimizer (st22 -> st23 -> st24 -> st22; skipped on `--no-opt`) */
    if (run_lir_opt) {
        if (!run_step("liropt-loc1", st22_cx_init, st22_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
            !run_step("liropt-sa",   st23_cx_init, st23_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
            !run_step("liropt-sb",   st24_cx_init, st24_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
            !run_step("liropt-loc2", st22_cx_init, st22_run, opts->heap_mb, emit_stats, &cur, &err_code)) {
            task->exit_code = err_code;
            return NULL;
        }
    }

    /* 9. Instruction selection (st25 -> st26 -> st27) -> IRC GraphColor/LinearScan RegAlloc (st28)
          -> Stacking, BlockSharing, RelaxShort/AlignLoops & validated ELF64 emit (st29) */
    if (!run_step("select1",  st25_cx_init, st25_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
        !run_step("select2",  st26_cx_init, st26_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
        !run_step("select3",  st27_cx_init, st27_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
        !run_step("regalloc", st28_cx_init, st28_run, opts->heap_mb, emit_stats, &cur, &err_code) ||
        !run_step("emit",     st29_cx_init, st29_run, opts->heap_mb, emit_stats, &cur, &err_code)) {
        task->exit_code = err_code;
        return NULL;
    }

    /* 10. Output emission: `-o`, `--ixsip` (st30), and/or `--exe` (st31) */
    const char *primary_out = opts->obj_path;
    if (opts->cmd == 0u) {
        if (!write_file_all(opts->obj_path, cur.payload, cur.payload_len, false)) {
            free_stage_output(&cur);
            task->exit_code = 2;
            return NULL;
        }
    } else if (opts->cmd == 1u) {
        if (opts->obj_path) {
            const uint8_t *elf_ptr = NULL;
            size_t         elf_len = 0u;
            if (!unpack_framed_elf(cur.payload, cur.payload_len, &elf_ptr, &elf_len) ||
                !write_file_all(opts->obj_path, elf_ptr, elf_len, false)) {
                free_stage_output(&cur);
                task->exit_code = 2;
                return NULL;
            }
        }
        if (!run_step("pack", st30_cx_init, st30_run, opts->heap_mb, emit_stats, &cur, &err_code)) {
            task->exit_code = err_code;
            return NULL;
        }
        primary_out = opts->ixsip_path;
        if (!write_file_all(opts->ixsip_path, cur.payload, cur.payload_len, false)) {
            free_stage_output(&cur);
            task->exit_code = 2;
            return NULL;
        }
    } else if (opts->cmd == 2u || opts->cmd == 3u) {
        if (opts->obj_path) {
            const uint8_t *elf_ptr = NULL;
            size_t         elf_len = 0u;
            if (!unpack_framed_elf(cur.payload, cur.payload_len, &elf_ptr, &elf_len) ||
                !write_file_all(opts->obj_path, elf_ptr, elf_len, false)) {
                free_stage_output(&cur);
                task->exit_code = 2;
                return NULL;
            }
        }
        if (!run_step("exe", st31_cx_init, st31_run, opts->heap_mb, emit_stats, &cur, &err_code)) {
            task->exit_code = err_code;
            return NULL;
        }
        primary_out = opts->exe_path;
        if (!write_file_all(opts->exe_path, cur.payload, cur.payload_len, true)) {
            free_stage_output(&cur);
            task->exit_code = 2;
            return NULL;
        }
    }

    uint64_t total_ms = monotonic_ms() - t_total0;
    if (emit_stats && primary_out) {
        fprintf(stdout, "ixcc-native: wrote %s (%zu bytes) in %" PRIu64 " ms\n",
                primary_out, cur.payload_len, total_ms);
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
    } else if (opts.cmd == 2u || opts.cmd == 3u) {
        req_len += 16u; /* exe_stack(u64 LE) + exe_region(u64 LE) */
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
    } else if (opts.cmd == 2u || opts.cmd == 3u) {
        put_u64_le(req_buf + off, opts.exe_stack);
        off += 8u;
        put_u64_le(req_buf + off, opts.exe_region);
        off += 8u;
    }

    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0 ||
        pthread_attr_setstacksize(&attr, (size_t)WORKER_STACK_BYTES) != 0) {
        fprintf(stderr, "ixcc-native: failed to configure worker thread stack\n");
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

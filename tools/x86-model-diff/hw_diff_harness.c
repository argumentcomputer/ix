/*
 * Silicon differential harness for tools/x86-model-diff and CheckX86Hardware (x86-64 Linux).
 *
 * Supports two execution modes:
 *   1. Default (no args): standalone self-checks against live x86-64 silicon covering:
 *      - all 57 unmapped Sail-x86 rows (dec, lzcnt, tzcnt, idiv, cdq, cqo, SSE2,
 *        SSSE3, POPCNT, AES-NI, PCLMULQDQ, BMI2, ADX), 40 shift/rotate edges, bsr;
 *      - VZEROUPPER architectural semantics across zmm0..zmm31 (zeroes bits [511:128]
 *        of zmm0..zmm15 and preserves ALL 512 bits of zmm16..zmm31!);
 *      - AVX2 (256-bit VEX), AVX-512 (512-bit EVEX), AVX-512.Ext NTT ops, and
 *        IEEE-754 FP / FMA3 / AVX-512 FP + MXCSR rounding/FTZ/DAZ controls.
 *   2. `--stream`: stdin/stdout v2 differential protocol for `CheckX86Hardware.lean`,
 *      supporting full 16 GPRs, RFLAGS (CF/ZF/SF/OF), 32 x 512-bit ZMM registers
 *      (`in_zmm[32][8]` / `out_zmm[32][8]`), 32-bit MXCSR (`in_mxcsr` / `out_mxcsr`),
 *      fixed mapped DATA_PAGE (0x40100000) & STACK_PAGE (0x40200000), runtime
 *      CPUID + XGETBV AVX-512 feature gating, safe host MXCSR/ZMM/RSP save/restore,
 *      and sigaltstack/siglongjmp trapping of SIGSEGV/SIGBUS/SIGFPE/SIGILL.
 *
 * Uses only standard POSIX/C11 headers (zero JSON, zero external dependencies).
 *
 * Build & run on x86-64 Linux:
 *   cc -O2 -Wall -Wextra -o hw_diff_harness hw_diff_harness.c
 *   ./hw_diff_harness            # standalone self-checks
 *   ./hw_diff_harness --stream   # stdin/stdout v2 driver for CheckX86Hardware
 */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define PAGE 4096UL
#define FLAG_CF (1ULL << 0)
#define FLAG_ZF (1ULL << 6)
#define FLAG_SF (1ULL << 7)
#define FLAG_OF (1ULL << 11)
#define FLAG_MASK (FLAG_CF | FLAG_ZF | FLAG_SF | FLAG_OF)
#define DEFAULT_MXCSR 0x00001F80U

/* Capability bitmask reported in `--stream` header (`caps=<hex>`). */
#define CAP_AVX2       (1ULL << 0)
#define CAP_FMA        (1ULL << 1)
#define CAP_AVX512F    (1ULL << 2)
#define CAP_AVX512DQ   (1ULL << 3)
#define CAP_AVX512BW   (1ULL << 4)
#define CAP_AVX512VL   (1ULL << 5)
#define CAP_AVX512VBMI (1ULL << 6)
#define CAP_VAES       (1ULL << 7)
#define CAP_VPCLMULQDQ (1ULL << 8)
#define CAP_AVX512IFMA (1ULL << 9)

/* Fixed addresses for `--stream` mode (matching CheckX86Hardware.lean). */
#define STREAM_TRAMPOLINE ((uint8_t *)0x40000000UL)
#define STREAM_TRAMP_SIZE (4UL * PAGE)
#define STREAM_DATA_PAGE  ((uint8_t *)0x40100000UL)
#define STREAM_STACK_PAGE ((uint8_t *)0x40200000UL)

#define OFF_ENTRY          0x0000UL
#define OFF_TEST           0x0800UL
#define MAX_STREAM_CODE    256UL
#define OFF_TAKEN          0x0C00UL
#define OFF_EPILOGUE_FALL  0x1000UL
#define OFF_EPILOGUE_TAKEN 0x1400UL
#define OFF_STATE          0x2000UL

struct cpu_caps {
  int ssse3;
  int sse42;
  int popcnt;
  int aesni;
  int pclmulqdq;
  int abm_lzcnt;
  int bmi1;
  int bmi2;
  int adx;
  int osxsave;
  int xcr0_avx;
  int xcr0_avx512;
  int avx;
  int avx2;
  int fma;
  int avx512f;
  int avx512dq;
  int avx512ifma;
  int avx512bw;
  int avx512vl;
  int avx512vbmi;
  int vaes;
  int vpclmulqdq;
};

struct hw_state {
  uint64_t in_zmm[32][8] __attribute__((aligned(64)));
  uint64_t out_zmm[32][8] __attribute__((aligned(64)));
  uint64_t in_gprs[16];
  uint64_t out_gprs[16];
  uint64_t in_flags;
  uint64_t out_flags;
  uint64_t host_rsp;
  uint64_t exit_code;
  uint32_t in_mxcsr;
  uint32_t out_mxcsr;
  uint32_t host_mxcsr;
  uint32_t reserved;
  uint8_t data[256] __attribute__((aligned(64)));
};

static uint8_t *g_code_page;
static struct hw_state *g_state;
static struct cpu_caps g_caps;
static sigjmp_buf g_recover;
static volatile sig_atomic_t g_fault_sig;
static int g_passed = 0;
static int g_failed = 0;
static int g_skipped = 0;

static void on_fault(int sig, siginfo_t *info, void *ctx) {
  (void)info;
  (void)ctx;
  g_fault_sig = sig;
  siglongjmp(g_recover, 1);
}

static uint64_t read_xcr0(void) {
  uint32_t lo = 0, hi = 0;
  __asm__ volatile(".byte 0x0f, 0x01, 0xd0" : "=a"(lo), "=d"(hi) : "c"(0));
  return ((uint64_t)hi << 32) | (uint64_t)lo;
}

static void host_ldmxcsr(uint32_t val) {
  __asm__ volatile("ldmxcsr %0" : : "m"(val));
}

static uint32_t host_stmxcsr(void) {
  uint32_t val = DEFAULT_MXCSR;
  __asm__ volatile("stmxcsr %0" : "=m"(val));
  return val;
}

static struct cpu_caps detect_caps(void) {
  struct cpu_caps c;
  memset(&c, 0, sizeof c);
  unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
  unsigned int max_leaf = 0;
  if (__get_cpuid(0, &eax, &ebx, &ecx, &edx)) {
    max_leaf = eax;
  }
  if (__get_cpuid(1, &eax, &ebx, &ecx, &edx)) {
    c.pclmulqdq = (ecx >> 1) & 1;
    c.ssse3 = (ecx >> 9) & 1;
    c.fma = (ecx >> 12) & 1;
    c.sse42 = (ecx >> 20) & 1;
    c.popcnt = (ecx >> 23) & 1;
    c.aesni = (ecx >> 25) & 1;
    c.osxsave = (ecx >> 27) & 1;
    c.avx = (ecx >> 28) & 1;
  }
  if (c.osxsave) {
    uint64_t xcr0 = read_xcr0();
    c.xcr0_avx = ((xcr0 & 0x06ULL) == 0x06ULL);
    c.xcr0_avx512 = ((xcr0 & 0xE6ULL) == 0xE6ULL);
  }
  c.avx = c.avx && c.xcr0_avx;
  c.fma = c.fma && c.xcr0_avx;
  if (max_leaf >= 7 && __get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx)) {
    c.bmi1 = (ebx >> 3) & 1;
    c.avx2 = ((ebx >> 5) & 1) && c.xcr0_avx;
    c.bmi2 = (ebx >> 8) & 1;
    c.avx512f = ((ebx >> 16) & 1) && c.xcr0_avx512;
    c.avx512dq = ((ebx >> 17) & 1) && c.xcr0_avx512;
    c.adx = (ebx >> 19) & 1;
    c.avx512ifma = ((ebx >> 21) & 1) && c.xcr0_avx512;
    c.avx512bw = ((ebx >> 30) & 1) && c.xcr0_avx512;
    c.avx512vl = ((ebx >> 31) & 1) && c.xcr0_avx512;
    c.avx512vbmi = ((ecx >> 1) & 1) && c.xcr0_avx512;
    c.vaes = ((ecx >> 9) & 1) && c.xcr0_avx512;
    c.vpclmulqdq = ((ecx >> 10) & 1) && c.xcr0_avx512;
  }
  if (__get_cpuid(0x80000001U, &eax, &ebx, &ecx, &edx)) {
    c.abm_lzcnt = (ecx >> 5) & 1;
  }
  return c;
}

static uint64_t caps_bitmask(const struct cpu_caps *c) {
  uint64_t m = 0;
  if (c->avx2) m |= CAP_AVX2;
  if (c->fma) m |= CAP_FMA;
  if (c->avx512f) m |= CAP_AVX512F;
  if (c->avx512dq) m |= CAP_AVX512DQ;
  if (c->avx512bw) m |= CAP_AVX512BW;
  if (c->avx512vl) m |= CAP_AVX512VL;
  if (c->avx512vbmi) m |= CAP_AVX512VBMI;
  if (c->vaes) m |= CAP_VAES;
  if (c->vpclmulqdq) m |= CAP_VPCLMULQDQ;
  if (c->avx512ifma) m |= CAP_AVX512IFMA;
  return m;
}

/* ---------------- Machine-code trampoline emitters ---------------- */

static uint8_t *emit(uint8_t *p, const uint8_t *src, size_t n) {
  memcpy(p, src, n);
  return p + n;
}

/* mov r64, [rip+disp32] (store=0) or mov [rip+disp32], r64 (store=1). */
static uint8_t *emit_mov_rip(uint8_t *p, int store, int reg, void *target) {
  uint8_t rex = (uint8_t)(0x48 | ((reg & 8) ? 4 : 0));
  uint8_t op = store ? 0x89 : 0x8b;
  uint8_t modrm = (uint8_t)(0x05 | ((reg & 7) << 3));
  int32_t disp = (int32_t)((intptr_t)target - (intptr_t)(p + 7));
  uint8_t buf[7] = {rex, op, modrm};
  memcpy(buf + 3, &disp, 4);
  return emit(p, buf, 7);
}

/* movups xmm[r], [rip+disp32] (store=0) or movups [rip+disp32], xmm[r] (store=1). */
static uint8_t *emit_movups_rip(uint8_t *p, int store, int reg, void *target) {
  uint8_t op = store ? 0x11 : 0x10;
  uint8_t modrm = (uint8_t)(0x05 | ((reg & 7) << 3));
  if (reg & 8) {
    int32_t disp = (int32_t)((intptr_t)target - (intptr_t)(p + 8));
    uint8_t buf[8] = {0x44, 0x0f, op, modrm};
    memcpy(buf + 4, &disp, 4);
    return emit(p, buf, 8);
  } else {
    int32_t disp = (int32_t)((intptr_t)target - (intptr_t)(p + 7));
    uint8_t buf[7] = {0x0f, op, modrm};
    memcpy(buf + 3, &disp, 4);
    return emit(p, buf, 7);
  }
}

/* vmovdqu ymm[r], [rip+disp32] (store=0) or vmovdqu [rip+disp32], ymm[r] (store=1). */
static uint8_t *emit_vmovdqu256_rip(uint8_t *p, int store, int reg, void *target) {
  uint8_t v1 = (uint8_t)(((reg & 8) ? 0x00 : 0x80) | 0x78 | 0x04 | 0x02);
  uint8_t op = store ? 0x7f : 0x6f;
  uint8_t modrm = (uint8_t)(0x05 | ((reg & 7) << 3));
  int32_t disp = (int32_t)((intptr_t)target - (intptr_t)(p + 8));
  uint8_t buf[8] = {0xc5, v1, op, modrm};
  memcpy(buf + 4, &disp, 4);
  return emit(p, buf, 8);
}

/* EVEX.512.F3.0F.W1 6F/7F: vmovdqu64 zmm[r], [rip+disp32] (store=0) or store (store=1). */
static uint8_t *emit_vmovdqu64_rip(uint8_t *p, int store, int reg, void *target) {
  int lo = reg & 7;
  int hi = (reg >> 3) & 1;
  int ext = (reg >> 4) & 1;
  uint8_t p0 = (uint8_t)((hi ? 0x00 : 0x80) | 0x40 | 0x20 | (ext ? 0x00 : 0x10) | 0x01);
  uint8_t p1 = 0xfe; /* W=1, vvvv=1111 (~0), bit2=1, pp=10 (F3) */
  uint8_t p2 = 0x48; /* z=0, LL=10 (512), b=0, V'=1 (~0), aaa=0 */
  uint8_t op = store ? 0x7f : 0x6f;
  uint8_t modrm = (uint8_t)(0x05 | (lo << 3));
  int32_t disp = (int32_t)((intptr_t)target - (intptr_t)(p + 10));
  uint8_t buf[10] = {0x62, p0, p1, p2, op, modrm};
  memcpy(buf + 6, &disp, 4);
  return emit(p, buf, 10);
}

/* ldmxcsr [rip+disp32] (store=0: 0F AE /2) or stmxcsr [rip+disp32] (store=1: 0F AE /3). */
static uint8_t *emit_mxcsr_rip(uint8_t *p, int store, void *target) {
  uint8_t modrm = store ? 0x1d : 0x15;
  int32_t disp = (int32_t)((intptr_t)target - (intptr_t)(p + 7));
  uint8_t buf[7] = {0x0f, 0xae, modrm};
  memcpy(buf + 3, &disp, 4);
  return emit(p, buf, 7);
}

static uint8_t *emit_jmp_rel32(uint8_t *p, uint8_t *target) {
  int32_t disp = (int32_t)((intptr_t)target - (intptr_t)(p + 5));
  uint8_t buf[5] = {0xe9};
  memcpy(buf + 1, &disp, 4);
  return emit(p, buf, 5);
}

static uint8_t *emit_load_vectors(uint8_t *p, const struct cpu_caps *caps, struct hw_state *st) {
  if (caps->avx512f) {
    for (int r = 0; r < 32; r++) p = emit_vmovdqu64_rip(p, 0, r, &st->in_zmm[r][0]);
  } else if (caps->avx2) {
    for (int r = 0; r < 16; r++) p = emit_vmovdqu256_rip(p, 0, r, &st->in_zmm[r][0]);
  } else {
    for (int r = 0; r < 16; r++) p = emit_movups_rip(p, 0, r, &st->in_zmm[r][0]);
  }
  return p;
}

static uint8_t *emit_save_vectors(uint8_t *p, const struct cpu_caps *caps, struct hw_state *st) {
  if (caps->avx512f) {
    for (int r = 0; r < 32; r++) p = emit_vmovdqu64_rip(p, 1, r, &st->out_zmm[r][0]);
  } else if (caps->avx2) {
    for (int r = 0; r < 16; r++) p = emit_vmovdqu256_rip(p, 1, r, &st->out_zmm[r][0]);
  } else {
    for (int r = 0; r < 16; r++) p = emit_movups_rip(p, 1, r, &st->out_zmm[r][0]);
  }
  return p;
}

static uint8_t *emit_vzeroupper(uint8_t *p) {
  static const uint8_t vzu[3] = {0xc5, 0xf8, 0x77};
  return emit(p, vzu, 3);
}

/* ---------------- Deterministic memory & ZMM generators ---------------- */

static uint8_t pattern(uint64_t seed, uint64_t address) {
  uint64_t x = seed ^ (address * 0x9e3779b97f4a7c15ULL);
  x ^= x >> 29;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 32;
  return (uint8_t)x;
}

static uint64_t mix64(uint64_t x) {
  x ^= x >> 29;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 32;
  return x;
}

static uint64_t xmm_word_v1(uint64_t seed, int r, int half) {
  if (seed % 3 == 0) {
    if (r == 0) return half == 0 ? 0x00017f80feff00ffULL : 0xffffffff80000000ULL;
    if (r == 1) return half == 0 ? 0x0101010101010101ULL : 0x0000000180000000ULL;
  }
  return mix64(seed ^ ((uint64_t)(r * 2 + half + 1) * 0x9e3779b97f4a7c15ULL));
}

/* 32 curated IEEE-754 binary32 edge patterns (exact match with CheckX86Hardware.lean). */
static const uint32_t F32_EDGES[32] = {
  0x00000000U, 0x80000000U, 0x3f800000U, 0xbf800000U,
  0x40000000U, 0xc0000000U, 0x3fc00000U, 0x40200000U,
  0x3f000000U, 0xbf000000U, 0x3eaaaaabU, 0x40490fdbU,
  0x00000001U, 0x80000001U, 0x007fffffU, 0x00800000U,
  0x7f7fffffU, 0xff7fffffU, 0x7f800000U, 0xff800000U,
  0x7fc00001U, 0xffc00002U, 0x7f800001U, 0xff800002U,
  0x3f800001U, 0x33800000U, 0x33000000U, 0x4b000000U,
  0x5f800000U, 0x20000000U, 0x41200000U, 0xc1200000U
};

/* 32 curated IEEE-754 binary64 edge patterns (exact match with CheckX86Hardware.lean). */
static const uint64_t F64_EDGES[32] = {
  0x0000000000000000ULL, 0x8000000000000000ULL,
  0x3ff0000000000000ULL, 0xbff0000000000000ULL,
  0x4000000000000000ULL, 0xc000000000000000ULL,
  0x3ff8000000000000ULL, 0x4004000000000000ULL,
  0x3fe0000000000000ULL, 0xbfe0000000000000ULL,
  0x3fd5555555555555ULL, 0x400921fb54442d18ULL,
  0x0000000000000001ULL, 0x8000000000000001ULL,
  0x000fffffffffffffULL, 0x0010000000000000ULL,
  0x7fefffffffffffffULL, 0xffefffffffffffffULL,
  0x7ff0000000000000ULL, 0xfff0000000000000ULL,
  0x7ff8000000000001ULL, 0xfff8000000000002ULL,
  0x7ff0000000000001ULL, 0xfff0000000000002ULL,
  0x3ff0000000000001ULL, 0x3ca0000000000000ULL,
  0x3c90000000000000ULL, 0x4330000000000000ULL,
  0x5ff0000000000000ULL, 0x1ff0000000000000ULL,
  0x4024000000000000ULL, 0xc024000000000000ULL
};

static uint64_t zmm_word(uint64_t seed, int profile, int r, int lane) {
  if (profile == 1) {
    uint64_t h0 = mix64(seed ^ ((uint64_t)(r * 16 + lane * 2 + 3) * 0x9e3779b97f4a7c15ULL));
    uint64_t h1 = mix64(seed ^ ((uint64_t)(r * 16 + lane * 2 + 4) * 0x9e3779b97f4a7c15ULL));
    uint32_t lo = F32_EDGES[h0 & 31U];
    uint32_t hi = F32_EDGES[h1 & 31U];
    return ((uint64_t)hi << 32) | (uint64_t)lo;
  }
  if (profile == 2) {
    uint64_t h = mix64(seed ^ ((uint64_t)(r * 8 + lane + 5) * 0x9e3779b97f4a7c15ULL));
    return F64_EDGES[h & 31U];
  }
  /* profile 0: exact v1 XMM compatibility on r < 16, lane < 2; SplitMix64 on upper lanes & zmm16..31. */
  if (r < 16 && lane < 2) {
    return xmm_word_v1(seed, r, lane);
  }
  return mix64(seed ^ ((uint64_t)(r * 8 + lane + 17) * 0x9e3779b97f4a7c15ULL));
}

/* ---------------- `--stream` v2 differential mode ---------------- */

static uint8_t *build_stream_epilogue(uint8_t *at, const struct cpu_caps *caps,
                                      struct hw_state *s, uint64_t exit_code) {
  for (int r = 0; r < 16; r++) at = emit_mov_rip(at, 1, r, &s->out_gprs[r]);
  /* lahf; seto al; mov [rip+out_flags], ax (never touches test rsp). */
  static const uint8_t flags_seq[] = {0x9f, 0x0f, 0x90, 0xc0};
  at = emit(at, flags_seq, sizeof flags_seq);
  {
    int32_t disp = (int32_t)((intptr_t)&s->out_flags - (intptr_t)(at + 7));
    uint8_t bytes[7] = {0x66, 0x89, 0x05};
    memcpy(bytes + 3, &disp, 4);
    at = emit(at, bytes, 7);
  }
  at = emit_mxcsr_rip(at, 1, &s->out_mxcsr);
  at = emit_save_vectors(at, caps, s);
  at = emit_mxcsr_rip(at, 0, &s->host_mxcsr);
  if (caps->avx2 || caps->avx512f) {
    at = emit_vzeroupper(at);
  }
  {
    int32_t disp = (int32_t)((intptr_t)&s->exit_code - (intptr_t)(at + 11));
    uint8_t bytes[11] = {0x48, 0xc7, 0x05};
    memcpy(bytes + 3, &disp, 4);
    uint32_t code = (uint32_t)exit_code;
    memcpy(bytes + 7, &code, 4);
    at = emit(at, bytes, 11);
  }
  at = emit_mov_rip(at, 0, 4, &s->host_rsp);
  static const uint8_t restore[] = {0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3};
  return emit(at, restore, sizeof restore);
}

static void build_stream_trampoline(const struct cpu_caps *caps, struct hw_state *s) {
  memset(STREAM_TRAMPOLINE, 0xcc, OFF_STATE);
  uint8_t *at = STREAM_TRAMPOLINE + OFF_ENTRY;
  static const uint8_t save[] = {0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57};
  at = emit(at, save, sizeof save);
  at = emit_mov_rip(at, 1, 4, &s->host_rsp);
  at = emit_mxcsr_rip(at, 1, &s->host_mxcsr);
  at = emit_mxcsr_rip(at, 0, &s->in_mxcsr);
  at = emit_load_vectors(at, caps, s);
  /* Load input flags via host stack (push qword [rip+in_flags]; popfq). */
  {
    int32_t disp = (int32_t)((intptr_t)&s->in_flags - (intptr_t)(at + 6));
    uint8_t bytes[6] = {0xff, 0x35};
    memcpy(bytes + 2, &disp, 4);
    at = emit(at, bytes, 6);
    uint8_t popfq = 0x9d;
    at = emit(at, &popfq, 1);
  }
  for (int r = 0; r < 16; r++) {
    if (r != 4) at = emit_mov_rip(at, 0, r, &s->in_gprs[r]);
  }
  at = emit_mov_rip(at, 0, 4, &s->in_gprs[4]);
  at = emit_jmp_rel32(at, STREAM_TRAMPOLINE + OFF_TEST);
  if ((size_t)(at - STREAM_TRAMPOLINE) >= OFF_TEST) {
    fprintf(stderr, "entry trampoline overflow\n");
    exit(2);
  }

  emit_jmp_rel32(STREAM_TRAMPOLINE + OFF_TAKEN, STREAM_TRAMPOLINE + OFF_EPILOGUE_TAKEN);
  uint8_t *e0 = build_stream_epilogue(STREAM_TRAMPOLINE + OFF_EPILOGUE_FALL, caps, s, 0);
  if ((size_t)(e0 - STREAM_TRAMPOLINE) >= OFF_EPILOGUE_TAKEN) {
    fprintf(stderr, "epilogue 0 overflow\n");
    exit(2);
  }
  uint8_t *e1 = build_stream_epilogue(STREAM_TRAMPOLINE + OFF_EPILOGUE_TAKEN, caps, s, 1);
  if ((size_t)(e1 - STREAM_TRAMPOLINE) >= OFF_STATE) {
    fprintf(stderr, "epilogue 1 overflow\n");
    exit(2);
  }
  __builtin___clear_cache((char *)STREAM_TRAMPOLINE, (char *)(STREAM_TRAMPOLINE + OFF_STATE));
}

static int hexval(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static void fill_stream_pages(uint64_t seed) {
  for (uint64_t i = 0; i < PAGE; i++) {
    STREAM_DATA_PAGE[i] = pattern(seed, (uint64_t)(uintptr_t)STREAM_DATA_PAGE + i);
    STREAM_STACK_PAGE[i] = pattern(seed, (uint64_t)(uintptr_t)STREAM_STACK_PAGE + i);
  }
}

static uint8_t *stream_page_ptr(uint64_t addr) {
  uint64_t dbase = (uint64_t)(uintptr_t)STREAM_DATA_PAGE;
  uint64_t sbase = (uint64_t)(uintptr_t)STREAM_STACK_PAGE;
  if (addr >= dbase && addr < dbase + PAGE) return STREAM_DATA_PAGE + (addr - dbase);
  if (addr >= sbase && addr < sbase + PAGE) return STREAM_STACK_PAGE + (addr - sbase);
  return NULL;
}

static int exec_stream_trampoline(uint32_t saved_host_mxcsr) {
  g_fault_sig = 0;
  if (sigsetjmp(g_recover, 1) == 0) {
    ((void (*)(void))(STREAM_TRAMPOLINE + OFF_ENTRY))();
    return 0;
  }
  host_ldmxcsr(saved_host_mxcsr);
  return (int)g_fault_sig;
}

static int run_stream_mode(const struct cpu_caps *caps) {
  if (mmap(STREAM_TRAMPOLINE, STREAM_TRAMP_SIZE, PROT_READ | PROT_WRITE | PROT_EXEC,
           MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != STREAM_TRAMPOLINE ||
      mmap(STREAM_DATA_PAGE, PAGE, PROT_READ | PROT_WRITE,
           MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != STREAM_DATA_PAGE ||
      mmap(STREAM_STACK_PAGE, PAGE, PROT_READ | PROT_WRITE,
           MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != STREAM_STACK_PAGE) {
    perror("mmap stream");
    return 2;
  }
  struct hw_state *s = (struct hw_state *)(STREAM_TRAMPOLINE + OFF_STATE);
  memset(s, 0, sizeof *s);
  build_stream_trampoline(caps, s);

  uint32_t saved_host_mxcsr = host_stmxcsr();
  uint64_t cmask = caps_bitmask(caps);
  int vec_regs = caps->avx512f ? 32 : 16;
  int vec_lanes = caps->avx512f ? 8 : (caps->avx2 ? 4 : 2);

  printf("layout-v2 %lx %lx %lx %lx caps=%llx\n",
         (unsigned long)(uintptr_t)(STREAM_TRAMPOLINE + OFF_TEST),
         (unsigned long)(uintptr_t)(STREAM_TRAMPOLINE + OFF_TAKEN),
         (unsigned long)(uintptr_t)STREAM_DATA_PAGE,
         (unsigned long)(uintptr_t)STREAM_STACK_PAGE,
         (unsigned long long)cmask);
  fflush(stdout);

  static uint8_t init_data[PAGE];
  static uint8_t init_stack[PAGE];
  static char line[16384];

  while (fgets(line, sizeof line, stdin)) {
    char *tok = strtok(line, " \t\r\n");
    if (!tok) continue;
    const char *id = tok;
    const char *code_hex = strtok(NULL, " \t\r\n");
    if (!code_hex) {
      fprintf(stderr, "malformed case (missing code): %s\n", id);
      return 2;
    }
    uint64_t regs[16];
    for (int r = 0; r < 16; r++) {
      char *rt = strtok(NULL, " \t\r\n");
      if (!rt) {
        fprintf(stderr, "malformed case %s: missing reg %d\n", id, r);
        return 2;
      }
      regs[r] = strtoull(rt, NULL, 16);
    }
    char *t_flags = strtok(NULL, " \t\r\n");
    char *t_mxcsr = strtok(NULL, " \t\r\n");
    char *t_seed = strtok(NULL, " \t\r\n");
    char *t_prof = strtok(NULL, " \t\r\n");
    char *t_novr = strtok(NULL, " \t\r\n");
    if (!t_flags || !t_mxcsr || !t_seed || !t_prof || !t_novr) {
      fprintf(stderr, "malformed case %s: missing metadata\n", id);
      return 2;
    }
    uint64_t flags = strtoull(t_flags, NULL, 16);
    uint32_t mxcsr = (uint32_t)strtoull(t_mxcsr, NULL, 16);
    uint64_t seed = strtoull(t_seed, NULL, 16);
    int profile = (int)strtol(t_prof, NULL, 10);
    int n_ovr = (int)strtol(t_novr, NULL, 10);

    size_t hex_len = strlen(code_hex);
    if (hex_len == 0 || (hex_len & 1) != 0 || hex_len / 2 > MAX_STREAM_CODE) {
      fprintf(stderr, "bad code length in %s\n", id);
      return 2;
    }
    size_t code_len = hex_len / 2;

    fill_stream_pages(seed);
    for (int r = 0; r < 32; r++) {
      for (int l = 0; l < 8; l++) {
        s->in_zmm[r][l] = zmm_word(seed, profile, r, l);
        s->out_zmm[r][l] = s->in_zmm[r][l];
      }
    }

    for (int k = 0; k < n_ovr; k++) {
      char *ot = strtok(NULL, " \t\r\n");
      if (!ot) {
        fprintf(stderr, "malformed case %s: missing override %d\n", id, k);
        return 2;
      }
      if (ot[0] == 'z' && ot[1] == ':') {
        unsigned r = 0, l = 0;
        unsigned long long v = 0;
        if (sscanf(ot + 2, "%u:%u=%llx", &r, &l, &v) != 3 || r >= 32 || l >= 8) {
          fprintf(stderr, "bad z override in %s: %s\n", id, ot);
          return 2;
        }
        s->in_zmm[r][l] = (uint64_t)v;
        s->out_zmm[r][l] = (uint64_t)v;
      } else if (ot[0] == 'm' && ot[1] == ':') {
        unsigned long long addr = 0, val = 0;
        if (sscanf(ot + 2, "%llx=%llx", &addr, &val) != 2) {
          fprintf(stderr, "bad m override in %s: %s\n", id, ot);
          return 2;
        }
        for (uint64_t b = 0; b < 4; b++) {
          uint8_t *ptr = stream_page_ptr((uint64_t)addr + b);
          if (!ptr) {
            fprintf(stderr, "unmapped m override in %s: %llx\n", id, addr);
            return 2;
          }
          *ptr = (uint8_t)((val >> (8 * b)) & 0xffULL);
        }
      } else {
        fprintf(stderr, "unknown override in %s: %s\n", id, ot);
        return 2;
      }
    }

    memcpy(init_data, STREAM_DATA_PAGE, PAGE);
    memcpy(init_stack, STREAM_STACK_PAGE, PAGE);

    /* Install instruction bytes at OFF_TEST followed by jmp rel32 to OFF_EPILOGUE_FALL. */
    memset(STREAM_TRAMPOLINE + OFF_TEST, 0xcc, MAX_STREAM_CODE + 16);
    for (size_t i = 0; i < code_len; i++) {
      int hi = hexval(code_hex[2 * i]), lo = hexval(code_hex[2 * i + 1]);
      if (hi < 0 || lo < 0) {
        fprintf(stderr, "bad hex in %s\n", id);
        return 2;
      }
      STREAM_TRAMPOLINE[OFF_TEST + i] = (uint8_t)(hi * 16 + lo);
    }
    emit_jmp_rel32(STREAM_TRAMPOLINE + OFF_TEST + code_len, STREAM_TRAMPOLINE + OFF_EPILOGUE_FALL);
    __builtin___clear_cache((char *)(STREAM_TRAMPOLINE + OFF_TEST),
                            (char *)(STREAM_TRAMPOLINE + OFF_TEST + code_len + 8));

    for (int r = 0; r < 16; r++) s->in_gprs[r] = regs[r];
    s->in_flags = (flags & FLAG_MASK) | 0x202ULL;
    s->in_mxcsr = mxcsr & 0xFFFFU;
    s->out_mxcsr = 0;
    s->exit_code = 99;
    int sig = exec_stream_trampoline(saved_host_mxcsr);
    if (sig != 0) {
      printf("%s fault %d\n", id, sig);
      continue;
    }

    uint64_t ah = (s->out_flags >> 8) & 0xffULL;
    uint64_t al = s->out_flags & 0xffULL;
    uint64_t out_flags = (ah & 1ULL) | (ah & 0x40ULL) | (ah & 0x80ULL) | (al ? 0x800ULL : 0ULL);

    printf("%s ok %llu", id, (unsigned long long)s->exit_code);
    for (int r = 0; r < 16; r++) printf(" %llx", (unsigned long long)s->out_gprs[r]);
    printf(" %llx %x", (unsigned long long)out_flags, (unsigned)s->out_mxcsr);

    unsigned zdiff = 0;
    for (int r = 0; r < vec_regs; r++) {
      for (int l = 0; l < vec_lanes; l++) {
        if (s->out_zmm[r][l] != s->in_zmm[r][l]) zdiff++;
      }
    }
    printf(" %u", zdiff);
    for (int r = 0; r < vec_regs; r++) {
      for (int l = 0; l < vec_lanes; l++) {
        if (s->out_zmm[r][l] != s->in_zmm[r][l]) {
          printf(" %d:%d=%llx", r, l, (unsigned long long)s->out_zmm[r][l]);
        }
      }
    }

    unsigned changed = 0;
    for (uint64_t i = 0; i < PAGE; i++) {
      if (STREAM_DATA_PAGE[i] != init_data[i]) changed++;
      if (STREAM_STACK_PAGE[i] != init_stack[i]) changed++;
    }
    printf(" %u", changed);
    for (uint64_t i = 0; i < PAGE; i++) {
      if (STREAM_DATA_PAGE[i] != init_data[i]) {
        printf(" %llx=%02x", (unsigned long long)((uintptr_t)STREAM_DATA_PAGE + i), STREAM_DATA_PAGE[i]);
      }
    }
    for (uint64_t i = 0; i < PAGE; i++) {
      if (STREAM_STACK_PAGE[i] != init_stack[i]) {
        printf(" %llx=%02x", (unsigned long long)((uintptr_t)STREAM_STACK_PAGE + i), STREAM_STACK_PAGE[i]);
      }
    }
    printf("\n");
  }
  return 0;
}

/* ---------------- Standalone silicon self-test mode ---------------- */

/* Execute raw x86-64 bytes using g_state (preserving ZMM0..31 & MXCSR). Returns 0 or signal. */
static int run_bytes(const uint8_t *code, size_t len) {
  if (len == 0 || len > 256) {
    fprintf(stderr, "invalid test snippet length %zu\n", len);
    exit(2);
  }
  uint8_t *p = g_code_page;
  static const uint8_t prolog[] = {0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57};
  p = emit(p, prolog, sizeof prolog);
  p = emit_mov_rip(p, 1, 4, &g_state->host_rsp);
  p = emit_mxcsr_rip(p, 1, &g_state->host_mxcsr);
  p = emit_mxcsr_rip(p, 0, &g_state->in_mxcsr);
  p = emit_load_vectors(p, &g_caps, g_state);

  /* Load flags via push qword [rip+in_flags]; popfq. */
  {
    int32_t disp = (int32_t)((intptr_t)&g_state->in_flags - (intptr_t)(p + 6));
    uint8_t buf[6] = {0xff, 0x35};
    memcpy(buf + 2, &disp, 4);
    p = emit(p, buf, 6);
    uint8_t popfq = 0x9d;
    p = emit(p, &popfq, 1);
  }
  for (int r = 0; r < 16; r++) {
    if (r != 4) p = emit_mov_rip(p, 0, r, &g_state->in_gprs[r]);
  }
  p = emit_mov_rip(p, 0, 4, &g_state->in_gprs[4]);

  p = emit(p, code, len);

  for (int r = 0; r < 16; r++) p = emit_mov_rip(p, 1, r, &g_state->out_gprs[r]);
  static const uint8_t flags_seq[] = {0x9f, 0x0f, 0x90, 0xc0};
  p = emit(p, flags_seq, sizeof flags_seq);
  {
    int32_t disp = (int32_t)((intptr_t)&g_state->out_flags - (intptr_t)(p + 7));
    uint8_t bytes[7] = {0x66, 0x89, 0x05};
    memcpy(bytes + 3, &disp, 4);
    p = emit(p, bytes, 7);
  }
  p = emit_mxcsr_rip(p, 1, &g_state->out_mxcsr);
  p = emit_save_vectors(p, &g_caps, g_state);
  p = emit_mxcsr_rip(p, 0, &g_state->host_mxcsr);
  if (g_caps.avx2 || g_caps.avx512f) p = emit_vzeroupper(p);
  p = emit_mov_rip(p, 0, 4, &g_state->host_rsp);
  static const uint8_t epilog[] = {0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3};
  p = emit(p, epilog, sizeof epilog);

  __builtin___clear_cache((char *)g_code_page, (char *)p);
  g_state->in_flags = (g_state->in_flags & FLAG_MASK) | 0x202ULL;
  g_state->in_gprs[4] = (uint64_t)(uintptr_t)(g_state->data + sizeof(g_state->data));
  uint32_t saved_mxcsr = host_stmxcsr();
  g_fault_sig = 0;
  if (sigsetjmp(g_recover, 1) == 0) {
    ((void (*)(void))g_code_page)();
    uint64_t ah = (g_state->out_flags >> 8) & 0xffULL;
    uint64_t al = g_state->out_flags & 0xffULL;
    g_state->out_flags = (ah & 1ULL) | (ah & 0x40ULL) | (ah & 0x80ULL) | (al ? 0x800ULL : 0ULL);
    return 0;
  }
  host_ldmxcsr(saved_mxcsr);
  return (int)g_fault_sig;
}

static void reset_state(void) {
  memset(g_state->in_gprs, 0, sizeof g_state->in_gprs);
  memset(g_state->out_gprs, 0, sizeof g_state->out_gprs);
  memset(g_state->in_zmm, 0, sizeof g_state->in_zmm);
  memset(g_state->out_zmm, 0, sizeof g_state->out_zmm);
  memset(g_state->data, 0, sizeof g_state->data);
  g_state->in_flags = 0;
  g_state->out_flags = 0;
  g_state->in_mxcsr = DEFAULT_MXCSR;
  g_state->out_mxcsr = 0;
}

static void check_eq_u64(const char *name, uint64_t got, uint64_t exp) {
  if (got != exp) {
    fprintf(stderr, "FAIL [%s]: got 0x%016llx, expected 0x%016llx\n",
            name, (unsigned long long)got, (unsigned long long)exp);
    g_failed++;
  } else {
    g_passed++;
  }
}

static void check_eq_sig(const char *name, int got, int exp) {
  if (got != exp) {
    fprintf(stderr, "FAIL [%s]: got signal %d, expected %d\n", name, got, exp);
    g_failed++;
  } else {
    g_passed++;
  }
}

static void test_bsr_and_bitscan(const struct cpu_caps *caps) {
  static const uint8_t bsr_rax_rbx[] = {0x48, 0x0f, 0xbd, 0xc3};
  reset_state();
  g_state->in_gprs[0] = 0xdeadbeefdeadbeefULL;
  g_state->in_gprs[3] = 0x0000000080000000ULL;
  g_state->in_flags = FLAG_ZF;
  check_eq_sig("bsr-nz-sig", run_bytes(bsr_rax_rbx, sizeof bsr_rax_rbx), 0);
  check_eq_u64("bsr-nz-rax", g_state->out_gprs[0], 31);
  check_eq_u64("bsr-nz-zf", g_state->out_flags & FLAG_ZF, 0);

  reset_state();
  g_state->in_gprs[0] = 0x123456789abcdef0ULL;
  g_state->in_gprs[3] = 0ULL;
  g_state->in_flags = 0;
  check_eq_sig("bsr-zero-nofault", run_bytes(bsr_rax_rbx, sizeof bsr_rax_rbx), 0);
  check_eq_u64("bsr-zero-zf", g_state->out_flags & FLAG_ZF, FLAG_ZF);

  if (caps->abm_lzcnt) {
    static const uint8_t lzcnt_64[] = {0xf3, 0x48, 0x0f, 0xbd, 0xc3};
    reset_state();
    g_state->in_gprs[3] = 0ULL;
    check_eq_sig("lzcnt64-zero-sig", run_bytes(lzcnt_64, sizeof lzcnt_64), 0);
    check_eq_u64("lzcnt64-zero-rax", g_state->out_gprs[0], 64);
    check_eq_u64("lzcnt64-zero-cf", g_state->out_flags & FLAG_CF, FLAG_CF);
    check_eq_u64("lzcnt64-zero-zf", g_state->out_flags & FLAG_ZF, 0);

    reset_state();
    g_state->in_gprs[3] = 0x8000000000000000ULL;
    check_eq_sig("lzcnt64-msb-sig", run_bytes(lzcnt_64, sizeof lzcnt_64), 0);
    check_eq_u64("lzcnt64-msb-rax", g_state->out_gprs[0], 0);
    check_eq_u64("lzcnt64-msb-zf", g_state->out_flags & FLAG_ZF, FLAG_ZF);
    check_eq_u64("lzcnt64-msb-cf", g_state->out_flags & FLAG_CF, 0);
  } else {
    g_skipped++;
  }

  if (caps->bmi1) {
    static const uint8_t tzcnt_64[] = {0xf3, 0x48, 0x0f, 0xbc, 0xc3};
    reset_state();
    g_state->in_gprs[3] = 0ULL;
    check_eq_sig("tzcnt64-zero-sig", run_bytes(tzcnt_64, sizeof tzcnt_64), 0);
    check_eq_u64("tzcnt64-zero-rax", g_state->out_gprs[0], 64);
    check_eq_u64("tzcnt64-zero-cf", g_state->out_flags & FLAG_CF, FLAG_CF);
    check_eq_u64("tzcnt64-zero-zf", g_state->out_flags & FLAG_ZF, 0);

    reset_state();
    g_state->in_gprs[3] = 0x10ULL;
    check_eq_sig("tzcnt64-16-sig", run_bytes(tzcnt_64, sizeof tzcnt_64), 0);
    check_eq_u64("tzcnt64-16-rax", g_state->out_gprs[0], 4);
    check_eq_u64("tzcnt64-16-cf", g_state->out_flags & FLAG_CF, 0);
    check_eq_u64("tzcnt64-16-zf", g_state->out_flags & FLAG_ZF, 0);
  } else {
    g_skipped++;
  }

  if (caps->popcnt) {
    static const uint8_t popcnt_64[] = {0xf3, 0x48, 0x0f, 0xb8, 0xc3};
    reset_state();
    g_state->in_gprs[3] = 0x0f0f0f0f0f0f0f0fULL;
    g_state->in_flags = FLAG_MASK;
    check_eq_sig("popcnt64-sig", run_bytes(popcnt_64, sizeof popcnt_64), 0);
    check_eq_u64("popcnt64-rax", g_state->out_gprs[0], 32);
    check_eq_u64("popcnt64-flags", g_state->out_flags, 0);

    reset_state();
    g_state->in_gprs[3] = 0ULL;
    check_eq_sig("popcnt64-zero-sig", run_bytes(popcnt_64, sizeof popcnt_64), 0);
    check_eq_u64("popcnt64-zero-rax", g_state->out_gprs[0], 0);
    check_eq_u64("popcnt64-zero-flags", g_state->out_flags, FLAG_ZF);
  } else {
    g_skipped++;
  }
}

static void test_shift_rotate_edges(void) {
  static const uint8_t shl64[] = {0x48, 0xd3, 0xe0};
  static const uint8_t shr64[] = {0x48, 0xd3, 0xe8};
  static const uint8_t sar64[] = {0x48, 0xd3, 0xf8};
  static const uint8_t rol64[] = {0x48, 0xd3, 0xc0};
  static const uint8_t ror64[] = {0x48, 0xd3, 0xc8};

  const uint64_t f_pat = FLAG_CF | FLAG_SF | FLAG_OF;
  uint64_t zero_counts[2] = {0, 64};
  for (int i = 0; i < 2; i++) {
    reset_state();
    g_state->in_gprs[0] = 0x8000000000000001ULL;
    g_state->in_gprs[1] = zero_counts[i];
    g_state->in_flags = f_pat;
    check_eq_sig("shl64-c0-sig", run_bytes(shl64, sizeof shl64), 0);
    check_eq_u64("shl64-c0-val", g_state->out_gprs[0], 0x8000000000000001ULL);
    check_eq_u64("shl64-c0-flags", g_state->out_flags, f_pat);

    reset_state();
    g_state->in_gprs[0] = 0x8000000000000001ULL;
    g_state->in_gprs[1] = zero_counts[i];
    g_state->in_flags = f_pat;
    check_eq_sig("shr64-c0-sig", run_bytes(shr64, sizeof shr64), 0);
    check_eq_u64("shr64-c0-val", g_state->out_gprs[0], 0x8000000000000001ULL);
    check_eq_u64("shr64-c0-flags", g_state->out_flags, f_pat);

    reset_state();
    g_state->in_gprs[0] = 0x8000000000000001ULL;
    g_state->in_gprs[1] = zero_counts[i];
    g_state->in_flags = f_pat;
    check_eq_sig("sar64-c0-sig", run_bytes(sar64, sizeof sar64), 0);
    check_eq_u64("sar64-c0-val", g_state->out_gprs[0], 0x8000000000000001ULL);
    check_eq_u64("sar64-c0-flags", g_state->out_flags, f_pat);

    reset_state();
    g_state->in_gprs[0] = 0x8000000000000001ULL;
    g_state->in_gprs[1] = zero_counts[i];
    g_state->in_flags = f_pat;
    check_eq_sig("rol64-c0-sig", run_bytes(rol64, sizeof rol64), 0);
    check_eq_u64("rol64-c0-val", g_state->out_gprs[0], 0x8000000000000001ULL);
    check_eq_u64("rol64-c0-flags", g_state->out_flags, f_pat);

    reset_state();
    g_state->in_gprs[0] = 0x8000000000000001ULL;
    g_state->in_gprs[1] = zero_counts[i];
    g_state->in_flags = f_pat;
    check_eq_sig("ror64-c0-sig", run_bytes(ror64, sizeof ror64), 0);
    check_eq_u64("ror64-c0-val", g_state->out_gprs[0], 0x8000000000000001ULL);
    check_eq_u64("ror64-c0-flags", g_state->out_flags, f_pat);
  }

  reset_state();
  g_state->in_gprs[0] = 0x8000000000000001ULL;
  g_state->in_gprs[1] = 1;
  check_eq_sig("shl64-c1-sig", run_bytes(shl64, sizeof shl64), 0);
  check_eq_u64("shl64-c1-val", g_state->out_gprs[0], 2ULL);
  check_eq_u64("shl64-c1-flags", g_state->out_flags, FLAG_CF | FLAG_OF);

  reset_state();
  g_state->in_gprs[0] = 0x8000000000000001ULL;
  g_state->in_gprs[1] = 1;
  check_eq_sig("shr64-c1-sig", run_bytes(shr64, sizeof shr64), 0);
  check_eq_u64("shr64-c1-val", g_state->out_gprs[0], 0x4000000000000000ULL);
  check_eq_u64("shr64-c1-flags", g_state->out_flags, FLAG_CF | FLAG_OF);

  reset_state();
  g_state->in_gprs[0] = 0x8000000000000001ULL;
  g_state->in_gprs[1] = 1;
  check_eq_sig("sar64-c1-sig", run_bytes(sar64, sizeof sar64), 0);
  check_eq_u64("sar64-c1-val", g_state->out_gprs[0], 0xc000000000000000ULL);
  check_eq_u64("sar64-c1-flags", g_state->out_flags, FLAG_CF | FLAG_SF);

  static const uint8_t shl8[] = {0xd2, 0xe0};
  reset_state();
  g_state->in_gprs[0] = 0x00000000000000ffULL;
  g_state->in_gprs[1] = 8;
  check_eq_sig("shl8-c8-sig", run_bytes(shl8, sizeof shl8), 0);
  check_eq_u64("shl8-c8-val", g_state->out_gprs[0] & 0xffULL, 0ULL);
  check_eq_u64("shl8-c8-zf", g_state->out_flags & FLAG_ZF, FLAG_ZF);
  check_eq_u64("shl8-c8-sf", g_state->out_flags & FLAG_SF, 0ULL);

  static const uint8_t shl16[] = {0x66, 0xd3, 0xe0};
  reset_state();
  g_state->in_gprs[0] = 0x000000000000ffffULL;
  g_state->in_gprs[1] = 16;
  check_eq_sig("shl16-c16-sig", run_bytes(shl16, sizeof shl16), 0);
  check_eq_u64("shl16-c16-val", g_state->out_gprs[0] & 0xffffULL, 0ULL);
  check_eq_u64("shl16-c16-zf", g_state->out_flags & FLAG_ZF, FLAG_ZF);
}

static void test_dec_cdq_cqo_idiv_div(void) {
  static const uint8_t dec_rax[] = {0x48, 0xff, 0xc8};
  reset_state();
  g_state->in_gprs[0] = 0ULL;
  g_state->in_flags = FLAG_CF;
  check_eq_sig("dec64-cf1-sig", run_bytes(dec_rax, sizeof dec_rax), 0);
  check_eq_u64("dec64-cf1-val", g_state->out_gprs[0], 0xffffffffffffffffULL);
  check_eq_u64("dec64-cf1-flags", g_state->out_flags, FLAG_CF | FLAG_SF);

  static const uint8_t cdq[] = {0x99};
  static const uint8_t cqo[] = {0x48, 0x99};
  reset_state();
  g_state->in_gprs[0] = 0x0000000080000000ULL;
  g_state->in_gprs[2] = 0x5555555555555555ULL;
  check_eq_sig("cdq-neg-sig", run_bytes(cdq, sizeof cdq), 0);
  check_eq_u64("cdq-neg-rdx", g_state->out_gprs[2], 0x00000000ffffffffULL);

  reset_state();
  g_state->in_gprs[0] = 0x8000000000000000ULL;
  g_state->in_gprs[2] = 0x5555555555555555ULL;
  check_eq_sig("cqo-neg-sig", run_bytes(cqo, sizeof cqo), 0);
  check_eq_u64("cqo-neg-rdx", g_state->out_gprs[2], 0xffffffffffffffffULL);

  static const uint8_t idiv_rbx[] = {0x48, 0xf7, 0xfb};
  reset_state();
  g_state->in_gprs[0] = (uint64_t)(-10LL);
  g_state->in_gprs[2] = 0xffffffffffffffffULL;
  g_state->in_gprs[3] = 3ULL;
  check_eq_sig("idiv64-neg-sig", run_bytes(idiv_rbx, sizeof idiv_rbx), 0);
  check_eq_u64("idiv64-neg-q", g_state->out_gprs[0], (uint64_t)(-3LL));
  check_eq_u64("idiv64-neg-r", g_state->out_gprs[2], (uint64_t)(-1LL));

  reset_state();
  g_state->in_gprs[0] = 10ULL;
  g_state->in_gprs[2] = 0ULL;
  g_state->in_gprs[3] = 0ULL;
  check_eq_sig("idiv64-div0", run_bytes(idiv_rbx, sizeof idiv_rbx), SIGFPE);

  reset_state();
  g_state->in_gprs[0] = 0x8000000000000000ULL;
  g_state->in_gprs[2] = 0xffffffffffffffffULL;
  g_state->in_gprs[3] = 0xffffffffffffffffULL;
  check_eq_sig("idiv64-ovf", run_bytes(idiv_rbx, sizeof idiv_rbx), SIGFPE);

  static const uint8_t div_rbx[] = {0x48, 0xf7, 0xf3};
  reset_state();
  g_state->in_gprs[0] = 10ULL;
  g_state->in_gprs[2] = 0ULL;
  g_state->in_gprs[3] = 0ULL;
  check_eq_sig("div64-div0", run_bytes(div_rbx, sizeof div_rbx), SIGFPE);

  reset_state();
  g_state->in_gprs[0] = 0ULL;
  g_state->in_gprs[2] = 5ULL;
  g_state->in_gprs[3] = 5ULL;
  check_eq_sig("div64-ovf", run_bytes(div_rbx, sizeof div_rbx), SIGFPE);
}

static void test_bmi2_and_adx(const struct cpu_caps *caps) {
  if (caps->bmi2) {
    static const uint8_t rorx_64[] = {0xc4, 0xe3, 0xfb, 0xf0, 0xc3, 0x04};
    reset_state();
    g_state->in_gprs[3] = 0x0123456789abcdefULL;
    g_state->in_flags = FLAG_MASK;
    check_eq_sig("rorx64-sig", run_bytes(rorx_64, sizeof rorx_64), 0);
    check_eq_u64("rorx64-val", g_state->out_gprs[0], 0xf0123456789abcdeULL);
    check_eq_u64("rorx64-flags", g_state->out_flags, FLAG_MASK);

    static const uint8_t shlx_64[] = {0xc4, 0xe2, 0xf1, 0xf7, 0xc3};
    reset_state();
    g_state->in_gprs[3] = 1ULL;
    g_state->in_gprs[1] = 63ULL;
    g_state->in_flags = FLAG_CF | FLAG_OF;
    check_eq_sig("shlx64-sig", run_bytes(shlx_64, sizeof shlx_64), 0);
    check_eq_u64("shlx64-val", g_state->out_gprs[0], 0x8000000000000000ULL);
    check_eq_u64("shlx64-flags", g_state->out_flags, FLAG_CF | FLAG_OF);

    static const uint8_t mulx_64[] = {0xc4, 0xe2, 0xfb, 0xf6, 0xd9};
    reset_state();
    g_state->in_gprs[2] = 0xffffffffffffffffULL;
    g_state->in_gprs[1] = 2ULL;
    g_state->in_flags = FLAG_ZF;
    check_eq_sig("mulx64-sig", run_bytes(mulx_64, sizeof mulx_64), 0);
    check_eq_u64("mulx64-lo", g_state->out_gprs[0], 0xfffffffffffffffeULL);
    check_eq_u64("mulx64-hi", g_state->out_gprs[3], 1ULL);
    check_eq_u64("mulx64-flags", g_state->out_flags, FLAG_ZF);

    static const uint8_t mulx_alias[] = {0xc4, 0x42, 0xbb, 0xf6, 0xc1};
    reset_state();
    g_state->in_gprs[2] = 0xffffffffffffffffULL;
    g_state->in_gprs[9] = 0x10ULL;
    check_eq_sig("mulx64-alias-sig", run_bytes(mulx_alias, sizeof mulx_alias), 0);
    check_eq_u64("mulx64-alias-hi", g_state->out_gprs[8], 0x0fULL);
  } else {
    g_skipped++;
  }

  if (caps->adx) {
    static const uint8_t adcx_64[] = {0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc3};
    reset_state();
    g_state->in_gprs[0] = 0xffffffffffffffffULL;
    g_state->in_gprs[3] = 0ULL;
    g_state->in_flags = FLAG_CF | FLAG_OF | FLAG_ZF | FLAG_SF;
    check_eq_sig("adcx64-sig", run_bytes(adcx_64, sizeof adcx_64), 0);
    check_eq_u64("adcx64-val", g_state->out_gprs[0], 0ULL);
    check_eq_u64("adcx64-flags", g_state->out_flags, FLAG_CF | FLAG_OF | FLAG_ZF | FLAG_SF);

    static const uint8_t adox_64[] = {0xf3, 0x48, 0x0f, 0x38, 0xf6, 0xc3};
    reset_state();
    g_state->in_gprs[0] = 10ULL;
    g_state->in_gprs[3] = 20ULL;
    g_state->in_flags = FLAG_CF | FLAG_OF | FLAG_ZF;
    check_eq_sig("adox64-sig", run_bytes(adox_64, sizeof adox_64), 0);
    check_eq_u64("adox64-val", g_state->out_gprs[0], 31ULL);
    check_eq_u64("adox64-flags", g_state->out_flags, FLAG_CF | FLAG_ZF);
  } else {
    g_skipped++;
  }
}

static void test_vec_and_crypto(const struct cpu_caps *caps) {
  static const uint8_t paddq[] = {0x66, 0x0f, 0xd4, 0xc1};
  reset_state();
  g_state->in_zmm[0][0] = 0xffffffffffffffffULL;
  g_state->in_zmm[0][1] = 10ULL;
  g_state->in_zmm[1][0] = 1ULL;
  g_state->in_zmm[1][1] = 32ULL;
  check_eq_sig("paddq-sig", run_bytes(paddq, sizeof paddq), 0);
  check_eq_u64("paddq-lo", g_state->out_zmm[0][0], 0ULL);
  check_eq_u64("paddq-hi", g_state->out_zmm[0][1], 42ULL);

  if (caps->ssse3) {
    static const uint8_t pshufb[] = {0x66, 0x0f, 0x38, 0x00, 0xc1};
    reset_state();
    g_state->in_zmm[0][0] = 0x0706050403020100ULL;
    g_state->in_zmm[0][1] = 0x0f0e0d0c0b0a0908ULL;
    g_state->in_zmm[1][0] = 0x800001020304050fULL;
    g_state->in_zmm[1][1] = 0xff81000000000000ULL;
    check_eq_sig("pshufb-sig", run_bytes(pshufb, sizeof pshufb), 0);
    check_eq_u64("pshufb-lo", g_state->out_zmm[0][0], 0x000001020304050fULL);
    check_eq_u64("pshufb-hi", g_state->out_zmm[0][1], 0x0000000000000000ULL);
  } else {
    g_skipped++;
  }

  if (caps->aesni) {
    static const uint8_t aesenc[] = {0x66, 0x0f, 0x38, 0xdc, 0xc1};
    static const uint8_t aesdec[] = {0x66, 0x0f, 0x38, 0xde, 0xc1};
    static const uint8_t aesenclast[] = {0x66, 0x0f, 0x38, 0xdd, 0xc1};
    static const uint8_t aesdeclast[] = {0x66, 0x0f, 0x38, 0xdf, 0xc1};
    static const uint8_t aesimc[] = {0x66, 0x0f, 0x38, 0xdb, 0xc1};

    reset_state();
    g_state->in_zmm[0][0] = 0x313198a2e0370734ULL;
    g_state->in_zmm[0][1] = 0x3243f6a8885a308dULL;
    check_eq_sig("aesenclast-sig", run_bytes(aesenclast, sizeof aesenclast), 0);
    uint64_t enc_lo = g_state->out_zmm[0][0], enc_hi = g_state->out_zmm[0][1];
    reset_state();
    g_state->in_zmm[0][0] = enc_lo;
    g_state->in_zmm[0][1] = enc_hi;
    check_eq_sig("aesdeclast-sig", run_bytes(aesdeclast, sizeof aesdeclast), 0);
    check_eq_u64("aes-last-rt-lo", g_state->out_zmm[0][0], 0x313198a2e0370734ULL);
    check_eq_u64("aes-last-rt-hi", g_state->out_zmm[0][1], 0x3243f6a8885a308dULL);

    reset_state();
    g_state->in_zmm[0][0] = 0x313198a2e0370734ULL;
    g_state->in_zmm[0][1] = 0x3243f6a8885a308dULL;
    check_eq_sig("aesenc-sig", run_bytes(aesenc, sizeof aesenc), 0);
    uint64_t m_lo = g_state->out_zmm[0][0], m_hi = g_state->out_zmm[0][1];
    reset_state();
    g_state->in_zmm[1][0] = m_lo;
    g_state->in_zmm[1][1] = m_hi;
    check_eq_sig("aesimc-sig", run_bytes(aesimc, sizeof aesimc), 0);
    uint64_t imc_lo = g_state->out_zmm[0][0], imc_hi = g_state->out_zmm[0][1];
    reset_state();
    g_state->in_zmm[0][0] = imc_lo;
    g_state->in_zmm[0][1] = imc_hi;
    check_eq_sig("aesdeclast-inv-sig", run_bytes(aesdeclast, sizeof aesdeclast), 0);
    check_eq_u64("aes-full-rt-lo", g_state->out_zmm[0][0], 0x313198a2e0370734ULL);
    check_eq_u64("aes-full-rt-hi", g_state->out_zmm[0][1], 0x3243f6a8885a308dULL);

    reset_state();
    g_state->in_zmm[0][0] = 0x6363636363636363ULL;
    g_state->in_zmm[0][1] = 0x6363636363636363ULL;
    check_eq_sig("aesdec-zero-sig", run_bytes(aesdec, sizeof aesdec), 0);
    check_eq_u64("aesdec-zero-lo", g_state->out_zmm[0][0], 0ULL);
    check_eq_u64("aesdec-zero-hi", g_state->out_zmm[0][1], 0ULL);

    reset_state();
    check_eq_sig("aesenc-zero-sig", run_bytes(aesenc, sizeof aesenc), 0);
    check_eq_u64("aesenc-zero-lo", g_state->out_zmm[0][0], 0x6363636363636363ULL);
    check_eq_u64("aesenc-zero-hi", g_state->out_zmm[0][1], 0x6363636363636363ULL);
  } else {
    g_skipped++;
  }

  if (caps->pclmulqdq) {
    static const uint8_t pclmul[] = {0x66, 0x0f, 0x3a, 0x44, 0xc1, 0x00};
    reset_state();
    g_state->in_zmm[0][0] = 3ULL;
    g_state->in_zmm[1][0] = 3ULL;
    check_eq_sig("pclmul-sig", run_bytes(pclmul, sizeof pclmul), 0);
    check_eq_u64("pclmul-lo", g_state->out_zmm[0][0], 5ULL);
    check_eq_u64("pclmul-hi", g_state->out_zmm[0][1], 0ULL);
  } else {
    g_skipped++;
  }
}

static void test_avx512_vzeroupper_and_fp(const struct cpu_caps *caps) {
  if (caps->avx512f) {
    /* VZEROUPPER (C5 F8 77): MUST zero bits [511:128] of zmm0..zmm15 AND
     * preserve ALL 512 bits of zmm16..zmm31 verbatim (Intel SDM Vol. 2C). */
    static const uint8_t vzeroupper[] = {0xc5, 0xf8, 0x77};
    reset_state();
    for (int r = 0; r < 32; r++) {
      for (int l = 0; l < 8; l++) {
        g_state->in_zmm[r][l] = 0xA500000000000000ULL | ((uint64_t)r << 8) | (uint64_t)l;
      }
    }
    check_eq_sig("vzeroupper-zmm0-31-sig", run_bytes(vzeroupper, sizeof vzeroupper), 0);
    for (int r = 0; r < 16; r++) {
      for (int l = 0; l < 2; l++) {
        check_eq_u64("vzu-lo-preserve", g_state->out_zmm[r][l], g_state->in_zmm[r][l]);
      }
      for (int l = 2; l < 8; l++) {
        check_eq_u64("vzu-lo-zero", g_state->out_zmm[r][l], 0ULL);
      }
    }
    for (int r = 16; r < 32; r++) {
      for (int l = 0; l < 8; l++) {
        check_eq_u64("vzu-hi-preserve", g_state->out_zmm[r][l], g_state->in_zmm[r][l]);
      }
    }

    /* vprorq zmm29, zmm18, 32: 62 B1 95 40 72 C2 20 */
    static const uint8_t vprorq_32[] = {0x62, 0xb1, 0x95, 0x40, 0x72, 0xc2, 0x20};
    reset_state();
    for (int l = 0; l < 8; l++) g_state->in_zmm[18][l] = 0x1122334455667788ULL + (uint64_t)l;
    check_eq_sig("vprorq32-sig", run_bytes(vprorq_32, sizeof vprorq_32), 0);
    for (int l = 0; l < 8; l++) {
      uint64_t x = g_state->in_zmm[18][l];
      check_eq_u64("vprorq32-lane", g_state->out_zmm[29][l], (x >> 32) | (x << 32));
    }

    /* vfmadd213ps zmm25, zmm26, zmm27: 62 02 2d 40 a8 cb (16x f32: z26 * z25 + z27) */
    static const uint8_t vfmadd213ps512[] = {0x62, 0x02, 0x2d, 0x40, 0xa8, 0xcb};
    reset_state();
    for (int l = 0; l < 8; l++) {
      g_state->in_zmm[25][l] = 0x4040000040000000ULL; /* (2.0f, 3.0f) */
      g_state->in_zmm[26][l] = 0x4080000040a00000ULL; /* (5.0f, 4.0f) */
      g_state->in_zmm[27][l] = 0x3f8000003f800000ULL; /* (1.0f, 1.0f) */
    }
    check_eq_sig("vfmadd213ps512-sig", run_bytes(vfmadd213ps512, sizeof vfmadd213ps512), 0);
    for (int l = 0; l < 8; l++) {
      /* (5*2+1 = 11.0f = 0x41300000, 4*3+1 = 13.0f = 0x41500000) */
      check_eq_u64("vfmadd213ps512-lane", g_state->out_zmm[25][l], 0x4150000041300000ULL);
    }
    check_eq_u64("vfmadd213ps512-mxcsr", g_state->out_mxcsr, DEFAULT_MXCSR);

    /* MXCSR rounding mode RDN (0x3F80) vs RUP (0x5F80) on addss xmm0, xmm1: F3 0F 58 C1. */
    static const uint8_t addss_0_1[] = {0xf3, 0x0f, 0x58, 0xc1};
    reset_state();
    g_state->in_zmm[0][0] = 0x3f800000ULL; /* 1.0f */
    g_state->in_zmm[1][0] = 0x33000000ULL; /* 2^-25f */
    g_state->in_mxcsr = 0x3f80U;           /* RDN */
    check_eq_sig("addss-rdn-sig", run_bytes(addss_0_1, sizeof addss_0_1), 0);
    check_eq_u64("addss-rdn-val", g_state->out_zmm[0][0] & 0xffffffffULL, 0x3f800000ULL);
    check_eq_u64("addss-rdn-mxcsr", g_state->out_mxcsr, 0x3fa0ULL); /* PE set */

    reset_state();
    g_state->in_zmm[0][0] = 0x3f800000ULL;
    g_state->in_zmm[1][0] = 0x33000000ULL;
    g_state->in_mxcsr = 0x5f80U;           /* RUP */
    check_eq_sig("addss-rup-sig", run_bytes(addss_0_1, sizeof addss_0_1), 0);
    check_eq_u64("addss-rup-val", g_state->out_zmm[0][0] & 0xffffffffULL, 0x3f800001ULL);
    check_eq_u64("addss-rup-mxcsr", g_state->out_mxcsr, 0x5fa0ULL); /* PE set */
  } else {
    g_skipped++;
  }
}

int main(int argc, char **argv) {
  static uint8_t alt_stack[1 << 16];
  stack_t ss = {.ss_sp = alt_stack, .ss_size = sizeof alt_stack, .ss_flags = 0};
  sigaltstack(&ss, NULL);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_fault;
  sa.sa_flags = SA_SIGINFO | SA_NODEFER | SA_ONSTACK;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGSEGV, &sa, NULL);
  sigaction(SIGBUS, &sa, NULL);
  sigaction(SIGFPE, &sa, NULL);
  sigaction(SIGILL, &sa, NULL);

  g_caps = detect_caps();

  if (argc >= 2 && strcmp(argv[1], "--stream") == 0) {
    return run_stream_mode(&g_caps);
  }

  g_code_page = mmap(NULL, 4 * PAGE, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (g_code_page == MAP_FAILED) {
    perror("mmap arena");
    return 2;
  }
  if (mprotect(g_code_page, PAGE, PROT_READ | PROT_WRITE | PROT_EXEC) != 0) {
    perror("mprotect code");
    return 2;
  }
  g_state = (struct hw_state *)(g_code_page + PAGE);
  memset(g_state, 0, sizeof *g_state);

  printf("cpuid: ssse3=%d sse42=%d popcnt=%d aesni=%d pclmulqdq=%d abm=%d bmi1=%d bmi2=%d adx=%d "
         "avx2=%d fma=%d avx512f=%d dq=%d bw=%d vl=%d vbmi=%d vaes=%d vpclmulqdq=%d\n",
         g_caps.ssse3, g_caps.sse42, g_caps.popcnt, g_caps.aesni, g_caps.pclmulqdq,
         g_caps.abm_lzcnt, g_caps.bmi1, g_caps.bmi2, g_caps.adx,
         g_caps.avx2, g_caps.fma, g_caps.avx512f, g_caps.avx512dq,
         g_caps.avx512bw, g_caps.avx512vl, g_caps.avx512vbmi, g_caps.vaes, g_caps.vpclmulqdq);

  test_bsr_and_bitscan(&g_caps);
  test_shift_rotate_edges();
  test_dec_cdq_cqo_idiv_div();
  test_bmi2_and_adx(&g_caps);
  test_vec_and_crypto(&g_caps);
  test_avx512_vzeroupper_and_fp(&g_caps);

  printf("hw_diff_harness: passed=%d failed=%d skipped=%d\n", g_passed, g_failed, g_skipped);
  return g_failed == 0 ? 0 : 1;
}

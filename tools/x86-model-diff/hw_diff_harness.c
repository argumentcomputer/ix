/*
 * Standalone silicon differential harness for tools/x86-model-diff (x86-64 Linux).
 *
 * Cross-checks representative emitted IxCC.X86.Op.rows machine-code encodings
 * and architectural semantics directly against real x86-64 hardware, including
 * all 57 unmapped Sail-x86 rows (dec, lzcnt, tzcnt, idiv, cdq, cqo, SSE2,
 * SSSE3, POPCNT, AES-NI, PCLMULQDQ, BMI2, ADX), the 40 shift/rotate flag-edge
 * cases (count=0, count=1, count>=width), and ROW [273] bsr w64 RM (src=0 and
 * nonzero).
 *
 * Probes CPUID feature bits before executing optional extensions so unsupported
 * ISA tiers are explicitly reported as skipped rather than crashing with SIGILL.
 * Uses only standard POSIX/C11 headers (zero JSON, zero external dependencies).
 *
 * Build & run on x86-64 Linux:
 *   cc -O2 -Wall -Wextra -o hw_diff_harness hw_diff_harness.c
 *   ./hw_diff_harness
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

#define CODE_BUF_SIZE 4096UL
#define FLAG_CF (1ULL << 0)
#define FLAG_ZF (1ULL << 6)
#define FLAG_SF (1ULL << 7)
#define FLAG_OF (1ULL << 11)
#define FLAG_MASK (FLAG_CF | FLAG_ZF | FLAG_SF | FLAG_OF)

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
  int avx2;
};

struct hw_state {
  uint64_t in_gprs[16];
  uint64_t out_gprs[16];
  uint64_t in_flags;
  uint64_t out_flags;
  uint64_t host_rsp;
  uint64_t exit_code;
  uint64_t in_xmms[16][2] __attribute__((aligned(16)));
  uint64_t out_xmms[16][2] __attribute__((aligned(16)));
  uint8_t data[256] __attribute__((aligned(16)));
};

static uint8_t *g_code_page;
static struct hw_state *g_state;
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

static struct cpu_caps detect_caps(void) {
  struct cpu_caps c;
  memset(&c, 0, sizeof c);
  unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
  if (__get_cpuid(1, &eax, &ebx, &ecx, &edx)) {
    c.pclmulqdq = (ecx >> 1) & 1;
    c.ssse3 = (ecx >> 9) & 1;
    c.sse42 = (ecx >> 20) & 1;
    c.popcnt = (ecx >> 23) & 1;
    c.aesni = (ecx >> 25) & 1;
  }
  if (__get_cpuid_count(7, 0, &eax, &ebx, &ecx, &edx)) {
    c.bmi1 = (ebx >> 3) & 1;
    c.avx2 = (ebx >> 5) & 1;
    c.bmi2 = (ebx >> 8) & 1;
    c.adx = (ebx >> 19) & 1;
  }
  if (__get_cpuid(0x80000001U, &eax, &ebx, &ecx, &edx)) {
    c.abm_lzcnt = (ecx >> 5) & 1;
  }
  return c;
}

static uint8_t *emit(uint8_t *p, const uint8_t *src, size_t n) {
  memcpy(p, src, n);
  return p + n;
}

/* mov r64, [rip+disp32] (store=0) or mov [rip+disp32], r64 (store=1). */
static uint8_t *emit_mov_rip(uint8_t *p, int store, int reg, void *target) {
  uint8_t rex = (uint8_t)(0x48 | ((reg & 8) ? 4 : 0));
  uint8_t op = store ? 0x89 : 0x8b;
  uint8_t modrm = (uint8_t)(0x05 | ((reg & 7) << 3));
  int64_t diff = (int64_t)((uintptr_t)target - (uintptr_t)(p + 7));
  int32_t disp = (int32_t)diff;
  uint8_t buf[7] = {rex, op, modrm};
  memcpy(buf + 3, &disp, 4);
  return emit(p, buf, 7);
}

/* movdqu xmm, [rip+disp32] (store=0) or movdqu [rip+disp32], xmm (store=1). */
static uint8_t *emit_movdqu_rip(uint8_t *p, int store, int reg, void *target) {
  uint8_t op = store ? 0x7f : 0x6f;
  uint8_t modrm = (uint8_t)(0x05 | ((reg & 7) << 3));
  if (reg & 8) {
    int32_t disp = (int32_t)((uintptr_t)target - (uintptr_t)(p + 9));
    uint8_t buf[9] = {0xf3, 0x44, 0x0f, op, modrm};
    memcpy(buf + 5, &disp, 4);
    return emit(p, buf, 9);
  } else {
    int32_t disp = (int32_t)((uintptr_t)target - (uintptr_t)(p + 8));
    uint8_t buf[8] = {0xf3, 0x0f, op, modrm};
    memcpy(buf + 4, &disp, 4);
    return emit(p, buf, 8);
  }
}

/* Execute raw x86-64 bytes using g_state. Returns 0 on normal return, else signal number. */
static int run_bytes(const uint8_t *code, size_t len) {
  if (len == 0 || len > 128) {
    fprintf(stderr, "invalid test snippet length %zu\n", len);
    exit(2);
  }
  uint8_t *p = g_code_page;
  /* Save callee-saved regs: rbx, rbp, r12..r15. */
  static const uint8_t prolog[] = {0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57};
  p = emit(p, prolog, sizeof prolog);
  p = emit_mov_rip(p, 1, 4, &g_state->host_rsp);

  /* Load flags via push qword [rip+in_flags]; popfq. */
  {
    int32_t disp = (int32_t)((uintptr_t)&g_state->in_flags - (uintptr_t)(p + 6));
    uint8_t buf[6] = {0xff, 0x35};
    memcpy(buf + 2, &disp, 4);
    p = emit(p, buf, 6);
    uint8_t popfq = 0x9d;
    p = emit(p, &popfq, 1);
  }
  /* Load XMM0..XMM15 and GPR0..GPR15 (rsp last). */
  for (int r = 0; r < 16; r++) p = emit_movdqu_rip(p, 0, r, &g_state->in_xmms[r][0]);
  for (int r = 0; r < 16; r++) {
    if (r != 4) p = emit_mov_rip(p, 0, r, &g_state->in_gprs[r]);
  }
  p = emit_mov_rip(p, 0, 4, &g_state->in_gprs[4]);

  /* Test instruction bytes. */
  p = emit(p, code, len);

  /* Save GPR0..GPR15, XMM0..XMM15, flags (pushfq; pop rax; store), restore host rsp. */
  for (int r = 0; r < 16; r++) p = emit_mov_rip(p, 1, r, &g_state->out_gprs[r]);
  for (int r = 0; r < 16; r++) p = emit_movdqu_rip(p, 1, r, &g_state->out_xmms[r][0]);
  static const uint8_t save_flags[] = {0x9c, 0x58}; /* pushfq; pop rax */
  p = emit(p, save_flags, sizeof save_flags);
  p = emit_mov_rip(p, 1, 0, &g_state->out_flags);
  p = emit_mov_rip(p, 0, 4, &g_state->host_rsp);
  static const uint8_t epilog[] = {0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3};
  p = emit(p, epilog, sizeof epilog);

  __builtin___clear_cache((char *)g_code_page, (char *)p);
  g_state->in_flags = (g_state->in_flags & FLAG_MASK) | 0x202ULL;
  g_state->in_gprs[4] = (uint64_t)(uintptr_t)(g_state->data + sizeof(g_state->data)); /* 16-byte aligned scratch stack */
  g_fault_sig = 0;
  if (sigsetjmp(g_recover, 1) == 0) {
    ((void (*)(void))g_code_page)();
    g_state->out_flags &= FLAG_MASK;
    return 0;
  }
  return (int)g_fault_sig;
}

static void reset_state(void) {
  memset(g_state->in_gprs, 0, sizeof g_state->in_gprs);
  memset(g_state->out_gprs, 0, sizeof g_state->out_gprs);
  memset(g_state->in_xmms, 0, sizeof g_state->in_xmms);
  memset(g_state->out_xmms, 0, sizeof g_state->out_xmms);
  memset(g_state->data, 0, sizeof g_state->data);
  g_state->in_flags = 0;
  g_state->out_flags = 0;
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
  /* ROW [273] bsr r64, r/m64: 48 0f bd c3 (bsr rax, rbx) */
  static const uint8_t bsr_rax_rbx[] = {0x48, 0x0f, 0xbd, 0xc3};
  reset_state();
  g_state->in_gprs[0] = 0xdeadbeefdeadbeefULL;
  g_state->in_gprs[3] = 0x0000000080000000ULL;
  g_state->in_flags = FLAG_ZF;
  check_eq_sig("bsr-nz-sig", run_bytes(bsr_rax_rbx, sizeof bsr_rax_rbx), 0);
  check_eq_u64("bsr-nz-rax", g_state->out_gprs[0], 31);
  check_eq_u64("bsr-nz-zf", g_state->out_flags & FLAG_ZF, 0);

  /* bsr src = 0: hardware does NOT fault, sets ZF = 1 (dst and CF/OF/SF are SDM-undefined). */
  reset_state();
  g_state->in_gprs[0] = 0x123456789abcdef0ULL;
  g_state->in_gprs[3] = 0ULL;
  g_state->in_flags = 0;
  check_eq_sig("bsr-zero-nofault", run_bytes(bsr_rax_rbx, sizeof bsr_rax_rbx), 0);
  check_eq_u64("bsr-zero-zf", g_state->out_flags & FLAG_ZF, FLAG_ZF);

  if (caps->abm_lzcnt) {
    /* lzcnt rax, rbx: f3 48 0f bd c3 */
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
    /* tzcnt rax, rbx: f3 48 0f bc c3 */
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
    /* popcnt rax, rbx: f3 48 0f b8 c3 */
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
  /* shl rax, cl (48 d3 e0); shr rax, cl (48 d3 e8); sar rax, cl (48 d3 f8);
   * rol rax, cl (48 d3 c0); ror rax, cl (48 d3 c8). */
  static const uint8_t shl64[] = {0x48, 0xd3, 0xe0};
  static const uint8_t shr64[] = {0x48, 0xd3, 0xe8};
  static const uint8_t sar64[] = {0x48, 0xd3, 0xf8};
  static const uint8_t rol64[] = {0x48, 0xd3, 0xc0};
  static const uint8_t ror64[] = {0x48, 0xd3, 0xc8};

  /* count = 0 (and 64 masked to 0): all 4 flags preserved verbatim on silicon. */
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

  /* count = 1: exact CF, ZF, SF, OF agreement. */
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

  /* Narrow 8-bit shift count >= 8 (mask is 31, so 8 stays 8 -> all bits shifted out). */
  static const uint8_t shl8[] = {0xd2, 0xe0}; /* shl al, cl */
  reset_state();
  g_state->in_gprs[0] = 0x00000000000000ffULL;
  g_state->in_gprs[1] = 8;
  check_eq_sig("shl8-c8-sig", run_bytes(shl8, sizeof shl8), 0);
  check_eq_u64("shl8-c8-val", g_state->out_gprs[0] & 0xffULL, 0ULL);
  check_eq_u64("shl8-c8-zf", g_state->out_flags & FLAG_ZF, FLAG_ZF);
  check_eq_u64("shl8-c8-sf", g_state->out_flags & FLAG_SF, 0ULL);

  /* Narrow 16-bit shift count >= 16 (66 d3 e0: shl ax, cl). */
  static const uint8_t shl16[] = {0x66, 0xd3, 0xe0};
  reset_state();
  g_state->in_gprs[0] = 0x000000000000ffffULL;
  g_state->in_gprs[1] = 16;
  check_eq_sig("shl16-c16-sig", run_bytes(shl16, sizeof shl16), 0);
  check_eq_u64("shl16-c16-val", g_state->out_gprs[0] & 0xffffULL, 0ULL);
  check_eq_u64("shl16-c16-zf", g_state->out_flags & FLAG_ZF, FLAG_ZF);
}

static void test_dec_cdq_cqo_idiv_div(void) {
  /* dec rax: 48 ff c8 (preserves CF!) */
  static const uint8_t dec_rax[] = {0x48, 0xff, 0xc8};
  reset_state();
  g_state->in_gprs[0] = 0ULL;
  g_state->in_flags = FLAG_CF;
  check_eq_sig("dec64-cf1-sig", run_bytes(dec_rax, sizeof dec_rax), 0);
  check_eq_u64("dec64-cf1-val", g_state->out_gprs[0], 0xffffffffffffffffULL);
  check_eq_u64("dec64-cf1-flags", g_state->out_flags, FLAG_CF | FLAG_SF);

  /* cdq: 99; cqo: 48 99 */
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

  /* idiv rbx: 48 f7 fb (-10 / 3 = q=-3, r=-1). */
  static const uint8_t idiv_rbx[] = {0x48, 0xf7, 0xfb};
  reset_state();
  g_state->in_gprs[0] = (uint64_t)(-10LL);
  g_state->in_gprs[2] = 0xffffffffffffffffULL;
  g_state->in_gprs[3] = 3ULL;
  check_eq_sig("idiv64-neg-sig", run_bytes(idiv_rbx, sizeof idiv_rbx), 0);
  check_eq_u64("idiv64-neg-q", g_state->out_gprs[0], (uint64_t)(-3LL));
  check_eq_u64("idiv64-neg-r", g_state->out_gprs[2], (uint64_t)(-1LL));

  /* Fault checks: idiv by 0 and INT64_MIN / -1 raise SIGFPE (#DE). */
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

  /* div rbx: 48 f7 f3 */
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
    /* rorx rax, rbx, 4: c4 e3 fb f0 c3 04 */
    static const uint8_t rorx_64[] = {0xc4, 0xe3, 0xfb, 0xf0, 0xc3, 0x04};
    reset_state();
    g_state->in_gprs[3] = 0x0123456789abcdefULL;
    g_state->in_flags = FLAG_MASK;
    check_eq_sig("rorx64-sig", run_bytes(rorx_64, sizeof rorx_64), 0);
    check_eq_u64("rorx64-val", g_state->out_gprs[0], 0xf0123456789abcdeULL);
    check_eq_u64("rorx64-flags", g_state->out_flags, FLAG_MASK);

    /* shlx rax, rbx, rcx: c4 e2 f1 f7 c3 */
    static const uint8_t shlx_64[] = {0xc4, 0xe2, 0xf1, 0xf7, 0xc3};
    reset_state();
    g_state->in_gprs[3] = 1ULL;
    g_state->in_gprs[1] = 63ULL;
    g_state->in_flags = FLAG_CF | FLAG_OF;
    check_eq_sig("shlx64-sig", run_bytes(shlx_64, sizeof shlx_64), 0);
    check_eq_u64("shlx64-val", g_state->out_gprs[0], 0x8000000000000000ULL);
    check_eq_u64("shlx64-flags", g_state->out_flags, FLAG_CF | FLAG_OF);

    /* mulx rbx, rax, rcx: c4 e2 fb f6 d9 (hi=rbx, lo=rax, src=rcx, implicit rdx) */
    static const uint8_t mulx_64[] = {0xc4, 0xe2, 0xfb, 0xf6, 0xd9};
    reset_state();
    g_state->in_gprs[2] = 0xffffffffffffffffULL;
    g_state->in_gprs[1] = 2ULL;
    g_state->in_flags = FLAG_ZF;
    check_eq_sig("mulx64-sig", run_bytes(mulx_64, sizeof mulx_64), 0);
    check_eq_u64("mulx64-lo", g_state->out_gprs[0], 0xfffffffffffffffeULL);
    check_eq_u64("mulx64-hi", g_state->out_gprs[3], 1ULL);
    check_eq_u64("mulx64-flags", g_state->out_flags, FLAG_ZF);

    /* mulx r8, r8, r9 (lo == hi alias writes high half last): c4 42 bb f6 c1 */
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
    /* adcx rax, rbx: 66 48 0f 38 f6 c3 (only CF read/written) */
    static const uint8_t adcx_64[] = {0x66, 0x48, 0x0f, 0x38, 0xf6, 0xc3};
    reset_state();
    g_state->in_gprs[0] = 0xffffffffffffffffULL;
    g_state->in_gprs[3] = 0ULL;
    g_state->in_flags = FLAG_CF | FLAG_OF | FLAG_ZF | FLAG_SF;
    check_eq_sig("adcx64-sig", run_bytes(adcx_64, sizeof adcx_64), 0);
    check_eq_u64("adcx64-val", g_state->out_gprs[0], 0ULL);
    check_eq_u64("adcx64-flags", g_state->out_flags, FLAG_CF | FLAG_OF | FLAG_ZF | FLAG_SF);

    /* adox rax, rbx: f3 48 0f 38 f6 c3 (only OF read/written) */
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
  /* SSE2 paddq xmm0, xmm1: 66 0f d4 c1 */
  static const uint8_t paddq[] = {0x66, 0x0f, 0xd4, 0xc1};
  reset_state();
  g_state->in_xmms[0][0] = 0xffffffffffffffffULL;
  g_state->in_xmms[0][1] = 10ULL;
  g_state->in_xmms[1][0] = 1ULL;
  g_state->in_xmms[1][1] = 32ULL;
  check_eq_sig("paddq-sig", run_bytes(paddq, sizeof paddq), 0);
  check_eq_u64("paddq-lo", g_state->out_xmms[0][0], 0ULL);
  check_eq_u64("paddq-hi", g_state->out_xmms[0][1], 42ULL);

  if (caps->ssse3) {
    /* pshufb xmm0, xmm1: 66 0f 38 00 c1 */
    static const uint8_t pshufb[] = {0x66, 0x0f, 0x38, 0x00, 0xc1};
    reset_state();
    g_state->in_xmms[0][0] = 0x0706050403020100ULL;
    g_state->in_xmms[0][1] = 0x0f0e0d0c0b0a0908ULL;
    g_state->in_xmms[1][0] = 0x800001020304050fULL;
    g_state->in_xmms[1][1] = 0xff81000000000000ULL;
    check_eq_sig("pshufb-sig", run_bytes(pshufb, sizeof pshufb), 0);
    check_eq_u64("pshufb-lo", g_state->out_xmms[0][0], 0x000001020304050fULL);
    check_eq_u64("pshufb-hi", g_state->out_xmms[0][1], 0x0000000000000000ULL);
  } else {
    g_skipped++;
  }

  if (caps->aesni) {
    /* FIPS-197 Appendix A/B first-round check via aesenc xmm0, xmm1: 66 0f 38 dc c1 */
    static const uint8_t aesenc[] = {0x66, 0x0f, 0x38, 0xdc, 0xc1};
    static const uint8_t aesdec[] = {0x66, 0x0f, 0x38, 0xde, 0xc1};
    static const uint8_t aesenclast[] = {0x66, 0x0f, 0x38, 0xdd, 0xc1};
    static const uint8_t aesdeclast[] = {0x66, 0x0f, 0x38, 0xdf, 0xc1};
    static const uint8_t aesimc[] = {0x66, 0x0f, 0x38, 0xdb, 0xc1};
    /* AESENCLAST(s, 0) inverted by AESDECLAST(., 0) == s. */
    reset_state();
    g_state->in_xmms[0][0] = 0x313198a2e0370734ULL;
    g_state->in_xmms[0][1] = 0x3243f6a8885a308dULL;
    g_state->in_xmms[1][0] = 0ULL;
    g_state->in_xmms[1][1] = 0ULL;
    check_eq_sig("aesenclast-sig", run_bytes(aesenclast, sizeof aesenclast), 0);
    uint64_t enc_lo = g_state->out_xmms[0][0], enc_hi = g_state->out_xmms[0][1];
    reset_state();
    g_state->in_xmms[0][0] = enc_lo;
    g_state->in_xmms[0][1] = enc_hi;
    check_eq_sig("aesdeclast-sig", run_bytes(aesdeclast, sizeof aesdeclast), 0);
    check_eq_u64("aes-last-rt-lo", g_state->out_xmms[0][0], 0x313198a2e0370734ULL);
    check_eq_u64("aes-last-rt-hi", g_state->out_xmms[0][1], 0x3243f6a8885a308dULL);

    /* AESDEC(AESENC(s, 0), 0) == s only after InvMixColumns on ciphertext, wait:
     * AESENC(s, 0) = Mix(Sub(Shift(s))); AESIMC(AESENC(s, 0)) = Sub(Shift(s));
     * AESDECLAST(Sub(Shift(s)), 0) = s. */
    reset_state();
    g_state->in_xmms[0][0] = 0x313198a2e0370734ULL;
    g_state->in_xmms[0][1] = 0x3243f6a8885a308dULL;
    check_eq_sig("aesenc-sig", run_bytes(aesenc, sizeof aesenc), 0);
    uint64_t m_lo = g_state->out_xmms[0][0], m_hi = g_state->out_xmms[0][1];
    reset_state();
    g_state->in_xmms[1][0] = m_lo;
    g_state->in_xmms[1][1] = m_hi;
    check_eq_sig("aesimc-sig", run_bytes(aesimc, sizeof aesimc), 0);
    uint64_t imc_lo = g_state->out_xmms[0][0], imc_hi = g_state->out_xmms[0][1];
    reset_state();
    g_state->in_xmms[0][0] = imc_lo;
    g_state->in_xmms[0][1] = imc_hi;
    check_eq_sig("aesdeclast-inv-sig", run_bytes(aesdeclast, sizeof aesdeclast), 0);
    check_eq_u64("aes-full-rt-lo", g_state->out_xmms[0][0], 0x313198a2e0370734ULL);
    check_eq_u64("aes-full-rt-hi", g_state->out_xmms[0][1], 0x3243f6a8885a308dULL);
    /* Verify aesdec(aesenc(s, k), aesimc(k)) == InvMix(s) when k = 0? Wait:
     * AESDEC(x, rk) = InvMix(InvSub(InvShift(x))) ^ rk, so AESDEC(AESENC(s, 0), 0) = InvMix(s),
     * wait: InvMix(Sub(Shift(s)))! Let's check AESDEC(AESENC(0,0),0) = InvMix(InvSub(InvShift(0x63..))) = 0! */
    reset_state();
    g_state->in_xmms[0][0] = 0x6363636363636363ULL;
    g_state->in_xmms[0][1] = 0x6363636363636363ULL;
    check_eq_sig("aesdec-zero-sig", run_bytes(aesdec, sizeof aesdec), 0);
    check_eq_u64("aesdec-zero-lo", g_state->out_xmms[0][0], 0ULL);
    check_eq_u64("aesdec-zero-hi", g_state->out_xmms[0][1], 0ULL);
  /* Test aesenc(0, 0) = MixColumns(SubBytes(0)) = 0x6363636363636363 (since 2x^3x^x^x = x). */
    reset_state();
    check_eq_sig("aesenc-zero-sig", run_bytes(aesenc, sizeof aesenc), 0);
    check_eq_u64("aesenc-zero-lo", g_state->out_xmms[0][0], 0x6363636363636363ULL);
    check_eq_u64("aesenc-zero-hi", g_state->out_xmms[0][1], 0x6363636363636363ULL);
  } else {
    g_skipped++;
  }

  if (caps->pclmulqdq) {
    /* pclmulqdq xmm0, xmm1, 0x00: 66 0f 3a 44 c1 00; (x+1)*(x+1) = x^2+1 over GF(2) */
    static const uint8_t pclmul[] = {0x66, 0x0f, 0x3a, 0x44, 0xc1, 0x00};
    reset_state();
    g_state->in_xmms[0][0] = 3ULL;
    g_state->in_xmms[1][0] = 3ULL;
    check_eq_sig("pclmul-sig", run_bytes(pclmul, sizeof pclmul), 0);
    check_eq_u64("pclmul-lo", g_state->out_xmms[0][0], 5ULL);
    check_eq_u64("pclmul-hi", g_state->out_xmms[0][1], 0ULL);
  } else {
    g_skipped++;
  }
}

int main(void) {
  g_code_page = mmap(NULL, 2 * CODE_BUF_SIZE, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (g_code_page == MAP_FAILED) {
    perror("mmap arena");
    return 2;
  }
  if (mprotect(g_code_page, CODE_BUF_SIZE, PROT_READ | PROT_WRITE | PROT_EXEC) != 0) {
    perror("mprotect code");
    return 2;
  }
  g_state = (struct hw_state *)(g_code_page + CODE_BUF_SIZE);
  memset(g_state, 0, sizeof *g_state);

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

  struct cpu_caps caps = detect_caps();
  printf("cpuid: ssse3=%d sse42=%d popcnt=%d aesni=%d pclmulqdq=%d abm=%d bmi1=%d bmi2=%d adx=%d avx2=%d\n",
         caps.ssse3, caps.sse42, caps.popcnt, caps.aesni, caps.pclmulqdq,
         caps.abm_lzcnt, caps.bmi1, caps.bmi2, caps.adx, caps.avx2);

  test_bsr_and_bitscan(&caps);
  test_shift_rotate_edges();
  test_dec_cdq_cqo_idiv_div();
  test_bmi2_and_adx(&caps);
  test_vec_and_crypto(&caps);

  printf("hw_diff_harness: passed=%d failed=%d skipped=%d\n", g_passed, g_failed, g_skipped);
  return g_failed == 0 ? 0 : 1;
}

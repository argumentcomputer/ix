/*
 * The process-profile program of the `ixcc` rows whose entry returns a
 * value the standalone executable (`ixcc compile --exe`) does not print: a
 * pair of `Nat`s, `binarytrees`' nested tuple and list, or `blake3`'s
 * `ByteArray` (untrusted measurement code, adapted from the 2026-11-24
 * K2–K4 session's `harness_k234.c`). Fixtures whose entry returns a `Nat`
 * use the standalone executable instead, which has no C at all.
 *
 *     cc -O2 -DRET_PAIR ixcc_harness.c FIXTURE.o -o FIXTURE
 *     ./FIXTURE A1 [A2 ...]
 *
 * It maps one region (MAP_NORESERVE; IXCC_HARNESS_REGION_GIB, default 32),
 * stores the stack budget (the stack soft limit less 1 MiB, at most 4 GiB),
 * calls cx_init and then the root once, and prints the result in the
 * fixture's `main` format. The object layout it reads (a constructor cell's
 * fields at words 1 and 2; a DR3 packed `ByteArray` with header tag 0x7F02,
 * size at word 1 and raw bytes from word 3; or a boxed RC `Array UInt8` with
 * header tag 0x7F01, scan byte 0xFF and tagged byte words from word 3; `Nat`s
 * as tagged immediates 2n + 1) is the compiler's runtime representation;
 * `bench-peers check` compares every output with the fixture's oracle, so a
 * representation change shows up as a failed check, never as a wrong
 * measurement. A nonzero status ends the process with 10 + status
 * (1 heap, 2 stack, 3 natOverflow, 4 trap).
 *
 * Set IXCC_PRINT_BUMP=1 to print REGION_BUMP_BYTES=<n> to standard error
 * (disabled by default so timed benchmark runs pay no extra stderr syscall).
 */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>

typedef struct {
  uint64_t status, value;
} cx_result;
extern cx_result cx_init(void *region, uint64_t size, uint64_t stack_budget);
extern cx_result cx_entry(void *region, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4, uint64_t a5);

#define BUMP_OFFSET (64 - 40)   /* ctx - 40, with ctx = region + 64 */
#define BUDGET_OFFSET (64 - 48) /* ctx - 48 */

static uint64_t stack_budget(void) {
  struct rlimit limit;
  uint64_t budget = (uint64_t)4 << 30;
  if (getrlimit(RLIMIT_STACK, &limit) == 0 && limit.rlim_cur != RLIM_INFINITY) {
    uint64_t soft = (uint64_t)limit.rlim_cur;
    if (soft < ((uint64_t)2 << 20)) {
      fprintf(stderr, "the stack limit %" PRIu64 " is below 2 MiB\n", soft);
      exit(2);
    }
    if (soft - ((uint64_t)1 << 20) < budget) budget = soft - ((uint64_t)1 << 20);
  }
  return budget;
}

#if defined(RET_NAT) || defined(RET_PAIR) || defined(RET_BINARYTREES)
static uint64_t nat(uint64_t w) {
  if ((w & 1) == 0) {
    fprintf(stderr, "expected an immediate Nat, got %#" PRIx64 "\n", w);
    exit(4);
  }
  return w >> 1;
}
#endif

#if defined(RET_PAIR) || defined(RET_BINARYTREES) || defined(RET_BLAKE3)
static const uint64_t *cell(uint64_t w) {
  if (w & 1) {
    fprintf(stderr, "expected a constructor cell, got %#" PRIx64 "\n", w);
    exit(4);
  }
  return (const uint64_t *)w;
}
#endif

int main(int argc, char **argv) {
  if (argc < 2 || argc > 6) {
    fprintf(stderr, "usage: %s A1 [A2 ... A5]\n", argv[0]);
    return 2;
  }
  uint64_t a[5] = {0, 0, 0, 0, 0};
  for (int i = 1; i < argc; i++) {
    char *end;
    a[i - 1] = strtoull(argv[i], &end, 10);
    if (*end != 0 || end == argv[i]) {
      fprintf(stderr, "argument %d is not a decimal numeral\n", i);
      return 2;
    }
  }
  uint64_t gib = 32;
  const char *g = getenv("IXCC_HARNESS_REGION_GIB");
  if (g && *g) gib = strtoull(g, NULL, 10);
  const char *pb = getenv("IXCC_PRINT_BUMP");
  int print_bump = (pb && *pb && strcmp(pb, "0") != 0);
  uint64_t size = gib << 30;
  uint8_t *region = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (region == MAP_FAILED) {
    perror("mmap region");
    return 2;
  }
  uint64_t budget = stack_budget();
  memcpy(region + BUDGET_OFFSET, &budget, 8);
  cx_result r0 = cx_init(region, size, budget);
  if (r0.status != 0) {
    fprintf(stderr, "cx_init failed with status %" PRIu64 "\n", r0.status);
    return 10 + (int)r0.status;
  }
  uint64_t bump0 = 0, bump1 = 0;
  if (print_bump) memcpy(&bump0, region + BUMP_OFFSET, 8);
  cx_result r = cx_entry(region, a[0], a[1], a[2], a[3], a[4]);
  if (print_bump) {
    memcpy(&bump1, region + BUMP_OFFSET, 8);
    fprintf(stderr, "REGION_BUMP_BYTES=%" PRIu64 "\n", bump1 - bump0);
  }
  if (r.status != 0) {
    static const char *names[] = {"ok", "heap exhausted", "stack exhausted", "natOverflow", "trap"};
    fprintf(stderr, "ixcc status %" PRIu64 " (%s)\n", r.status, r.status < 5 ? names[r.status] : "unknown");
    return 10 + (int)(r.status < 50 ? r.status : 50);
  }
#if defined(RET_NAT)
  printf("%" PRIu64 "\n", nat(r.value));
#elif defined(RET_PAIR)
  const uint64_t *p = cell(r.value);
  printf("%" PRIu64 " %" PRIu64 "\n", nat(p[1]), nat(p[2]));
#elif defined(RET_BINARYTREES)
  /* entry n : UInt32 × List (Nat × Nat × UInt32) × UInt32, printed as
   * BinaryTrees.lean's main does */
  uint64_t n = a[0], minN = 4;
  uint64_t maxN = (minN + 2 > n) ? (minN + 2) : n;
  const uint64_t *outer = cell(r.value);
  const uint64_t *inner = cell(outer[2]);
  printf("stretch tree of depth %" PRIu64 "\t check: %" PRIu64 "\n", maxN + 1, nat(outer[1]));
  for (uint64_t list = inner[1]; (list & 1) == 0;) {
    const uint64_t *cons = cell(list);
    const uint64_t *t1 = cell(cons[1]);
    const uint64_t *t2 = cell(t1[2]);
    printf("%" PRIu64 "\t trees of depth %" PRIu64 "\t check: %" PRIu64 "\n", nat(t1[1]), nat(t2[1]), nat(t2[2]));
    list = cons[2];
  }
  printf("long lived tree of depth %" PRIu64 "\t check: %" PRIu64 "\n", maxN, nat(inner[2]));
#elif defined(RET_BLAKE3)
  /*
   * Two valid ByteArray layouts exist across IxCC modes:
   *  1. DR3 packed ByteArray (--rc off / --bignat): header tag 0x7F02,
   *     scan byte 0x00, size at p[1] == 32, raw 32 bytes at p + 3.
   *  2. Certified RC boxed array (--rc on via Cfg/Rc/ArrayNative): header tag
   *     0x7F01, scan byte 0xFF, size at p[1] == 32, payload p[3..34] holding
   *     32 tagged immediate UInt8 words (2*b + 1).
   * Reject any other header cleanly rather than misreading packed vs boxed memory.
   */
  const uint64_t *p = cell(r.value);
  uint64_t scan = p[0] & 0xFFu;
  uint64_t tag = (p[0] >> 16) & 0xFFFFu;
  uint64_t len = p[1];
  if (tag == 0x7F02u && scan == 0x00u && len == 32) {
    const uint8_t *bytes = (const uint8_t *)(p + 3);
    for (int i = 0; i < 32; i++) printf("%02x", bytes[i]);
    putchar('\n');
  } else if (tag == 0x7F01u && scan == 0xFFu && len == 32) {
    for (int i = 0; i < 32; i++) {
      uint64_t w = p[3 + i];
      if ((w & 1u) == 0 || (w >> 1) > 0xFFu) {
        fprintf(stderr, "boxed ByteArray element %d is not a tagged UInt8: %#" PRIx64 "\n", i, w);
        return 4;
      }
      printf("%02x", (unsigned)(w >> 1));
    }
    putchar('\n');
  } else {
    fprintf(stderr,
            "unexpected ByteArray header: tag %#" PRIx64 " (expected 0x7f02 packed or 0x7f01 boxed RC), "
            "scan %#" PRIx64 ", size %" PRIu64 "\n",
            tag, scan, len);
    return 4;
  }
#else
#error "define RET_NAT, RET_PAIR, RET_BINARYTREES or RET_BLAKE3"
#endif
  return 0;
}

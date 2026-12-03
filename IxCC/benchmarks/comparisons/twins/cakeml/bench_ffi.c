/*
 * CakeML FFI functions for the CakeML K1 entry prelude (bench_entry.cml).
 * Untrusted measurement code. Linked next to the release's basis_ffi.c:
 *
 *   $BENCH_GCC -O2 -o I I.S $BENCH_CAKE_FFI twins/cakeml/bench_ffi.c -lm
 *
 * CakeML calls `#(NAME) conf bytes` as ffiNAME(conf, conf_len, bytes,
 * bytes_len); `bytes` is the prelude's 64-byte Word8Array, read and written
 * in place. Integers in it are 8-byte little-endian fields.
 *
 *   #(bench_now) "" buf   writes CLOCK_MONOTONIC nanoseconds to buf[0..8),
 *                         the clock and arithmetic of driver.c's now_ns.
 *   #(bench_per) "" buf   reads start, stop, reps from buf[0..8), [8..16),
 *                         [16..24) and writes driver.c's NS_PER_OP field,
 *                         "%.3f" of (double)(stop - start) / (double)reps
 *                         (0.0 when reps = 0), NUL-terminated, to buf.
 */
#include <stdint.h>
#include <stdio.h>
#include <time.h>

static void put_u64(unsigned char *a, uint64_t v) {
  for (int i = 0; i < 8; i++) a[i] = (unsigned char)(v >> (8 * i));
}

static uint64_t get_u64(const unsigned char *a) {
  uint64_t v = 0;
  for (int i = 7; i >= 0; i--) v = (v << 8) | a[i];
  return v;
}

void ffibench_now(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c;
  (void)clen;
  if (alen < 8) return;
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  put_u64(a, (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec);
}

void ffibench_per(unsigned char *c, long clen, unsigned char *a, long alen) {
  (void)c;
  (void)clen;
  if (alen < 32) return;
  uint64_t start = get_u64(a), stop = get_u64(a + 8), reps = get_u64(a + 16);
  double per = reps ? (double)(stop - start) / (double)reps : 0.0;
  snprintf((char *)a, (size_t)alen, "%.3f", per);
}

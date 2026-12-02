/*
 * K4 `nsieve`: pure C99 (CompCert-compatible) twin of Nsieve.lean.
 *
 * Counts primes below `10000 << n`, `10000 << (n - 1)`, and `10000 << (n - 2)`
 * using a uint8_t flag array and prints `c0 * 1000000007 + c1 * 1000003 + c2`.
 *
 * Build: ccomp -O -fstruct-passing nsieve.c -o nsieve
 *        cc -O2 nsieve.c -o nsieve
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t nsieve(uint64_t m) {
  if (m <= 2) return 0;
  uint8_t *flags = (uint8_t *)malloc((size_t)m);
  if (!flags) abort();
  memset(flags, 1, (size_t)m);
  uint64_t count = 0;
  for (uint64_t i = 2; i < m; i++) {
    if (flags[i]) {
      count++;
      for (uint64_t j = i + i; j < m; j += i) {
        flags[j] = 0;
      }
    }
  }
  free(flags);
  return count;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: nsieve N\n");
    return 1;
  }
  char *end = NULL;
  unsigned long long n = strtoull(argv[1], &end, 10);
  if (*end != '\0' || end == argv[1]) {
    fprintf(stderr, "usage: nsieve N\n");
    return 1;
  }
  uint64_t n0 = n < 2 ? 2 : (uint64_t)n;
  uint64_t c0 = nsieve(10000ULL << n0);
  uint64_t c1 = nsieve(10000ULL << (n0 - 1));
  uint64_t c2 = nsieve(10000ULL << (n0 - 2));
  uint64_t ans = c0 * UINT64_C(1000000007) + c1 * UINT64_C(1000003) + c2;
  printf("%" PRIu64 "\n", ans);
  return 0;
}

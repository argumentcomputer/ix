/*
 * K4 `fannkuch`: pure C99 (CompCert-compatible) twin of Fannkuch.lean.
 *
 * Exact CLBG Fannkuch-Redux permutation generator over uint32_t arrays,
 * printing `maxFlips * 1000000007 + checksum`.
 *
 * Build: ccomp -O -fstruct-passing fannkuch.c -o fannkuch
 *        cc -O2 fannkuch.c -o fannkuch
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t fannkuch(uint32_t n) {
  if (n <= 1) return 0;
  uint32_t *perm = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
  uint32_t *perm1 = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
  uint32_t *count = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
  if (!perm || !perm1 || !count) abort();

  for (uint32_t i = 0; i < n; i++) {
    perm[i] = i;
    perm1[i] = i;
    count[i] = i;
  }

  uint64_t max_flips = 0;
  uint64_t pos_sum = 0;
  uint64_t neg_sum = 0;
  int is_even = 1;
  uint32_t r = n;

  for (;;) {
    while (r > 1) {
      count[r - 1] = r;
      r--;
    }
    uint64_t flips = 0;
    if (perm1[0] != 0) {
      for (uint32_t i = 0; i < n; i++) perm[i] = perm1[i];
      uint32_t k;
      while ((k = perm[0]) != 0) {
        uint32_t lo = 0, hi = k;
        while (lo < hi) {
          uint32_t t = perm[lo];
          perm[lo] = perm[hi];
          perm[hi] = t;
          lo++;
          hi--;
        }
        flips++;
      }
    }
    if (flips > max_flips) max_flips = flips;
    if (is_even) pos_sum += flips;
    else neg_sum += flips;
    is_even = !is_even;

    int cont = 0;
    while (r < n) {
      uint32_t perm0 = perm1[0];
      for (uint32_t i = 0; i < r; i++) perm1[i] = perm1[i + 1];
      perm1[r] = perm0;
      count[r]--;
      if (count[r] > 0) {
        cont = 1;
        break;
      }
      r++;
    }
    if (!cont) break;
  }

  free(perm);
  free(perm1);
  free(count);
  uint64_t checksum = pos_sum >= neg_sum ? (pos_sum - neg_sum) : 0;
  return max_flips * 1000000007ULL + checksum;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: fannkuch N\n");
    return 1;
  }
  char *end = NULL;
  unsigned long long n = strtoull(argv[1], &end, 10);
  if (*end != '\0' || end == argv[1]) {
    fprintf(stderr, "usage: fannkuch N\n");
    return 1;
  }
  printf("%" PRIu64 "\n", fannkuch((uint32_t)n));
  return 0;
}

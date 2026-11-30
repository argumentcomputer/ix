/* EP1 ep1-goldilocks: C twin of Ep1Goldilocks.lean. It computes 7^n modulo
 * p = 2^64 - 2^32 + 1 by n products, each reduced with a 128-bit remainder
 * (not with the Lean program's reduce128, so it is an independent oracle),
 * and prints the XOR of the high and low 32-bit halves of the result. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const uint64_t P = 0xFFFFFFFF00000001ull;

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: ep1-goldilocks N\n");
    return 1;
  }
  uint64_t n = strtoull(argv[1], NULL, 10);
  uint64_t acc = 1;
  for (uint64_t i = 0; i < n; i++) {
    acc = (uint64_t)(((unsigned __int128)acc * 7u) % P);
  }
  printf("%" PRIu64 "\n", (acc >> 32) ^ (acc & 0xFFFFFFFFull));
  return 0;
}

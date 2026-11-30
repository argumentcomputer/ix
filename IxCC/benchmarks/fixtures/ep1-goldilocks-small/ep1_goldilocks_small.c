/* EP1 ep1-goldilocks-small: C twin of Ep1GoldilocksSmall.lean. Each step
 * multiplies two operands below 2^31 taken from the bits of x, reduces the
 * product modulo p = 2^64 - 2^32 + 1 with a 128-bit remainder (an independent
 * oracle for the Lean program's reduce128), XORs it into acc, and steps x by
 * 0x9E3779B9. It prints acc. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const uint64_t P = 0xFFFFFFFF00000001ull;

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: ep1-goldilocks-small N\n");
    return 1;
  }
  uint64_t n = strtoull(argv[1], NULL, 10);
  uint64_t x = 12345, acc = 0;
  for (uint64_t i = 0; i < n; i++) {
    uint64_t a = x & 0x7FFFFFFFull;
    uint64_t b = (x >> 16) & 0x7FFFFFFFull;
    acc ^= (uint64_t)(((unsigned __int128)a * b) % P);
    x += 0x9E3779B9ull;
  }
  printf("%" PRIu64 "\n", acc);
  return 0;
}

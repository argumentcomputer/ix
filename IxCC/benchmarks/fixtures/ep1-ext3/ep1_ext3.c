/* EP1 ep1-ext3: C twin of Ep1Ext3.lean. Base-field operations reduce with a
 * 128-bit remainder modulo p = 2^64 - 2^32 + 1, and the extension product is
 * the schoolbook product reduced with X^3 = X + 1 and X^4 = X^2 + X (not the
 * Lean program's Karatsuba), so it is an independent oracle for both. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef unsigned __int128 u128;
static const uint64_t P = 0xFFFFFFFF00000001ull;

static uint64_t fadd(uint64_t a, uint64_t b) { return (uint64_t)(((u128)a + b) % P); }
static uint64_t fmul(uint64_t a, uint64_t b) { return (uint64_t)(((u128)a * b) % P); }

typedef struct { uint64_t c[3]; } ext3;

static ext3 emul(ext3 a, ext3 b) {
  uint64_t d[5] = {0, 0, 0, 0, 0};
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) d[i + j] = fadd(d[i + j], fmul(a.c[i], b.c[j]));
  ext3 r;
  r.c[0] = fadd(d[0], d[3]);
  r.c[1] = fadd(fadd(d[1], d[3]), d[4]);
  r.c[2] = fadd(d[2], d[4]);
  return r;
}

static uint64_t fold_word(uint64_t x) { return (x >> 32) ^ (x & 0xFFFFFFFFull); }

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: ep1-ext3 N\n");
    return 1;
  }
  uint64_t n = strtoull(argv[1], NULL, 10);
  uint64_t a = n / 2, b = n - n / 2;
  ext3 gen = {{7, 0xFFFFFFFF00000000ull, 0x8000000000000000ull}};
  ext3 x = {{1, 0, 0}};
  for (uint64_t i = 0; i < a; i++) x = emul(x, gen);
  uint64_t p1 = gen.c[1], p2 = gen.c[2];
  for (uint64_t i = 0; i < b; i++) {
    uint64_t m = fmul(p1, p2), s = fadd(p1, p2);
    p1 = m;
    p2 = s;
  }
  uint64_t s = 0;
  uint64_t xs[5] = {x.c[0], x.c[1], x.c[2], p1, p2};
  for (int i = 4; i >= 0; i--) s = fadd(xs[i], s);
  uint64_t r = fold_word(x.c[0]) ^ fold_word(x.c[1]) ^ fold_word(x.c[2]) ^ fold_word(p1) ^
               fold_word(p2) ^ fold_word(s);
  printf("%" PRIu64 "\n", r + 3);
  return 0;
}

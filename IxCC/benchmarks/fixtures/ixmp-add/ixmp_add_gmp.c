/*
 * IxMP fixture `ixmp-add`: the GMP twin.
 *
 *     ixmp_add_gmp OP NA NB KIND SEED REPS
 *
 * The same computation as IxmpAdd.lean and IxmpAddNat.lean (same operands, same output), with
 * GMP doing the arithmetic. OP 0 is mpz_add, OP 1 is mpz_sub truncated at zero (the `mpz` layer,
 * with its allocation and normalisation); OP 100 is mpn_add and OP 101 is mpn_sub (the raw
 * kernels, into a preallocated buffer; they need NA >= NB, and OP 101 needs a >= b; REPS > 0
 * only). REPS = 0 prints the checksum of the result's canonical limbs; REPS > 0 prints the sum of
 * the low 16 bits of the least significant limb over REPS operations, alternating a with a second
 * operand a2 of the same shape. The generator and the checksum are those of IxmpAdd.lean.
 *
 * Built by the IxMP harness (tests-ixmp) as `cc -O2 ... -lgmp`, once against the distribution's
 * GMP and once against a GMP built for the host.
 */
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t mix(uint64_t x) {
  uint64_t z = x * 6364136223846793005ULL;
  z ^= z >> 29;
  z *= 1442695040888963407ULL;
  return z ^ (z >> 32);
}

static uint64_t state_of(uint64_t seed, uint64_t which) { return mix(seed * 3 + which + 1); }

static uint64_t limb_at(uint64_t kind, uint64_t n, uint64_t s, uint64_t i) {
  uint64_t r = mix(s + i * 2685821657736338717ULL);
  uint64_t k_top = kind == 1, k_ones = kind == 2, k_small = kind == 3, k_sparse = kind == 4,
           k_one = kind == 5;
  uint64_t keep = (r & 1) | (1 - k_sparse);
  uint64_t v = (r >> (k_small + k_small)) & (0 - keep) & (0 - (1 - k_one));
  v |= (k_top << 63) | (0 - k_ones) | (k_one & (uint64_t)(i == 0));
  uint64_t nz = (v | (0 - v)) >> 63;
  return v | ((uint64_t)(i + 1 == n) & (nz ^ 1));
}

static uint64_t *mk(uint64_t kind, uint64_t n, uint64_t s) {
  uint64_t *a = calloc(n + 1, sizeof(uint64_t));
  if (!a) { fprintf(stderr, "out of memory\n"); exit(3); }
  for (uint64_t i = 0; i < n; i++) a[i] = limb_at(kind, n, s, i);
  return a;
}

static uint64_t checksum(const uint64_t *l, size_t n) {
  while (n > 0 && l[n - 1] == 0) n--;
  uint64_t h = 1469598103934665603ULL ^ (uint64_t)n;
  for (size_t i = 0; i < n; i++) h = (h ^ l[i]) * 1099511628211ULL;
  return h >> 1;
}

static void to_mpz(mpz_t z, const uint64_t *l, uint64_t n) {
  mpz_import(z, n, -1, sizeof(uint64_t), 0, 0, l);
}

static void op_mpz(int op, mpz_t r, const mpz_t x, const mpz_t y) {
  if (op == 0) mpz_add(r, x, y);
  else {
    mpz_sub(r, x, y);
    if (mpz_sgn(r) < 0) mpz_set_ui(r, 0);
  }
}

static uint64_t low16(const mpz_t r) { return mpz_sgn(r) ? (mpz_getlimbn(r, 0) & 65535) : 0; }

int main(int argc, char **argv) {
  if (argc != 7) { fprintf(stderr, "usage: ixmp_add_gmp OP NA NB KIND SEED REPS\n"); return 1; }
  int op = atoi(argv[1]);
  uint64_t na = strtoull(argv[2], NULL, 10), nb = strtoull(argv[3], NULL, 10);
  uint64_t kind = strtoull(argv[4], NULL, 10), seed = strtoull(argv[5], NULL, 10);
  uint64_t reps = strtoull(argv[6], NULL, 10);
  uint64_t *a = mk(kind / 8, na, state_of(seed, 0));
  uint64_t *a2 = mk(kind / 8, na, state_of(seed, 1));
  uint64_t *b = mk(kind % 8, nb, state_of(seed, 2));
  if (op == 0 || op == 1) {
    mpz_t x, x2, y, r;
    mpz_inits(x, x2, y, r, NULL);
    to_mpz(x, a, na); to_mpz(x2, a2, na); to_mpz(y, b, nb);
    if (reps == 0) {
      op_mpz(op, r, x, y);
      size_t cnt = 0;
      uint64_t *out = calloc(mpz_size(r) + 1, sizeof(uint64_t));
      mpz_export(out, &cnt, -1, sizeof(uint64_t), 0, 0, r);
      printf("%llu\n", (unsigned long long)checksum(out, cnt));
      return 0;
    }
    uint64_t acc = 0;
    for (uint64_t i = reps; i-- > 0;) {
      op_mpz(op, r, (i % 2 == 0) ? x : x2, y);
      acc += low16(r);
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  if ((op == 100 || op == 101) && reps > 0) {
    if (na < nb || nb == 0) { fprintf(stderr, "mpn ops need NA >= NB >= 1\n"); return 2; }
    mp_limb_t *rp = calloc(na + 1, sizeof(mp_limb_t));
    uint64_t acc = 0;
    for (uint64_t i = reps; i-- > 0;) {
      const mp_limb_t *x = (const mp_limb_t *)((i % 2 == 0) ? a : a2);
      if (op == 100) mpn_add(rp, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb);
      else mpn_sub(rp, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb);
      acc += rp[0] & 65535;
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  fprintf(stderr, "bad op %d\n", op);
  return 2;
}

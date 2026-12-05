/*
 * IxMP fixture `ixmp-ndivmod`: the GMP twin (lane M).
 *
 *     ixmp_ndivmod_gmp OP NA NB SHAPE REPS
 *
 * The same computation as IxmpNdivmod.lean and IxmpNdivmodNat.lean. With e = b mod 8: OP 0 a / b
 * (mpz_fdiv_q; 0 for b = 0), 1 a % b (mpz_fdiv_r; a for b = 0), 2 gcd(a, b) (mpz_gcd), 3 a ^ e
 * (mpz_pow_ui). Raw kernels for timing (REPS > 0 only, NA >= NB > 0): OP 130 and 131 mpn_tdiv_qr
 * (130 accumulates the quotient, 131 the remainder).
 * REPS = 0 prints the checksum of the result's canonical limbs; REPS > 0 prints the sum over REPS
 * operations, alternating a with a2, of the low 16 bits of the result's least significant limb.
 * Generator and checksum as in IxmpAdd.lean (fixture `ixmp-add`).
 */
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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
static uint64_t mpz_checksum(const mpz_t r) {
  size_t cnt = 0;
  uint64_t *out = calloc(mpz_size(r) + 1, sizeof(uint64_t));
  mpz_export(out, &cnt, -1, sizeof(uint64_t), 0, 0, r);
  uint64_t h = checksum(out, cnt);
  free(out);
  return h;
}

static void op_mpz(int op, mpz_t r, const mpz_t x, const mpz_t y) {
  switch (op) {
  case 0: if (mpz_sgn(y)) mpz_fdiv_q(r, x, y); else mpz_set_ui(r, 0); break;
  case 1: if (mpz_sgn(y)) mpz_fdiv_r(r, x, y); else mpz_set(r, x); break;
  case 2: mpz_gcd(r, x, y); break;
  default: {
    unsigned long e = mpz_sgn(y) ? (unsigned long)(mpz_getlimbn(y, 0) & 7) : 0;
    mpz_pow_ui(r, x, e);
    break;
  }
  }
}

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: ixmp_ndivmod_gmp OP NA NB SHAPE REPS\n"); return 1; }
  int op = atoi(argv[1]);
  uint64_t na = strtoull(argv[2], NULL, 10), nb = strtoull(argv[3], NULL, 10);
  uint64_t shape = strtoull(argv[4], NULL, 10), kind = shape % 64, seed = shape / 64;
  uint64_t reps = strtoull(argv[5], NULL, 10);
  uint64_t *a = mk(kind / 8, na, state_of(seed, 0));
  uint64_t *a2 = mk(kind / 8, na, state_of(seed, 1));
  uint64_t *b = mk(kind % 8, nb, state_of(seed, 2));
  uint64_t acc = 0;
  if ((op == 130 || op == 131) && reps > 0) {
    if (nb == 0 || na < nb) { fprintf(stderr, "bad sizes\n"); return 2; }
    mp_limb_t *q = calloc(na - nb + 2, sizeof(mp_limb_t));
    mp_limb_t *rr = calloc(nb + 1, sizeof(mp_limb_t));
    for (uint64_t i = reps; i-- > 0;) {
      const mp_limb_t *x = (const mp_limb_t *)((i % 2 == 0) ? a : a2);
      mpn_tdiv_qr(q, rr, 0, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb);
      acc += (op == 130 ? q[0] : rr[0]) & 65535;
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  if (op < 0 || op > 3) { fprintf(stderr, "bad op %d\n", op); return 2; }
  mpz_t x, x2, y, r;
  mpz_inits(x, x2, y, r, NULL);
  to_mpz(x, a, na); to_mpz(x2, a2, na); to_mpz(y, b, nb);
  if (reps == 0) {
    op_mpz(op, r, x, y);
    printf("%llu\n", (unsigned long long)mpz_checksum(r));
    return 0;
  }
  for (uint64_t i = reps; i-- > 0;) {
    op_mpz(op, r, (i % 2 == 0) ? x : x2, y);
    acc += mpz_sgn(r) ? (mpz_getlimbn(r, 0) & 65535) : 0;
  }
  printf("%llu\n", (unsigned long long)acc);
  return 0;
}

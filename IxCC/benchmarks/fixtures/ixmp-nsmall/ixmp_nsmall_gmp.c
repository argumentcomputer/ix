/*
 * IxMP fixture `ixmp-nsmall`: the GMP twin (lane M).
 *
 *     ixmp_nsmall_gmp OP NA NB SHAPE REPS
 *
 * The same computation as IxmpNsmall.lean and IxmpNsmallNat.lean: OP 0, 1 and 6 a + b (mpz_add), 2, 3
 * and 7 a - b truncated at 0 (mpz_sub), 4 and 5 a * b (mpz_mul). Raw kernels for timing (REPS > 0 only,
 * NA >= NB > 0): OP 140 mpn_add, 141 mpn_sub, 142 mpn_mul.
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
  if (op <= 1 || op == 6) mpz_add(r, x, y);
  else if (op <= 3 || op == 7) { mpz_sub(r, x, y); if (mpz_sgn(r) < 0) mpz_set_ui(r, 0); }
  else if (op == 8 || op == 9 || op == 12 || op == 13) { if (mpz_sgn(y)) mpz_tdiv_q(r, x, y); else mpz_set_ui(r, 0); }
  else if (op == 10 || op == 11 || op == 14 || op == 15) { if (mpz_sgn(y)) mpz_tdiv_r(r, x, y); else mpz_set(r, x); }
  else if (op == 18 || op == 19) mpz_set_ui(r, mpz_sgn(x) ? (unsigned long)(mpz_sizeinbase(x, 2) - 1) : 0);
  else if (op == 20 || op == 21) mpz_set_ui(r, mpz_sgn(x) ? (unsigned long)(mpz_getlimbn(x, 0) >> 1) : 0);
  else if (op == 16 || op == 17) { if (mpz_sgn(y)) { mpz_t q; mpz_init(q); mpz_tdiv_qr(q, r, x, y); mpz_add(r, r, q); mpz_clear(q); } else mpz_set(r, x); }
  else mpz_mul(r, x, y);
}

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: ixmp_nsmall_gmp OP NA NB SHAPE REPS\n"); return 1; }
  int op = atoi(argv[1]);
  uint64_t na = strtoull(argv[2], NULL, 10), nb = strtoull(argv[3], NULL, 10);
  uint64_t shape = strtoull(argv[4], NULL, 10), kind = shape % 64, seed = shape / 64;
  uint64_t reps = strtoull(argv[5], NULL, 10);
  uint64_t *a = mk(kind / 8, na, state_of(seed, 0));
  uint64_t *a2 = mk(kind / 8, na, state_of(seed, 1));
  uint64_t *b = mk(kind % 8, nb, state_of(seed, 2));
  uint64_t acc = 0;
  if (op >= 140 && op <= 142 && reps > 0) {
    if (nb == 0 || na < nb) { fprintf(stderr, "bad sizes\n"); return 2; }
    mp_limb_t *q = calloc(na + nb + 2, sizeof(mp_limb_t));
    for (uint64_t i = reps; i-- > 0;) {
      const mp_limb_t *x = (const mp_limb_t *)((i % 2 == 0) ? a : a2);
      if (op == 140) q[na] = mpn_add(q, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb);
      else if (op == 141) mpn_sub(q, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb);
      else mpn_mul(q, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb);
      acc += q[0] & 65535;
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  if (op < 0 || op > 21) { fprintf(stderr, "bad op %d\n", op); return 2; }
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

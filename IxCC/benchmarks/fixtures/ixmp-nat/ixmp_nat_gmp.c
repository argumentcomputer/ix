/*
 * IxMP fixture `ixmp-nat`: the GMP twin (lane M).
 *
 *     ixmp_nat_gmp OP NA NB SHAPE REPS
 *
 * The same computation as IxmpNat.lean and IxmpNatNat.lean (same operands, same output), with GMP
 * doing the arithmetic. OP 0 is mpz_add, OP 1 is mpz_sub truncated at zero, OP 2 is mpz_cmp(a, b),
 * OP 3 is mpz_cmp(a, a') with a' = a with bit 0 flipped (zero stays zero); a comparison's result is
 * the code 0 (lt), 1 (eq), 2 (gt). OP 4/5 are mpn_add_n/mpn_sub_n on the low min(NA, NB) limbs
 * with the carry/borrow as an extra top limb (the IxMP kernels addN/subN). OP 6/7/8 are a == b, a < b, a <= b (0 or 1,
 * from mpz_cmp). OP 100/101 are mpn_add/mpn_sub, OP 102/103 are mpn_cmp on the same
 * operands as OP 2/3 (raw kernels, REPS > 0 only; 102 needs NA = NB). REPS = 0 prints the checksum of
 * the result's canonical limbs; REPS > 0 prints the sum of the low 16 bits of the result's least
 * significant limb over REPS operations, alternating a with a2. Generator and checksum as in
 * IxmpAdd.lean (fixture `ixmp-add`).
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

static void op_mpz(int op, mpz_t r, const mpz_t x, const mpz_t y) {
  if (op == 0) mpz_add(r, x, y);
  else {
    mpz_sub(r, x, y);
    if (mpz_sgn(r) < 0) mpz_set_ui(r, 0);
  }
}

static uint64_t low16(const mpz_t r) { return mpz_sgn(r) ? (mpz_getlimbn(r, 0) & 65535) : 0; }

static uint64_t cmp_code(int c) { return c < 0 ? 0 : (c == 0 ? 1 : 2); }

/* OP 2, 3: the comparison code; OP 6, 7, 8: a == b, a < b, a <= b as 0 or 1. */
static uint64_t cmp_result(int op, const mpz_t x, const mpz_t y, const mpz_t xf) {
  if (op == 2) return cmp_code(mpz_cmp(x, y));
  if (op == 3) return cmp_code(mpz_cmp(x, xf));
  int c = mpz_cmp(x, y);
  if (op == 6) return c == 0;
  if (op == 7) return c < 0;
  return c <= 0;
}

/* a with bit 0 flipped (zero stays zero) */
static void flip_mpz(mpz_t r, const mpz_t x) {
  mpz_set(r, x);
  if (mpz_sgn(x) != 0) mpz_combit(r, 0);
}

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: ixmp_nat_gmp OP NA NB SHAPE REPS\n"); return 1; }
  int op = atoi(argv[1]);
  uint64_t na = strtoull(argv[2], NULL, 10), nb = strtoull(argv[3], NULL, 10);
  uint64_t shape = strtoull(argv[4], NULL, 10), kind = shape % 64, seed = shape / 64;
  uint64_t reps = strtoull(argv[5], NULL, 10);
  uint64_t *a = mk(kind / 8, na, state_of(seed, 0));
  uint64_t *a2 = mk(kind / 8, na, state_of(seed, 1));
  uint64_t *b = mk(kind % 8, nb, state_of(seed, 2));
  if ((op >= 0 && op <= 3) || (op >= 6 && op <= 8)) {
    mpz_t x, x2, y, r, xf, x2f;
    mpz_inits(x, x2, y, r, xf, x2f, NULL);
    to_mpz(x, a, na); to_mpz(x2, a2, na); to_mpz(y, b, nb);
    flip_mpz(xf, x); flip_mpz(x2f, x2);
    if (reps == 0) {
      if (op <= 1) {
        op_mpz(op, r, x, y);
        size_t cnt = 0;
        uint64_t *out = calloc(mpz_size(r) + 1, sizeof(uint64_t));
        mpz_export(out, &cnt, -1, sizeof(uint64_t), 0, 0, r);
        printf("%llu\n", (unsigned long long)checksum(out, cnt));
      } else {
        uint64_t c = cmp_result(op, x, y, xf);
        printf("%llu\n", (unsigned long long)checksum(&c, 1));
      }
      return 0;
    }
    uint64_t acc = 0;
    for (uint64_t i = reps; i-- > 0;) {
      int even = (i % 2 == 0);
      if (op <= 1) {
        op_mpz(op, r, even ? x : x2, y);
        acc += low16(r);
      } else {
        acc += even ? cmp_result(op, x, y, xf) : cmp_result(op, x2, y, x2f);
      }
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  if (op == 4 || op == 5) {
    uint64_t n = na < nb ? na : nb;
    uint64_t *rp = calloc(n + 1, sizeof(uint64_t));
    uint64_t acc = 0;
    uint64_t rounds = reps == 0 ? 1 : reps;
    for (uint64_t i = rounds; i-- > 0;) {
      const mp_limb_t *x = (const mp_limb_t *)((reps == 0 || i % 2 == 0) ? a : a2);
      if (n > 0) {
        if (op == 4) rp[n] = mpn_add_n((mp_limb_t *)rp, x, (const mp_limb_t *)b, (mp_size_t)n);
        else rp[n] = mpn_sub_n((mp_limb_t *)rp, x, (const mp_limb_t *)b, (mp_size_t)n);
      } else rp[0] = 0;
      acc += rp[0] & 65535;
    }
    if (reps == 0) printf("%llu\n", (unsigned long long)checksum(rp, n + 1));
    else printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  if (op >= 100 && op <= 103 && reps > 0) {
    if (na < nb || nb == 0) { fprintf(stderr, "mpn ops need NA >= NB >= 1\n"); return 2; }
    if (op == 102 && na != nb) { fprintf(stderr, "mpn_cmp needs NA = NB\n"); return 2; }
    mp_limb_t *rp = calloc(na + 1, sizeof(mp_limb_t));
    mp_limb_t *af = calloc(na + 1, sizeof(mp_limb_t));
    mp_limb_t *a2f = calloc(na + 1, sizeof(mp_limb_t));
    memcpy(af, a, na * sizeof(uint64_t)); af[0] ^= 1;
    memcpy(a2f, a2, na * sizeof(uint64_t)); a2f[0] ^= 1;
    uint64_t acc = 0;
    for (uint64_t i = reps; i-- > 0;) {
      int even = (i % 2 == 0);
      const mp_limb_t *x = (const mp_limb_t *)(even ? a : a2);
      if (op == 100) { mpn_add(rp, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb); acc += rp[0] & 65535; }
      else if (op == 101) { mpn_sub(rp, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb); acc += rp[0] & 65535; }
      else if (op == 102) acc += cmp_code(mpn_cmp(x, (const mp_limb_t *)b, (mp_size_t)na));
      else acc += cmp_code(mpn_cmp(x, even ? af : a2f, (mp_size_t)na));
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  fprintf(stderr, "bad op %d\n", op);
  return 2;
}

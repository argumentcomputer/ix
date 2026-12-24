/*
 * IxMP fixture `ixmp-nmul`: the GMP twin (lane M).
 *
 *     ixmp_nmul_gmp OP NA NB SHAPE REPS
 *
 * The same computation as IxmpNmul.lean and IxmpNmulNat.lean (same operands, same output). With
 * m = b mod 2^64 (no operation, value 0, when b = 0): OP 0 is a * b (mpz_mul), OP 1 a * m
 * (mpz_mul_ui), OP 2 a + a * m (mpz_addmul_ui), OP 3 a + 2 beta W - a * m with W = 2^(64 NA) and
 * beta = ceil((a m - a) / W) when a m > a, else a - a m (the subMul1 window and borrow limb).
 * Raw kernels for timing (REPS > 0 only): OP 110 mpn_mul (NA >= NB >= 1), 111 mpn_mul_1,
 * 112 mpn_addmul_1, 113 mpn_submul_1 (destination initialised from the current operand for each call), 114 GMP's
 * own schoolbook product __gmpn_mul_basecase (an internal function GMP exports; NA >= NB >= 1), so that
 * a table can separate the basecase gap from the missing Karatsuba and Toom (lane S).
 * REPS = 0 prints the checksum of the result's canonical limbs; REPS > 0 prints the sum of the low
 * 16 bits of the result's least significant limb over REPS operations, alternating a with a2.
 * Generator and checksum as in IxmpAdd.lean (fixture `ixmp-add`).
 */
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* GMP's schoolbook product (gmp-impl.h, not gmp.h); exported by both the shared and the static library. */
void __gmpn_mul_basecase(mp_ptr, mp_srcptr, mp_size_t, mp_srcptr, mp_size_t);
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

static uint64_t low16(const mpz_t r) { return mpz_sgn(r) ? (mpz_getlimbn(r, 0) & 65535) : 0; }

/* op 0..3 on x (na limbs) and y, into r */
static void op_mpz(int op, mpz_t r, const mpz_t x, const mpz_t y, uint64_t na, mpz_t t, mpz_t w) {
  if (op == 0) { mpz_mul(r, x, y); return; }
  if (mpz_sgn(y) == 0) { mpz_set_ui(r, 0); return; }
  unsigned long m = (unsigned long)mpz_getlimbn(y, 0);
  if (op == 1) { mpz_mul_ui(r, x, m); return; }
  if (op == 2) { mpz_set(r, x); mpz_addmul_ui(r, x, m); return; }
  mpz_mul_ui(t, x, m);
  if (mpz_cmp(t, x) <= 0) { mpz_sub(r, x, t); return; }
  mpz_set_ui(w, 0); mpz_setbit(w, 64 * na);
  mpz_sub(r, t, x); mpz_add(r, r, w); mpz_sub_ui(r, r, 1); mpz_fdiv_q(r, r, w); /* beta */
  mpz_mul(r, r, w); mpz_mul_2exp(r, r, 1); mpz_add(r, r, x); mpz_sub(r, r, t);
}

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: ixmp_nmul_gmp OP NA NB SHAPE REPS\n"); return 1; }
  int op = atoi(argv[1]);
  uint64_t na = strtoull(argv[2], NULL, 10), nb = strtoull(argv[3], NULL, 10);
  uint64_t shape = strtoull(argv[4], NULL, 10), kind = shape % 64, seed = shape / 64;
  uint64_t reps = strtoull(argv[5], NULL, 10);
  uint64_t *a = mk(kind / 8, na, state_of(seed, 0));
  uint64_t *a2 = mk(kind / 8, na, state_of(seed, 1));
  uint64_t *b = mk(kind % 8, nb, state_of(seed, 2));
  if (op >= 0 && op <= 3) {
    mpz_t x, x2, y, r, t, w;
    mpz_inits(x, x2, y, r, t, w, NULL);
    to_mpz(x, a, na); to_mpz(x2, a2, na); to_mpz(y, b, nb);
    if (reps == 0) {
      op_mpz(op, r, x, y, na, t, w);
      size_t cnt = 0;
      uint64_t *out = calloc(mpz_size(r) + 1, sizeof(uint64_t));
      mpz_export(out, &cnt, -1, sizeof(uint64_t), 0, 0, r);
      printf("%llu\n", (unsigned long long)checksum(out, cnt));
      return 0;
    }
    uint64_t acc = 0;
    for (uint64_t i = reps; i-- > 0;) {
      op_mpz(op, r, (i % 2 == 0) ? x : x2, y, na, t, w);
      acc += low16(r);
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  if (op >= 110 && op <= 114 && reps > 0) {
    if (na < nb || nb == 0 || na == 0) { fprintf(stderr, "mpn ops need NA >= NB >= 1\n"); return 2; }
    mp_limb_t *rp = calloc(na + nb + 1, sizeof(mp_limb_t));
    mp_limb_t m = b[0];
    uint64_t acc = 0;
    for (uint64_t i = reps; i-- > 0;) {
      const mp_limb_t *x = (const mp_limb_t *)((i % 2 == 0) ? a : a2);
      if (op == 110) mpn_mul(rp, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb);
      else if (op == 114) __gmpn_mul_basecase(rp, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb);
      else if (op == 111) rp[na] = mpn_mul_1(rp, x, (mp_size_t)na, m);
      else {
        memcpy(rp, x, na * sizeof(*rp));
        if (op == 112) rp[na] = mpn_addmul_1(rp, x, (mp_size_t)na, m);
        else rp[na] = mpn_submul_1(rp, x, (mp_size_t)na, m);
      }
      acc += rp[0] & 65535;
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  fprintf(stderr, "bad op %d\n", op);
  return 2;
}

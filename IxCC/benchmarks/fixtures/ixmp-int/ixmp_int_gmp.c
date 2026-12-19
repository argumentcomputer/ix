/*
 * IxMP fixture `ixmp-int`: the GMP twin (lane A).
 *
 *     ixmp_int_gmp OP NA NB SHAPE REPS
 *
 * The same computation as IxmpInt.lean and IxmpIntNat.lean (same operands, signs and output) with
 * GMP's mpz: OP = 64 * S + BASE, signs as in IxmpInt.lean; BASE 0 and 15 mpz_add, 1 and 16 mpz_sub, 2 and 17 mpz_mul,
 * 3 mpz_neg, 4 mpz_abs, 5 mpz_cmp, 6 equality, 7 <, 8 <=, 9 the small natural v as an integer,
 * 10 -(v + 1), 11 max(a, 0), 12 a >= 0, 13 |a| + |b|, 14 |a| * |b|, 18 a ^ k (k = the small natural of b, mod 5),
 * 19..26 the divisions (run_div).
 * REPS = 0 prints the result's hash (an integer: the magnitude's hash with the sign in the low bit);
 * REPS > 0 prints the sum of the timing observations over REPS operations, alternating a with a2.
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


static void to_mpz(mpz_t z, const uint64_t *l, uint64_t n) {
  mpz_import(z, n, -1, sizeof(uint64_t), 0, 0, l);
}

static uint64_t hash_int(const mpz_t r) {
  size_t n = mpz_size(r);
  uint64_t h = 1469598103934665603ULL ^ (uint64_t)n;
  for (size_t i = 0; i < n; i++) h = (h ^ (uint64_t)mpz_getlimbn(r, i)) * 1099511628211ULL;
  return ((h >> 2) << 1) | (uint64_t)(mpz_sgn(r) < 0);
}

static uint64_t low16_int(const mpz_t r) {
  uint64_t l = mpz_sgn(r) ? (mpz_getlimbn(r, 0) & 65535) : 0;
  return mpz_sgn(r) < 0 ? l + 65536 : l;
}

static int sign_a(uint64_t s, uint64_t ka, uint64_t na) { return s == 0 ? (ka + na) % 2 == 1 : (s == 3 || s == 4); }
static int sign_b(uint64_t s, uint64_t kb, uint64_t nb) { return s == 0 ? (kb + nb) % 2 == 0 : (s == 2 || s == 4); }

/* Whether the run observes for the check (hash) or for timing (low); set in main. */
static int g_obs = 1;

static uint64_t small_of(const mpz_t z) { return mpz_sgn(z) ? ((uint64_t)mpz_getlimbn(z, 0) >> 2) : 0; }

/* The 63-bit hash of a character string, its length included (ixmp-ndiv's). */
static uint64_t char_hash(const char *s) {
  size_t n = strlen(s);
  uint64_t h = 1469598103934665603ULL ^ (uint64_t)n;
  for (size_t i = 0; i < n; i++) h = (h ^ (uint64_t)(unsigned char)s[i]) * 1099511628211ULL;
  return h >> 1;
}

static uint64_t char_low(const char *s) {
  size_t n = strlen(s);
  return (uint64_t)n + (n ? (uint64_t)(unsigned char)s[n - 1] : (uint64_t)'0');
}

/* The rest of the table (BASE 27..35). */
static int run_more(int base, mpz_t r, const mpz_t x, const mpz_t y, uint64_t *v) {
  switch (base) {
  case 27: mpz_set_si(r, mpz_sgn(x)); return 0;
  case 28: mpz_com(r, x); return 0;
  case 29: mpz_fdiv_q_2exp(r, x, small_of(y) % 130); return 0;
  case 30: mpz_mul_2exp(r, x, small_of(y) % 130); return 0;
  case 31: mpz_gcd(r, x, y); return 0;
  case 32: mpz_lcm(r, x, y); return 0;
  case 33: if (mpz_sgn(x) < 0) { *v = 1; return 1; } mpz_set(r, x); return 0;
  case 34: { char *s = mpz_get_str(NULL, 10, x); *v = g_obs ? char_hash(s) : char_low(s); free(s); return 1; }
  default: if (mpz_sgn(y) == 0) mpz_set_ui(r, 0); else { mpz_mul(r, x, y); mpz_divexact(r, r, y); } return 0;
  }
}

/* The divisions (BASE 19..26) into r: ediv, emod, tdiv, tmod, fdiv, fmod of x by y; bdiv, bmod of x by |y|.
 * A zero divisor gives 0 for the quotients and x for the remainders (Lean's convention). */
static int run_div(int base, mpz_t r, const mpz_t x, const mpz_t y) {
  int quot = base == 19 || base == 21 || base == 23 || base == 25;
  if (mpz_sgn(y) == 0) { if (quot) mpz_set_ui(r, 0); else mpz_set(r, x); return 0; }
  switch (base) {
  case 19: if (mpz_sgn(y) > 0) mpz_fdiv_q(r, x, y); else mpz_cdiv_q(r, x, y); break;
  case 20: mpz_mod(r, x, y); break;
  case 21: mpz_tdiv_q(r, x, y); break;
  case 22: mpz_tdiv_r(r, x, y); break;
  case 23: mpz_fdiv_q(r, x, y); break;
  case 24: mpz_fdiv_r(r, x, y); break;
  default: {
    mpz_t m, q, rr, t;
    mpz_inits(m, q, rr, t, NULL);
    mpz_abs(m, y);
    mpz_fdiv_qr(q, rr, x, m);
    mpz_mul_2exp(t, rr, 1);
    int lt = mpz_cmp(t, m) < 0;
    if (base == 25) { if (lt) mpz_set(r, q); else mpz_add_ui(r, q, 1); }
    else { if (lt) mpz_set(r, rr); else mpz_sub(r, rr, m); }
    mpz_clears(m, q, rr, t, NULL);
  }
  }
  return 0;
}

/* The pairs (BASE 36..39), both results of one division: tdiv/tmod, ediv/emod, fdiv/fmod of x by y,
 * bdiv/bmod of x by |y|, observed as the sum of the two observations, each below 2^62. */
static int run_pair(int base, const mpz_t x, const mpz_t y, uint64_t *v) {
  mpz_t q, r, m, t;
  mpz_inits(q, r, m, t, NULL);
  if (mpz_sgn(y) == 0) { mpz_set_ui(q, 0); mpz_set(r, x); }
  else if (base == 36) mpz_tdiv_qr(q, r, x, y);
  else if (base == 38) mpz_fdiv_qr(q, r, x, y);
  else {
    mpz_abs(m, y);
    mpz_fdiv_qr(q, r, x, m);
    if (base == 37) { if (mpz_sgn(y) < 0) mpz_neg(q, q); }
    else {
      mpz_mul_2exp(t, r, 1);
      if (mpz_cmp(t, m) >= 0) { mpz_add_ui(q, q, 1); mpz_sub(r, r, m); }
    }
  }
  uint64_t k = (1ULL << 62) - 1;
  *v = g_obs ? (hash_int(q) & k) + (hash_int(r) & k) : (low16_int(q) & k) + (low16_int(r) & k);
  mpz_clears(q, r, m, t, NULL);
  return 1;
}

/* The operation BASE on x, y into r; returns 1 and sets *v for a scalar result. */
static int run(int base, mpz_t r, const mpz_t x, const mpz_t y, uint64_t *v) {
  switch (base) {
  case 0: mpz_add(r, x, y); return 0;
  case 1: mpz_sub(r, x, y); return 0;
  case 2: mpz_mul(r, x, y); return 0;
  case 3: mpz_neg(r, x); return 0;
  case 4: mpz_abs(r, x); return 0;
  case 5: { int c = mpz_cmp(x, y); *v = c < 0 ? 0 : (c == 0 ? 1 : 2); return 1; }
  case 6: *v = mpz_cmp(x, y) == 0; return 1;
  case 7: *v = mpz_cmp(x, y) < 0; return 1;
  case 8: *v = mpz_cmp(x, y) <= 0; return 1;
  case 9: case 10: {
    uint64_t s = mpz_sgn(x) ? ((uint64_t)mpz_getlimbn(x, 0) >> 2) : 0;
    mpz_set_ui(r, s);
    if (base == 10) { mpz_add_ui(r, r, 1); mpz_neg(r, r); }
    return 0;
  }
  case 11: if (mpz_sgn(x) < 0) mpz_set_ui(r, 0); else mpz_set(r, x); return 0;
  case 12: *v = mpz_sgn(x) >= 0; return 1;
  case 13: { mpz_t ax, ay; mpz_inits(ax, ay, NULL); mpz_abs(ax, x); mpz_abs(ay, y); mpz_add(r, ax, ay); mpz_clears(ax, ay, NULL); return 0; }
  case 14: { mpz_t ax, ay; mpz_inits(ax, ay, NULL); mpz_abs(ax, x); mpz_abs(ay, y); mpz_mul(r, ax, ay); mpz_clears(ax, ay, NULL); return 0; }
  case 18: { uint64_t k = mpz_sgn(y) ? ((uint64_t)mpz_getlimbn(y, 0) >> 2) % 5 : 0; mpz_pow_ui(r, x, k); return 0; }
  case 19: case 20: case 21: case 22: case 23: case 24: case 25: case 26: return run_div(base, r, x, y);
  case 27: case 28: case 29: case 30: case 31: case 32: case 33: case 34: case 35: return run_more(base, r, x, y, v);
  case 36: case 37: case 38: case 39: return run_pair(base, x, y, v);
  default: fprintf(stderr, "bad op\n"); exit(2);
  }
}

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: ixmp_int_gmp OP NA NB SHAPE REPS\n"); return 1; }
  int op = atoi(argv[1]);
  uint64_t na = strtoull(argv[2], NULL, 10), nb = strtoull(argv[3], NULL, 10);
  uint64_t shape = strtoull(argv[4], NULL, 10), kind = shape % 64, seed = shape / 64;
  uint64_t reps = strtoull(argv[5], NULL, 10);
  if (op < 0 || op >= 320) { fprintf(stderr, "bad op %d\n", op); return 2; }
  uint64_t s = (uint64_t)op / 64;
  int base = op % 64;
  if (base >= 15 && base <= 17) base -= 15;
  uint64_t *a = mk(kind / 8, na, state_of(seed, 0));
  uint64_t *a2 = mk(kind / 8, na, state_of(seed, 1));
  uint64_t *b = mk(kind % 8, nb, state_of(seed, 2));
  mpz_t x, x2, y, r;
  mpz_inits(x, x2, y, r, NULL);
  to_mpz(x, a, na); to_mpz(x2, a2, na); to_mpz(y, b, nb);
  if (sign_a(s, kind / 8, na)) { mpz_neg(x, x); mpz_neg(x2, x2); }
  if (sign_b(s, kind % 8, nb)) mpz_neg(y, y);
  uint64_t v = 0;
  g_obs = reps == 0;
  if (reps == 0) {
    if (run(base, r, x, y, &v)) printf("%llu\n", (unsigned long long)v);
    else printf("%llu\n", (unsigned long long)hash_int(r));
    return 0;
  }
  uint64_t acc = 0;
  for (uint64_t i = reps; i-- > 0;) {
    if (run(base, r, (i % 2 == 0) ? x : x2, y, &v)) acc += v;
    else acc += low16_int(r);
  }
  printf("%llu\n", (unsigned long long)acc);
  return 0;
}

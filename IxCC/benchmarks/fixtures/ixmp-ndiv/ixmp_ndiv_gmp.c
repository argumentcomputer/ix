/*
 * IxMP fixture `ixmp-ndiv`: the GMP twin (lane M).
 *
 *     ixmp_ndiv_gmp OP NA NB SHAPE REPS
 *
 * The same computation as IxmpNdiv.lean and IxmpNdivNat.lean (same operands, same output). With
 * d = (b mod 2^64) | 2^63: OP 0 the NA quotient limbs of a / d then the remainder (mpn_divrem_1),
 * OP 1 the decimal digits of a (mpz_get_str; a 63-bit hash of the character codes, per repetition
 * the number of digits plus the code of the last one), OP 2, 3 and 6 a + b (mpz_add), OP 4, 5 and 7
 * a - b truncated at 0 (mpz_sub). Raw kernels for timing (REPS > 0 only): OP 120 mpn_divrem_1,
 * 121 mpn_get_str (on a copy), 122 mpn_add (NA >= NB), 123 mpn_sub (NA >= NB).
 * REPS = 0 prints the checksum of the result's canonical limbs (op 1: the hash); REPS > 0 prints the
 * sum over REPS operations, alternating a with a2, of the low 16 bits of the result's least
 * significant limb (op 1: the number of digits plus the last code).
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

static uint64_t mpz_checksum(const mpz_t r) {
  size_t cnt = 0;
  uint64_t *out = calloc(mpz_size(r) + 1, sizeof(uint64_t));
  mpz_export(out, &cnt, -1, sizeof(uint64_t), 0, 0, r);
  uint64_t h = checksum(out, cnt);
  free(out);
  return h;
}

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: ixmp_ndiv_gmp OP NA NB SHAPE REPS\n"); return 1; }
  int op = atoi(argv[1]);
  uint64_t na = strtoull(argv[2], NULL, 10), nb = strtoull(argv[3], NULL, 10);
  uint64_t shape = strtoull(argv[4], NULL, 10), kind = shape % 64, seed = shape / 64;
  uint64_t reps = strtoull(argv[5], NULL, 10);
  uint64_t *a = mk(kind / 8, na, state_of(seed, 0));
  uint64_t *a2 = mk(kind / 8, na, state_of(seed, 1));
  uint64_t *b = mk(kind % 8, nb, state_of(seed, 2));
  mp_limb_t d = (mp_limb_t)((nb ? b[0] : 0) | (1ULL << 63));
  mp_limb_t *q = calloc(na + 2, sizeof(mp_limb_t));
  uint64_t acc = 0;
  if (op == 0) {
    if (reps == 0) {
      mp_limb_t r = na ? mpn_divrem_1(q, 0, (const mp_limb_t *)a, (mp_size_t)na, d) : 0;
      q[na] = r;
      printf("%llu\n", (unsigned long long)checksum(q, na + 1));
      return 0;
    }
    for (uint64_t i = reps; i-- > 0;) {
      const mp_limb_t *x = (const mp_limb_t *)((i % 2 == 0) ? a : a2);
      if (na) mpn_divrem_1(q, 0, x, (mp_size_t)na, d);
      acc += na ? (q[0] & 65535) : 0;
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  if (op >= 1 && op <= 7) {
    mpz_t x, x2, y, r;
    mpz_inits(x, x2, y, r, NULL);
    to_mpz(x, a, na); to_mpz(x2, a2, na); to_mpz(y, b, nb);
    if (reps == 0) {
      if (op == 1) {
        char *s = mpz_get_str(NULL, 10, x);
        printf("%llu\n", (unsigned long long)char_hash(s));
        return 0;
      }
      if (op <= 3 || op == 6) mpz_add(r, x, y);
      else { mpz_sub(r, x, y); if (mpz_sgn(r) < 0) mpz_set_ui(r, 0); }
      printf("%llu\n", (unsigned long long)mpz_checksum(r));
      return 0;
    }
    for (uint64_t i = reps; i-- > 0;) {
      mpz_srcptr xi = (i % 2 == 0) ? x : x2;
      if (op == 1) {
        char *s = mpz_get_str(NULL, 10, xi);
        acc += char_low(s);
        free(s);
        continue;
      }
      if (op <= 3 || op == 6) mpz_add(r, xi, y);
      else { mpz_sub(r, xi, y); if (mpz_sgn(r) < 0) mpz_set_ui(r, 0); }
      acc += mpz_sgn(r) ? (mpz_getlimbn(r, 0) & 65535) : 0;
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  if (op >= 120 && op <= 123 && reps > 0) {
    if (na == 0 || (op >= 122 && (na < nb || nb == 0))) { fprintf(stderr, "bad sizes\n"); return 2; }
    mp_limb_t *t = calloc(na + 2, sizeof(mp_limb_t));
    unsigned char *str = malloc(20 * na + 2);
    for (uint64_t i = reps; i-- > 0;) {
      const mp_limb_t *x = (const mp_limb_t *)((i % 2 == 0) ? a : a2);
      if (op == 120) { mpn_divrem_1(q, 0, x, (mp_size_t)na, d); acc += q[0] & 65535; }
      else if (op == 121) {
        memcpy(t, x, na * sizeof(mp_limb_t));
        size_t len = mpn_get_str(str, 10, t, (mp_size_t)na);
        acc += len + (len ? (uint64_t)str[len - 1] + '0' : (uint64_t)'0');
      }
      else if (op == 122) { q[na] = mpn_add(q, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb); acc += q[0] & 65535; }
      else { mpn_sub(q, x, (mp_size_t)na, (const mp_limb_t *)b, (mp_size_t)nb); acc += q[0] & 65535; }
    }
    printf("%llu\n", (unsigned long long)acc);
    return 0;
  }
  fprintf(stderr, "bad op %d\n", op);
  return 2;
}

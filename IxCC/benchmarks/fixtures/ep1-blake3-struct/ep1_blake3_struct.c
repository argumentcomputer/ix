/* EP1 ep1-blake3-struct: C twin of Ep1Blake3Struct.lean. The compression
 * function is the portable scalar one of the K4 twin (blake3/blake3.c), which
 * matches the official BLAKE3 test vectors. It runs n compressions of the
 * 64-byte block 0, 1, ..., 63, chaining the output into the next cv, with the
 * counter 0, 1, ..., n - 1, block length 64 and flags 11, then prints the XOR
 * of the eight words of the final chaining value. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const uint32_t IV[8] = {
  0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
  0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

static const uint8_t MSG_SCHED[7][16] = {
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
  {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
  {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1},
  {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
  {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4},
  {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
  {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}
};

static inline uint32_t rotr32(uint32_t w, unsigned c) {
  return (w >> c) | (w << (32u - c));
}

static inline void g(uint32_t st[16], size_t a, size_t b, size_t c, size_t d,
                     uint32_t mx, uint32_t my) {
  st[a] = st[a] + st[b] + mx;
  st[d] = rotr32(st[d] ^ st[a], 16);
  st[c] = st[c] + st[d];
  st[b] = rotr32(st[b] ^ st[c], 12);
  st[a] = st[a] + st[b] + my;
  st[d] = rotr32(st[d] ^ st[a], 8);
  st[c] = st[c] + st[d];
  st[b] = rotr32(st[b] ^ st[c], 7);
}

static void compress(const uint32_t cv[8], const uint32_t msg[16],
                     uint64_t counter, uint32_t block_len, uint32_t flags,
                     uint32_t out[8]) {
  uint32_t st[16];
  for (int i = 0; i < 8; i++) st[i] = cv[i];
  st[8] = IV[0];
  st[9] = IV[1];
  st[10] = IV[2];
  st[11] = IV[3];
  st[12] = (uint32_t)counter;
  st[13] = (uint32_t)(counter >> 32);
  st[14] = block_len;
  st[15] = flags;
  for (int r = 0; r < 7; r++) {
    const uint8_t *s = MSG_SCHED[r];
    g(st, 0, 4, 8, 12, msg[s[0]], msg[s[1]]);
    g(st, 1, 5, 9, 13, msg[s[2]], msg[s[3]]);
    g(st, 2, 6, 10, 14, msg[s[4]], msg[s[5]]);
    g(st, 3, 7, 11, 15, msg[s[6]], msg[s[7]]);
    g(st, 0, 5, 10, 15, msg[s[8]], msg[s[9]]);
    g(st, 1, 6, 11, 12, msg[s[10]], msg[s[11]]);
    g(st, 2, 7, 8, 13, msg[s[12]], msg[s[13]]);
    g(st, 3, 4, 9, 14, msg[s[14]], msg[s[15]]);
  }
  for (int i = 0; i < 8; i++) out[i] = st[i] ^ st[i + 8];
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: ep1-blake3-struct N\n");
    return 1;
  }
  uint64_t n = strtoull(argv[1], NULL, 10);
  uint32_t msg[16];
  for (int k = 0; k < 16; k++) {
    uint32_t b = (uint32_t)(4 * k);
    msg[k] = b | ((b + 1) << 8) | ((b + 2) << 16) | ((b + 3) << 24);
  }
  uint32_t cv[8], next[8];
  for (int i = 0; i < 8; i++) cv[i] = IV[i];
  for (uint64_t c = 0; c < n; c++) {
    compress(cv, msg, c, 64, 11, next);
    for (int i = 0; i < 8; i++) cv[i] = next[i];
  }
  uint32_t x = 0;
  for (int i = 0; i < 8; i++) x ^= cv[i];
  printf("%" PRIu32 "\n", x);
  return 0;
}

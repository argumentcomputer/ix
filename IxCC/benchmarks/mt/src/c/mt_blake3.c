#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static void block_words(const uint8_t *buf, size_t len, uint32_t out[16]) {
  uint8_t tmp[64];
  if (len == 64) {
    for (int i = 0; i < 16; i++) {
      out[i] = (uint32_t)buf[4 * i]
             | ((uint32_t)buf[4 * i + 1] << 8)
             | ((uint32_t)buf[4 * i + 2] << 16)
             | ((uint32_t)buf[4 * i + 3] << 24);
    }
  } else {
    memset(tmp, 0, 64);
    if (len > 0) memcpy(tmp, buf, len);
    for (int i = 0; i < 16; i++) {
      out[i] = (uint32_t)tmp[4 * i]
             | ((uint32_t)tmp[4 * i + 1] << 8)
             | ((uint32_t)tmp[4 * i + 2] << 16)
             | ((uint32_t)tmp[4 * i + 3] << 24);
    }
  }
}

typedef struct {
  uint32_t cv[8];
  uint32_t block[16];
  uint32_t block_len;
  uint64_t counter;
  uint32_t flags;
} Output;

static void chaining_value(const Output *o, uint32_t out[8]) {
  compress(o->cv, o->block, o->counter, o->block_len, o->flags, out);
}

static void chunk_output(const uint8_t *buf, size_t len, uint64_t counter, Output *out) {
  uint32_t cv[8];
  memcpy(cv, IV, sizeof(cv));
  int is_start = 1;
  size_t off = 0;
  while (len - off > 64) {
    uint32_t words[16];
    block_words(buf + off, 64, words);
    uint32_t next[8];
    compress(cv, words, counter, 64, is_start ? 1u : 0u, next);
    memcpy(cv, next, sizeof(cv));
    is_start = 0;
    off += 64;
  }
  memcpy(out->cv, cv, sizeof(cv));
  block_words(buf + off, len - off, out->block);
  out->block_len = (uint32_t)(len - off);
  out->counter = counter;
  out->flags = (is_start ? 1u : 0u) | 2u;
}

static size_t largest_pow2_lt(size_t n) {
  size_t p = 1;
  while (p * 2 < n) p *= 2;
  return p;
}

static void subtree(const uint8_t *buf, size_t len, uint64_t counter, Output *out) {
  if (len <= 1024) {
    chunk_output(buf, len, counter, out);
    return;
  }
  size_t split = largest_pow2_lt(len);
  Output left, right;
  subtree(buf, split, counter, &left);
  subtree(buf + split, len - split, counter + (uint64_t)(split / 1024), &right);
  memcpy(out->cv, IV, sizeof(IV));
  chaining_value(&left, out->block);
  chaining_value(&right, out->block + 8);
  out->block_len = 64;
  out->counter = 0;
  out->flags = 4u;
}

#define SUBTREE_BYTES 65536ULL
#define SUBTREE_CHUNKS 64ULL

static uint64_t worker(uint64_t n_threads, uint64_t tid, uint64_t n_subtrees) {
  uint64_t lo = (n_subtrees * tid) / n_threads;
  uint64_t hi = (n_subtrees * (tid + 1)) / n_threads;
  uint8_t *buf = (uint8_t *)malloc(SUBTREE_BYTES);
  if (!buf) abort();

  uint64_t acc = 0;
  for (uint64_t s = lo; s < hi; s++) {
    uint64_t base_byte = s * SUBTREE_BYTES;
    for (uint64_t j = 0; j < SUBTREE_BYTES; j++) {
      buf[j] = (uint8_t)((base_byte + j) % 251ULL);
    }
    Output out;
    subtree(buf, SUBTREE_BYTES, s * SUBTREE_CHUNKS, &out);
    uint32_t cv[8];
    chaining_value(&out, cv);
    uint32_t fold = cv[0] ^ cv[1] ^ cv[2] ^ cv[3] ^ cv[4] ^ cv[5] ^ cv[6] ^ cv[7];
    acc += (uint64_t)fold;
  }
  free(buf);
  return acc;
}

typedef struct {
  uint64_t n_threads;
  uint64_t tid;
  uint64_t arg;
  uint64_t result;
} ThreadArg;

static void *thread_fn(void *p) {
  ThreadArg *a = (ThreadArg *)p;
  a->result = worker(a->n_threads, a->tid, a->arg);
  return NULL;
}

int main(int argc, char **argv) {
  if (argc != 3) {
    fprintf(stderr, "usage: mt-blake3 T SUBTREES_64K\n");
    return 1;
  }
  uint64_t n_threads = strtoull(argv[1], NULL, 10);
  uint64_t arg = strtoull(argv[2], NULL, 10);
  if (n_threads < 1 || n_threads > 256) return 2;

  pthread_t threads[256];
  ThreadArg args[256];
  for (uint64_t t = 1; t < n_threads; t++) {
    args[t].n_threads = n_threads;
    args[t].tid = t;
    args[t].arg = arg;
    args[t].result = 0;
    if (pthread_create(&threads[t], NULL, thread_fn, &args[t]) != 0) abort();
  }
  uint64_t total = worker(n_threads, 0, arg);
  for (uint64_t t = 1; t < n_threads; t++) {
    if (pthread_join(threads[t], NULL) != 0) abort();
    total += args[t].result;
  }
  printf("%" PRIu64 "\n", total);
  return 0;
}

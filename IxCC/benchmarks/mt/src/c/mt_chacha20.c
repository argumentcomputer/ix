#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static inline uint32_t rotl32(uint32_t x, uint32_t c) {
  return (x << c) | (x >> (32u - c));
}

static inline void qr(uint32_t st[16], int a, int b, int c, int d) {
  uint32_t va = st[a], vb = st[b], vc = st[c], vd = st[d];
  va += vb; vd = rotl32(vd ^ va, 16);
  vc += vd; vb = rotl32(vb ^ vc, 12);
  va += vb; vd = rotl32(vd ^ va, 8);
  vc += vd; vb = rotl32(vb ^ vc, 7);
  st[a] = va; st[b] = vb; st[c] = vc; st[d] = vd;
}

static void chacha_block(uint32_t out[16], uint32_t counter) {
  static const uint32_t init[16] = {
    0x61707865u, 0x3320646eu, 0x79622d32u, 0x6b206574u,
    0x03020100u, 0x07060504u, 0x0b0a0908u, 0x0f0e0d0cu,
    0x13121110u, 0x17161514u, 0x1b1a1918u, 0x1f1e1d1cu,
    0u,          0x00000000u, 0x4a000000u, 0x00000000u
  };
  uint32_t st[16];
  for (int i = 0; i < 16; i++) st[i] = init[i];
  st[12] = counter;
  for (int r = 0; r < 10; r++) {
    qr(st, 0, 4, 8, 12);
    qr(st, 1, 5, 9, 13);
    qr(st, 2, 6, 10, 14);
    qr(st, 3, 7, 11, 15);
    qr(st, 0, 5, 10, 15);
    qr(st, 1, 6, 11, 12);
    qr(st, 2, 7, 8, 13);
    qr(st, 3, 4, 9, 14);
  }
  for (int i = 0; i < 16; i++) {
    out[i] = st[i] + (i == 12 ? counter : init[i]);
  }
}

#define CHUNK_BYTES 65536ULL
#define CHUNK_BLOCKS 1024ULL

static uint64_t worker(uint64_t n_threads, uint64_t tid, uint64_t n_chunks) {
  uint64_t lo = (n_chunks * tid) / n_threads;
  uint64_t hi = (n_chunks * (tid + 1)) / n_threads;
  uint8_t *buf = (uint8_t *)malloc(CHUNK_BYTES);
  if (!buf) abort();

  uint64_t acc = 0;
  uint32_t ks[16];
  for (uint64_t c = lo; c < hi; c++) {
    uint64_t base_byte = c * CHUNK_BYTES;
    for (uint64_t j = 0; j < CHUNK_BYTES; j++) {
      buf[j] = (uint8_t)(((base_byte + j) * 31ULL + 17ULL) & 0xffULL);
    }
    uint64_t base_block = c * CHUNK_BLOCKS;
    for (uint64_t b = 0; b < CHUNK_BLOCKS; b++) {
      chacha_block(ks, (uint32_t)(base_block + b + 1));
      size_t off = (size_t)b * 64;
      for (int w = 0; w < 16; w++) {
        uint32_t word = ks[w];
        size_t base = off + (size_t)w * 4;
        buf[base]     ^= (uint8_t)(word & 0xffu);
        buf[base + 1] ^= (uint8_t)((word >> 8) & 0xffu);
        buf[base + 2] ^= (uint8_t)((word >> 16) & 0xffu);
        buf[base + 3] ^= (uint8_t)((word >> 24) & 0xffu);
      }
    }
    uint64_t h = 0;
    for (uint64_t j = 0; j < CHUNK_BYTES; j++) {
      h = (h * 131ULL + buf[j]) % 1000000007ULL;
    }
    acc += h;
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
    fprintf(stderr, "usage: mt-chacha20 T CHUNKS_64K\n");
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

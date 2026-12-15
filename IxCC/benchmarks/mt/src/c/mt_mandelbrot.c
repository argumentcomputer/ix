#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define S_VAL 16777216LL
#define HALF3 25165824LL
#define LIMIT (4LL * S_VAL)
#define DIV23 (1LL << 23)

static inline uint64_t mandel_iter(int64_t cr, int64_t ci) {
  int64_t zr = 0, zi = 0;
  for (int k = 0; k < 50; k++) {
    int64_t zr2 = (zr * zr) >> 24;
    int64_t zi2 = (zi * zi) >> 24;
    if (zr2 + zi2 > LIMIT) return 0;
    int64_t nzi = (zr * zi) / DIV23 + ci;
    int64_t nzr = zr2 - zi2 + cr;
    zr = nzr;
    zi = nzi;
  }
  return 1;
}

static uint64_t worker(uint64_t n_threads, uint64_t tid, uint64_t n) {
  uint64_t acc = 0;
  for (uint64_t row = tid; row < n; row += n_threads) {
    int64_t ci = (int64_t)((2ULL * row * (uint64_t)S_VAL) / n) - S_VAL;
    uint64_t row_count = 0;
    for (uint64_t col = 0; col < n; col++) {
      int64_t cr = (int64_t)((2ULL * col * (uint64_t)S_VAL) / n) - HALF3;
      row_count += mandel_iter(cr, ci);
    }
    acc += row_count;
  }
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
    fprintf(stderr, "usage: mt-mandelbrot T N\n");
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

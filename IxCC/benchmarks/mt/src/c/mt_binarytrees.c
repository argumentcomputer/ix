#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Node {
  struct Node *left;
  struct Node *right;
} Node;

static Node *make_tree(uint32_t n, uint32_t d) {
  Node *p = (Node *)malloc(sizeof(Node));
  if (!p) abort();
  if (d == 0) {
    p->left = NULL;
    p->right = NULL;
  } else {
    p->left = make_tree(n, d - 1);
    p->right = make_tree(n + 1, d - 1);
  }
  return p;
}

static uint64_t check_tree(const Node *t) {
  if (!t) return 0;
  return 1 + check_tree(t->left) + check_tree(t->right);
}

static void free_tree(Node *t) {
  if (!t) return;
  free_tree(t->left);
  free_tree(t->right);
  free(t);
}

static uint64_t worker(uint64_t n_threads, uint64_t tid, uint64_t arg) {
  const uint32_t min_n = 4;
  uint32_t max_n = (uint32_t)(arg < 6 ? 6 : arg);
  uint32_t stretch_n = max_n + 1;
  uint64_t acc = 0;

  if (tid == 0) {
    Node *stretch = make_tree(stretch_n, stretch_n);
    acc += check_tree(stretch);
    free_tree(stretch);
  }

  int has_long = (n_threads == 1 && tid == 0) || (n_threads > 1 && tid == 1);
  Node *long_lived = NULL;
  if (has_long) {
    long_lived = make_tree(max_n, max_n);
  }

  for (uint32_t d = min_n; d <= max_n; d += 2) {
    uint64_t iters = 1ULL << (max_n - d + min_n);
    uint64_t lo = (iters * tid) / n_threads;
    uint64_t hi = (iters * (tid + 1)) / n_threads;
    for (uint64_t k = lo; k < hi; k++) {
      Node *t = make_tree(d, d);
      acc += check_tree(t);
      free_tree(t);
    }
  }

  if (has_long) {
    acc += check_tree(long_lived);
    free_tree(long_lived);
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
    fprintf(stderr, "usage: mt-binarytrees T N\n");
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

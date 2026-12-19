#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct IntNode {
  uint32_t rc;
  int32_t head;
  struct IntNode *tail;
} IntNode;

typedef struct SolNode {
  uint32_t rc;
  IntNode *head;
  struct SolNode *tail;
} SolNode;

static IntNode *alloc_int(int32_t hd, IntNode *tl) {
  IntNode *p = (IntNode *)malloc(sizeof(IntNode));
  if (!p) abort();
  p->rc = 1;
  p->head = hd;
  p->tail = tl;
  return p;
}

static SolNode *alloc_sol(IntNode *hd, SolNode *tl, SolNode *reuse) {
  SolNode *p = reuse;
  if (!p) {
    p = (SolNode *)malloc(sizeof(SolNode));
    if (!p) abort();
  }
  p->rc = 1;
  p->head = hd;
  p->tail = tl;
  return p;
}

static IntNode *inc_int(IntNode *p) {
  if (p) p->rc++;
  return p;
}

static void dec_int(IntNode *p) {
  while (p) {
    if (p->rc > 1) {
      p->rc--;
      return;
    }
    IntNode *next = p->tail;
    free(p);
    p = next;
  }
}

static void dec_sol(SolNode *p) {
  while (p) {
    if (p->rc > 1) {
      p->rc--;
      return;
    }
    IntNode *hd = p->head;
    SolNode *next = p->tail;
    free(p);
    dec_int(hd);
    p = next;
  }
}

static uint64_t sol_len(const SolNode *xs) {
  uint64_t n = 0;
  while (xs) {
    n++;
    xs = xs->tail;
  }
  return n;
}

static bool safe(int32_t queen, const IntNode *xs) {
  const IntNode *cur = xs;
  int32_t diag = 1;
  while (cur) {
    int32_t q = cur->head;
    if (queen == q || queen == (q + diag) || queen == (q - diag)) return false;
    diag++;
    cur = cur->tail;
  }
  return true;
}

static SolNode *append_safe(int32_t k, IntNode *soln, SolNode *solns, SolNode *reuse) {
  SolNode *acc = solns;
  int32_t n = k;
  while (n > 0) {
    if (safe(n, soln)) {
      acc = alloc_sol(alloc_int(n, inc_int(soln)), acc, reuse);
      reuse = NULL;
    }
    n--;
  }
  if (reuse) free(reuse);
  return acc;
}

static SolNode *extend(int32_t n, SolNode *solns) {
  SolNode *acc = NULL;
  SolNode *cur = solns;
  while (cur) {
    if (cur->rc == 1) {
      IntNode *hd = cur->head;
      SolNode *tl = cur->tail;
      acc = append_safe(n, hd, acc, cur);
      dec_int(hd);
      cur = tl;
    } else {
      cur->rc--;
      IntNode *hd = cur->head;
      SolNode *tl = cur->tail;
      acc = append_safe(n, hd, acc, NULL);
      cur = tl;
    }
  }
  return acc;
}

static uint64_t worker(uint64_t n_threads, uint64_t tid, uint64_t arg) {
  int32_t n = (int32_t)arg;
  if (n <= 1) return (tid == 0) ? 1 : 0;

  uint64_t acc = 0;
  uint64_t task_idx = 0;
  for (int32_t r0 = 1; r0 <= n; r0++) {
    for (int32_t r1 = 1; r1 <= n; r1++) {
      if (r1 == r0 || r1 == r0 + 1 || r1 == r0 - 1) continue;
      if (task_idx % n_threads == tid) {
        IntNode *prefix = alloc_int(r1, alloc_int(r0, NULL));
        SolNode *solns = alloc_sol(prefix, NULL, NULL);
        for (int32_t step = 0; step < n - 2; step++) {
          solns = extend(n, solns);
        }
        acc += sol_len(solns);
        dec_sol(solns);
      }
      task_idx++;
    }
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
    fprintf(stderr, "usage: mt-nqueens T N\n");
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

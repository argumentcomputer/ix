/*
 * IxCC benchmark twin, pure C99 (CompCert-compatible): fixture `nqueens` (rung K2).
 *
 * Ports IxCC/benchmarks/fixtures/nqueens/NQueens.lean and nqueens_rc.cpp:
 * single-threaded non-atomic intrusive reference counting with Perceus-style
 * in-place unique-cell reuse and deterministic deallocation of all dead
 * sub-solutions (zero memory leaks).
 *
 * Numeric domain: int32_t / uint64_t; test n = 8 (92), bench n = 13 (73712).
 * Build: ccomp -O -fstruct-passing nqueens.c -o nqueens
 *        cc -O2 nqueens.c -o nqueens
 */
#include <inttypes.h>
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
    IntNode *soln = cur->head;
    SolNode *next = cur->tail;
    SolNode *reuse = NULL;
    if (cur->rc == 1) {
      reuse = cur;
    } else {
      inc_int(soln);
      if (next) next->rc++;
      cur->rc--;
    }
    acc = append_safe(n, soln, acc, reuse);
    dec_int(soln);
    cur = next;
  }
  return acc;
}

static SolNode *find_solutions(int32_t n) {
  int32_t k = 0;
  SolNode *acc = alloc_sol(NULL, NULL, NULL);
  while (k < n) {
    acc = extend(n, acc);
    k++;
  }
  return acc;
}

static uint64_t nqueens(int32_t n) {
  SolNode *solns = find_solutions(n);
  uint64_t ans = sol_len(solns);
  dec_sol(solns);
  return ans;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: nqueens N\n");
    return 1;
  }
  char *end = NULL;
  long n = strtol(argv[1], &end, 10);
  if (*end != '\0' || end == argv[1] || n < 0) {
    fprintf(stderr, "usage: nqueens N\n");
    return 1;
  }
  printf("%" PRIu64 "\n", nqueens((int32_t)n));
  return 0;
}

/*
 * K3 `deriv`: pure C99 (CompCert-compatible) twin of Deriv.lean.
 *
 * Uses single-threaded non-atomic intrusive reference counting with
 * deterministic deallocation (zero memory leaks) over the same `Expr` AST
 * and algebraic simplification rules.
 *
 * Build: ccomp -O -fstruct-passing deriv.c -o deriv
 *        cc -O2 deriv.c -o deriv
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
  E_VAL = 0,
  E_VAR = 1,
  E_ADD = 2,
  E_MUL = 3,
  E_POW = 4,
  E_LN  = 5,
  E_INV = 6
};

typedef struct Expr {
  uint32_t rc;
  uint32_t kind;
  uint64_t val;
  struct Expr *a;
  struct Expr *b;
} Expr;

static Expr *alloc_expr(uint32_t kind, uint64_t val, Expr *a, Expr *b) {
  Expr *e = (Expr *)malloc(sizeof(Expr));
  if (!e) abort();
  e->rc = 1;
  e->kind = kind;
  e->val = val;
  e->a = a;
  e->b = b;
  return e;
}

static Expr *inc_expr(Expr *e) {
  if (e) e->rc++;
  return e;
}

static void dec_expr(Expr *e) {
  Expr *stack_buf[64];
  Expr **work = stack_buf;
  size_t cap = 64, len = 0;
  while (e != NULL) {
    if (e->rc > 1) {
      e->rc--;
      if (len == 0) break;
      e = work[--len];
      continue;
    }
    Expr *a = e->a;
    Expr *b = e->b;
    free(e);
    if (a && b) {
      if (len == cap) {
        size_t new_cap = cap * 2;
        if (work == stack_buf) {
          Expr **heap_work = (Expr **)malloc(new_cap * sizeof(Expr *));
          if (!heap_work) abort();
          for (size_t i = 0; i < len; i++) heap_work[i] = stack_buf[i];
          work = heap_work;
        } else {
          Expr **heap_work = (Expr **)realloc(work, new_cap * sizeof(Expr *));
          if (!heap_work) abort();
          work = heap_work;
        }
        cap = new_cap;
      }
      work[len++] = a;
      e = b;
    } else if (a) {
      e = a;
    } else if (b) {
      e = b;
    } else {
      if (len == 0) break;
      e = work[--len];
    }
  }
  if (work != stack_buf) free(work);
}

static Expr *mk_val(uint64_t v) { return alloc_expr(E_VAL, v, NULL, NULL); }
static Expr *mk_var(void) { return alloc_expr(E_VAR, 0, NULL, NULL); }

static Expr *mk_add(Expr *a, Expr *b) {
  if (a->kind == E_VAL && a->val == 0) { dec_expr(a); return b; }
  if (b->kind == E_VAL && b->val == 0) { dec_expr(b); return a; }
  if (a->kind == E_VAL && b->kind == E_VAL) {
    uint64_t v = a->val + b->val;
    dec_expr(a);
    dec_expr(b);
    return mk_val(v);
  }
  return alloc_expr(E_ADD, 0, a, b);
}

static Expr *mk_mul(Expr *a, Expr *b) {
  if (a->kind == E_VAL && a->val == 0) { dec_expr(a); dec_expr(b); return mk_val(0); }
  if (b->kind == E_VAL && b->val == 0) { dec_expr(a); dec_expr(b); return mk_val(0); }
  if (a->kind == E_VAL && a->val == 1) { dec_expr(a); return b; }
  if (b->kind == E_VAL && b->val == 1) { dec_expr(b); return a; }
  if (a->kind == E_VAL && b->kind == E_VAL) {
    uint64_t v = a->val * b->val;
    dec_expr(a);
    dec_expr(b);
    return mk_val(v);
  }
  return alloc_expr(E_MUL, 0, a, b);
}

static Expr *mk_pow(Expr *a, Expr *b) {
  if (b->kind == E_VAL && b->val == 0) { dec_expr(a); dec_expr(b); return mk_val(1); }
  if (b->kind == E_VAL && b->val == 1) { dec_expr(b); return a; }
  if (a->kind == E_VAL && a->val == 0) { dec_expr(a); dec_expr(b); return mk_val(0); }
  if (a->kind == E_VAL && a->val == 1) { dec_expr(a); dec_expr(b); return mk_val(1); }
  return alloc_expr(E_POW, 0, a, b);
}

static Expr *mk_ln(Expr *e) {
  if (e->kind == E_VAL && e->val == 1) { dec_expr(e); return mk_val(0); }
  return alloc_expr(E_LN, 0, e, NULL);
}

static Expr *mk_inv(Expr *e) {
  if (e->kind == E_VAL && e->val == 1) { dec_expr(e); return mk_val(1); }
  return alloc_expr(E_INV, 0, e, NULL);
}

static Expr *deriv(const Expr *e) {
  switch (e->kind) {
    case E_VAL:
      return mk_val(0);
    case E_VAR:
      return mk_val(1);
    case E_ADD:
      return mk_add(deriv(e->a), deriv(e->b));
    case E_MUL: {
      Expr *f = e->a, *g = e->b;
      Expr *df = deriv(f);
      Expr *dg = deriv(g);
      return mk_add(mk_mul(inc_expr(f), dg), mk_mul(inc_expr(g), df));
    }
    case E_POW: {
      Expr *f = e->a, *g = e->b;
      Expr *df = deriv(f);
      Expr *dg = deriv(g);
      Expr *p = mk_pow(inc_expr(f), inc_expr(g));
      Expr *t1 = mk_mul(mk_mul(inc_expr(g), df), mk_inv(inc_expr(f)));
      Expr *t2 = mk_mul(mk_ln(inc_expr(f)), dg);
      return mk_mul(p, mk_add(t1, t2));
    }
    case E_LN: {
      Expr *f = e->a;
      return mk_mul(deriv(f), mk_inv(inc_expr(f)));
    }
    case E_INV: {
      Expr *f = e->a;
      return mk_mul(deriv(f), mk_inv(mk_mul(inc_expr(f), inc_expr(f))));
    }
  }
  abort();
}

static uint64_t count_nodes(const Expr *e) {
  switch (e->kind) {
    case E_VAL:
    case E_VAR:
      return 1;
    case E_LN:
    case E_INV:
      return 1 + count_nodes(e->a);
    default:
      return 1 + count_nodes(e->a) + count_nodes(e->b);
  }
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: deriv N\n");
    return 1;
  }
  char *end = NULL;
  unsigned long long n = strtoull(argv[1], &end, 10);
  if (*end != '\0' || end == argv[1]) {
    fprintf(stderr, "usage: deriv N\n");
    return 1;
  }
  Expr *e = mk_pow(mk_var(), mk_var());
  for (unsigned long long i = 0; i < n; i++) {
    Expr *d = deriv(e);
    dec_expr(e);
    e = d;
  }
  uint64_t ans = count_nodes(e);
  dec_expr(e);
  printf("%" PRIu64 "\n", ans);
  return 0;
}

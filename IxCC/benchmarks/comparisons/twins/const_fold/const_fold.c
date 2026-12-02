/*
 * IxCC benchmark twin, pure C99 (CompCert-compatible): fixture `const_fold` (rung K3).
 *
 * Ports IxCC/benchmarks/fixtures/const_fold/ConstFold.lean and cfold_rc.cpp:
 * single-threaded non-atomic intrusive reference counting with Perceus-style
 * in-place unique-cell reuse across all Expr constructors and iterative
 * release (zero memory leaks).
 *
 * Numeric domain: uint64_t; test n = 15 ("93011 93011"),
 * bench n = 23 ("29607646 29607646").
 * Build: ccomp -O -fstruct-passing const_fold.c -o const_fold
 *        cc -O2 const_fold.c -o const_fold
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
  EXPR_VAL = 0,
  EXPR_VAR = 1,
  EXPR_ADD = 2,
  EXPR_MUL = 3
};

typedef struct Expr {
  uint32_t rc;
  uint32_t kind;
  union {
    uint64_t value;
    struct {
      struct Expr *left;
      struct Expr *right;
    } bin;
  } u;
} Expr;

static Expr *alloc_expr(Expr *reuse) {
  if (reuse) return reuse;
  Expr *e = (Expr *)malloc(sizeof(Expr));
  if (!e) abort();
  return e;
}

static Expr *mk_val(uint64_t v, Expr *reuse) {
  Expr *e = alloc_expr(reuse);
  e->rc = 1;
  e->kind = EXPR_VAL;
  e->u.value = v;
  return e;
}

static Expr *mk_var(uint64_t name, Expr *reuse) {
  Expr *e = alloc_expr(reuse);
  e->rc = 1;
  e->kind = EXPR_VAR;
  e->u.value = name;
  return e;
}

static Expr *mk_bin(uint32_t kind, Expr *l, Expr *r, Expr *reuse) {
  Expr *e = alloc_expr(reuse);
  e->rc = 1;
  e->kind = kind;
  e->u.bin.left = l;
  e->u.bin.right = r;
  return e;
}

static Expr *inc_expr(Expr *e) {
  e->rc++;
  return e;
}

static void dec_expr(Expr *e) {
  size_t cap = 64, len = 0;
  Expr **work = NULL;
  while (e != NULL) {
    if (e->rc > 1) {
      e->rc--;
      if (len == 0) break;
      e = work[--len];
      continue;
    }
    if (e->kind == EXPR_ADD || e->kind == EXPR_MUL) {
      Expr *l = e->u.bin.left;
      Expr *r = e->u.bin.right;
      free(e);
      if (l->kind == EXPR_ADD || l->kind == EXPR_MUL) {
        if (!work) {
          work = (Expr **)malloc(cap * sizeof(Expr *));
          if (!work) abort();
        } else if (len == cap) {
          cap *= 2;
          work = (Expr **)realloc(work, cap * sizeof(Expr *));
          if (!work) abort();
        }
        work[len++] = l;
      } else if (l->rc > 1) {
        l->rc--;
      } else {
        free(l);
      }
      e = r;
    } else {
      free(e);
      if (len == 0) break;
      e = work[--len];
    }
  }
  free(work);
}

static Expr *mk_expr(uint64_t n, uint64_t v) {
  if (n == 0) {
    if (v == 0) return mk_var(1, NULL);
    return mk_val(v, NULL);
  }
  return mk_bin(EXPR_ADD, mk_expr(n - 1, v + 1), mk_expr(n - 1, v == 0 ? 0 : v - 1), NULL);
}

static Expr *append_add(Expr *e1, Expr *e2, Expr *reuse) {
  if (e1->kind == EXPR_ADD) {
    if (e1->rc == 1) {
      e1->u.bin.right = append_add(e1->u.bin.right, e2, reuse);
      return e1;
    } else {
      Expr *l = inc_expr(e1->u.bin.left);
      Expr *r = inc_expr(e1->u.bin.right);
      dec_expr(e1);
      return mk_bin(EXPR_ADD, l, append_add(r, e2, NULL), reuse);
    }
  }
  return mk_bin(EXPR_ADD, e1, e2, reuse);
}

static Expr *append_mul(Expr *e1, Expr *e2, Expr *reuse) {
  if (e1->kind == EXPR_MUL) {
    if (e1->rc == 1) {
      e1->u.bin.right = append_mul(e1->u.bin.right, e2, reuse);
      return e1;
    } else {
      Expr *l = inc_expr(e1->u.bin.left);
      Expr *r = inc_expr(e1->u.bin.right);
      dec_expr(e1);
      return mk_bin(EXPR_MUL, l, append_mul(r, e2, NULL), reuse);
    }
  }
  return mk_bin(EXPR_MUL, e1, e2, reuse);
}

static Expr *reassoc(Expr *e) {
  if (e->kind == EXPR_ADD) {
    Expr *l, *r, *reuse = NULL;
    if (e->rc == 1) {
      l = e->u.bin.left;
      r = e->u.bin.right;
      reuse = e;
    } else {
      l = inc_expr(e->u.bin.left);
      r = inc_expr(e->u.bin.right);
      dec_expr(e);
    }
    return append_add(reassoc(l), reassoc(r), reuse);
  }
  if (e->kind == EXPR_MUL) {
    Expr *l, *r, *reuse = NULL;
    if (e->rc == 1) {
      l = e->u.bin.left;
      r = e->u.bin.right;
      reuse = e;
    } else {
      l = inc_expr(e->u.bin.left);
      r = inc_expr(e->u.bin.right);
      dec_expr(e);
    }
    return append_mul(reassoc(l), reassoc(r), reuse);
  }
  return e;
}

static Expr *const_folding(Expr *e) {
  if (e->kind == EXPR_ADD) {
    Expr *l, *r, *reuse = NULL;
    if (e->rc == 1) {
      l = e->u.bin.left;
      r = e->u.bin.right;
      reuse = e;
    } else {
      l = inc_expr(e->u.bin.left);
      r = inc_expr(e->u.bin.right);
      dec_expr(e);
    }
    Expr *e1 = const_folding(l);
    Expr *e2 = const_folding(r);
    if (e1->kind == EXPR_VAL && e2->kind == EXPR_VAL) {
      uint64_t sum = e1->u.value + e2->u.value;
      dec_expr(e1);
      dec_expr(e2);
      return mk_val(sum, reuse);
    }
    if (e1->kind == EXPR_VAL && e2->kind == EXPR_ADD) {
      Expr *el = e2->u.bin.left;
      Expr *er = e2->u.bin.right;
      if (er->kind == EXPR_VAL) {
        uint64_t sum = e1->u.value + er->u.value;
        Expr *inner = (e2->rc == 1) ? el : inc_expr(el);
        Expr *val_reuse = NULL;
        if (e2->rc == 1) {
          dec_expr(er);
          val_reuse = e2;
        } else {
          dec_expr(e2);
        }
        if (val_reuse == NULL && e1->rc == 1) {
          val_reuse = e1;
        } else {
          dec_expr(e1);
        }
        return mk_bin(EXPR_ADD, mk_val(sum, val_reuse), inner, reuse);
      }
      if (el->kind == EXPR_VAL) {
        uint64_t sum = e1->u.value + el->u.value;
        Expr *inner = (e2->rc == 1) ? er : inc_expr(er);
        Expr *val_reuse = NULL;
        if (e2->rc == 1) {
          dec_expr(el);
          val_reuse = e2;
        } else {
          dec_expr(e2);
        }
        if (val_reuse == NULL && e1->rc == 1) {
          val_reuse = e1;
        } else {
          dec_expr(e1);
        }
        return mk_bin(EXPR_ADD, mk_val(sum, val_reuse), inner, reuse);
      }
    }
    return mk_bin(EXPR_ADD, e1, e2, reuse);
  }
  if (e->kind == EXPR_MUL) {
    Expr *l, *r, *reuse = NULL;
    if (e->rc == 1) {
      l = e->u.bin.left;
      r = e->u.bin.right;
      reuse = e;
    } else {
      l = inc_expr(e->u.bin.left);
      r = inc_expr(e->u.bin.right);
      dec_expr(e);
    }
    Expr *e1 = const_folding(l);
    Expr *e2 = const_folding(r);
    if (e1->kind == EXPR_VAL && e2->kind == EXPR_VAL) {
      uint64_t prod = e1->u.value * e2->u.value;
      dec_expr(e1);
      dec_expr(e2);
      return mk_val(prod, reuse);
    }
    if (e1->kind == EXPR_VAL && e2->kind == EXPR_MUL) {
      Expr *el = e2->u.bin.left;
      Expr *er = e2->u.bin.right;
      if (er->kind == EXPR_VAL) {
        uint64_t prod = e1->u.value * er->u.value;
        Expr *inner = (e2->rc == 1) ? el : inc_expr(el);
        Expr *val_reuse = NULL;
        if (e2->rc == 1) {
          dec_expr(er);
          val_reuse = e2;
        } else {
          dec_expr(e2);
        }
        if (val_reuse == NULL && e1->rc == 1) {
          val_reuse = e1;
        } else {
          dec_expr(e1);
        }
        return mk_bin(EXPR_MUL, mk_val(prod, val_reuse), inner, reuse);
      }
      if (el->kind == EXPR_VAL) {
        uint64_t prod = e1->u.value * el->u.value;
        Expr *inner = (e2->rc == 1) ? er : inc_expr(er);
        Expr *val_reuse = NULL;
        if (e2->rc == 1) {
          dec_expr(el);
          val_reuse = e2;
        } else {
          dec_expr(e2);
        }
        if (val_reuse == NULL && e1->rc == 1) {
          val_reuse = e1;
        } else {
          dec_expr(e1);
        }
        return mk_bin(EXPR_MUL, mk_val(prod, val_reuse), inner, reuse);
      }
    }
    return mk_bin(EXPR_MUL, e1, e2, reuse);
  }
  return e;
}

static uint64_t eval_expr(const Expr *e) {
  uint64_t acc = 0;
  while (e) {
    switch (e->kind) {
      case EXPR_VAR: return acc;
      case EXPR_VAL: return acc + e->u.value;
      case EXPR_ADD:
        acc += eval_expr(e->u.bin.left);
        e = e->u.bin.right;
        break;
      case EXPR_MUL:
        return acc + eval_expr(e->u.bin.left) * eval_expr(e->u.bin.right);
    }
  }
  return acc;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: const_fold N\n");
    return 1;
  }
  char *end = NULL;
  unsigned long long n = strtoull(argv[1], &end, 10);
  if (*end != '\0' || end == argv[1]) {
    fprintf(stderr, "usage: const_fold N\n");
    return 1;
  }
  Expr *e = mk_expr((uint64_t)n, 1);
  uint64_t v1 = eval_expr(e);
  Expr *folded = const_folding(reassoc(e));
  uint64_t v2 = eval_expr(folded);
  dec_expr(folded);
  printf("%" PRIu64 " %" PRIu64 "\n", v1, v2);
  return 0;
}

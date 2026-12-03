/*
 * K3 `boyer`: pure C99 (CompCert-compatible) twin of Boyer.lean.
 *
 * Gabriel / CompCert / CakeML / nofib / MLton Boyer-Moore term-rewriting
 * tautology prover with intrusive reference counting on Terms and TermLists
 * and deterministic zero-leak deallocation.
 *
 * Build: ccomp -O -fstruct-passing boyer.c -o boyer
 *        cc -O2 boyer.c -o boyer
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
  SYM_FALSE = 0,
  SYM_TRUE = 1,
  SYM_IF = 2,
  SYM_NOT = 3,
  SYM_AND = 4,
  SYM_OR = 5,
  SYM_IMPLIES = 6,
  SYM_IFF = 7,
  SYM_EQUAL = 8,
  SYM_ZERO = 9,
  SYM_ONE = 10,
  SYM_TWO = 11,
  SYM_ADD1 = 12,
  SYM_SUB1 = 13,
  SYM_ZEROP = 14,
  SYM_FIX = 15,
  SYM_NUMBERP = 16,
  SYM_PLUS = 17,
  SYM_DIFFERENCE = 18,
  SYM_TIMES = 19,
  SYM_QUOTIENT = 20,
  SYM_REMAINDER = 21,
  SYM_LESSP = 22,
  SYM_NIL = 23,
  SYM_CONS = 24,
  SYM_APPEND = 25,
  SYM_REVERSE = 26,
  SYM_MEMBER = 27,
  SYM_LENGTH = 28,
  SYM_F = 29,
  SYM_A = 30,
  SYM_B = 31,
  SYM_C = 32,
  SYM_D = 33,
  SYM_X = 34,
  SYM_Y = 35,
  SYM_BOOLEAN = 36,
  SYM_COUNT = 37
};

typedef struct Term Term;
typedef struct TermList TermList;

struct TermList {
  uint32_t rc;
  Term *hd;
  TermList *tl;
};

struct Term {
  uint32_t rc;
  uint8_t is_var;
  uint32_t head;
  TermList *args;
};

typedef struct Subst {
  uint32_t var;
  Term *term;
  struct Subst *next;
} Subst;

typedef struct Lemma {
  Term *lhs;
  Term *rhs;
  struct Lemma *next;
} Lemma;

static void dec_term(Term *t);

static Term *inc_term(Term *t) {
  if (t) t->rc++;
  return t;
}

static void dec_tlist(TermList *l) {
  while (l) {
    if (l->rc > 1) {
      l->rc--;
      return;
    }
    Term *hd = l->hd;
    TermList *tl = l->tl;
    free(l);
    dec_term(hd);
    l = tl;
  }
}

static void dec_term(Term *t) {
  if (!t) return;
  if (t->rc > 1) {
    t->rc--;
    return;
  }
  TermList *args = t->args;
  free(t);
  dec_tlist(args);
}

static Term *mk_var(uint32_t v) {
  Term *t = (Term *)malloc(sizeof(Term));
  if (!t) abort();
  t->rc = 1;
  t->is_var = 1;
  t->head = v;
  t->args = NULL;
  return t;
}

static TermList *mk_cons(Term *hd, TermList *tl) {
  TermList *l = (TermList *)malloc(sizeof(TermList));
  if (!l) abort();
  l->rc = 1;
  l->hd = hd;
  l->tl = tl;
  return l;
}

static Term *mk_prop(uint32_t head, TermList *args) {
  Term *t = (Term *)malloc(sizeof(Term));
  if (!t) abort();
  t->rc = 1;
  t->is_var = 0;
  t->head = head;
  t->args = args;
  return t;
}

static Term *p0(uint32_t h) { return mk_prop(h, NULL); }
static Term *p1(uint32_t h, Term *a) { return mk_prop(h, mk_cons(a, NULL)); }
static Term *p2(uint32_t h, Term *a, Term *b) {
  return mk_prop(h, mk_cons(a, mk_cons(b, NULL)));
}
static Term *p3(uint32_t h, Term *a, Term *b, Term *c) {
  return mk_prop(h, mk_cons(a, mk_cons(b, mk_cons(c, NULL))));
}

static Subst *mk_subst(uint32_t v, Term *term, Subst *next) {
  Subst *s = (Subst *)malloc(sizeof(Subst));
  if (!s) abort();
  s->var = v;
  s->term = term;
  s->next = next;
  return s;
}

static void free_subst(Subst *s) {
  while (s) {
    Subst *n = s->next;
    dec_term(s->term);
    free(s);
    s = n;
  }
}

static bool term_eq(const Term *a, const Term *b);

static bool tlist_eq(const TermList *a, const TermList *b) {
  while (a && b) {
    if (!term_eq(a->hd, b->hd)) return false;
    a = a->tl;
    b = b->tl;
  }
  return a == NULL && b == NULL;
}

static bool term_eq(const Term *a, const Term *b) {
  if (a == b) return true;
  if (a->is_var != b->is_var || a->head != b->head) return false;
  if (a->is_var) return true;
  return tlist_eq(a->args, b->args);
}

static uint64_t term_size(const Term *t) {
  if (t->is_var) return 1;
  uint64_t sz = 1;
  for (const TermList *l = t->args; l; l = l->tl) {
    sz += term_size(l->hd);
  }
  return sz;
}

static Term *lookup_subst(uint32_t v, const Subst *s) {
  while (s) {
    if (s->var == v) return s->term;
    s = s->next;
  }
  return NULL;
}

static Term *apply_subst(const Subst *s, const Term *t);

static TermList *apply_subst_list(const Subst *s, const TermList *l) {
  if (!l) return NULL;
  Term *hd = apply_subst(s, l->hd);
  TermList *tl = apply_subst_list(s, l->tl);
  return mk_cons(hd, tl);
}

static Term *apply_subst(const Subst *s, const Term *t) {
  if (t->is_var) {
    Term *found = lookup_subst(t->head, s);
    return found ? inc_term(found) : mk_var(t->head);
  }
  return mk_prop(t->head, apply_subst_list(s, t->args));
}

static bool one_way_unify1(Subst **s, const Term *pat, Term *t) {
  if (pat->is_var) {
    Term *existing = lookup_subst(pat->head, *s);
    if (!existing) {
      *s = mk_subst(pat->head, inc_term(t), *s);
      return true;
    }
    return term_eq(t, existing);
  }
  if (t->is_var || pat->head != t->head) return false;
  const TermList *pa = pat->args;
  const TermList *ta = t->args;
  while (pa && ta) {
    if (!one_way_unify1(s, pa->hd, ta->hd)) return false;
    pa = pa->tl;
    ta = ta->tl;
  }
  return pa == NULL && ta == NULL;
}

/* Head-indexed lemma table built once in main and freed at exit. */
static Lemma *g_lemmas[SYM_COUNT];

static void add_lemma(uint32_t head, Term *lhs, Term *rhs) {
  Lemma *lm = (Lemma *)malloc(sizeof(Lemma));
  if (!lm) abort();
  lm->lhs = lhs;
  lm->rhs = rhs;
  lm->next = NULL;
  if (!g_lemmas[head]) {
    g_lemmas[head] = lm;
  } else {
    Lemma *cur = g_lemmas[head];
    while (cur->next) cur = cur->next;
    cur->next = lm;
  }
}

static void init_lemmas(void) {
  for (int i = 0; i < SYM_COUNT; i++) g_lemmas[i] = NULL;

  add_lemma(SYM_IMPLIES,
            p2(SYM_IMPLIES, mk_var(0), mk_var(1)),
            p3(SYM_IF, mk_var(0), p3(SYM_IF, mk_var(1), p0(SYM_TRUE), p0(SYM_FALSE)), p0(SYM_TRUE)));

  add_lemma(SYM_AND,
            p2(SYM_AND, mk_var(0), mk_var(1)),
            p3(SYM_IF, mk_var(0), p3(SYM_IF, mk_var(1), p0(SYM_TRUE), p0(SYM_FALSE)), p0(SYM_FALSE)));

  add_lemma(SYM_OR,
            p2(SYM_OR, mk_var(0), mk_var(1)),
            p3(SYM_IF, mk_var(0), p0(SYM_TRUE), p3(SYM_IF, mk_var(1), p0(SYM_TRUE), p0(SYM_FALSE))));

  add_lemma(SYM_NOT,
            p1(SYM_NOT, mk_var(0)),
            p3(SYM_IF, mk_var(0), p0(SYM_FALSE), p0(SYM_TRUE)));

  add_lemma(SYM_IFF,
            p2(SYM_IFF, mk_var(0), mk_var(1)),
            p2(SYM_AND, p2(SYM_IMPLIES, mk_var(0), mk_var(1)), p2(SYM_IMPLIES, mk_var(1), mk_var(0))));

  add_lemma(SYM_BOOLEAN,
            p1(SYM_BOOLEAN, mk_var(0)),
            p2(SYM_OR, p2(SYM_EQUAL, mk_var(0), p0(SYM_TRUE)), p2(SYM_EQUAL, mk_var(0), p0(SYM_FALSE))));

  add_lemma(SYM_IF,
            p3(SYM_IF, p3(SYM_IF, mk_var(0), mk_var(1), mk_var(2)), mk_var(3), mk_var(4)),
            p3(SYM_IF, mk_var(0),
               p3(SYM_IF, mk_var(1), mk_var(3), mk_var(4)),
               p3(SYM_IF, mk_var(2), mk_var(3), mk_var(4))));

  /* EQUAL lemmas */
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, p2(SYM_PLUS, mk_var(0), mk_var(1)), p0(SYM_ZERO)),
            p2(SYM_AND, p1(SYM_ZEROP, mk_var(0)), p1(SYM_ZEROP, mk_var(1))));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, p2(SYM_PLUS, mk_var(0), mk_var(1)), p2(SYM_PLUS, mk_var(0), mk_var(2))),
            p2(SYM_EQUAL, p1(SYM_FIX, mk_var(1)), p1(SYM_FIX, mk_var(2))));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, p0(SYM_ZERO), p2(SYM_DIFFERENCE, mk_var(0), mk_var(1))),
            p1(SYM_NOT, p2(SYM_LESSP, mk_var(1), mk_var(0))));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, mk_var(0), p2(SYM_DIFFERENCE, mk_var(0), mk_var(1))),
            p2(SYM_AND, p1(SYM_NUMBERP, mk_var(0)),
               p2(SYM_OR, p2(SYM_EQUAL, mk_var(0), p0(SYM_ZERO)), p1(SYM_ZEROP, mk_var(1)))));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, p2(SYM_TIMES, mk_var(0), mk_var(1)), p0(SYM_ZERO)),
            p2(SYM_OR, p1(SYM_ZEROP, mk_var(0)), p1(SYM_ZEROP, mk_var(1))));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, p2(SYM_APPEND, mk_var(0), mk_var(1)), p2(SYM_APPEND, mk_var(0), mk_var(2))),
            p2(SYM_EQUAL, mk_var(1), mk_var(2)));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, mk_var(1), p2(SYM_TIMES, mk_var(0), mk_var(1))),
            p2(SYM_OR, p2(SYM_EQUAL, mk_var(1), p0(SYM_ZERO)),
               p2(SYM_AND, p1(SYM_NUMBERP, mk_var(1)), p2(SYM_EQUAL, mk_var(0), p0(SYM_ONE)))));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, mk_var(0), p2(SYM_TIMES, mk_var(0), mk_var(1))),
            p2(SYM_OR, p2(SYM_EQUAL, mk_var(0), p0(SYM_ZERO)),
               p2(SYM_AND, p1(SYM_NUMBERP, mk_var(0)), p2(SYM_EQUAL, mk_var(1), p0(SYM_ONE)))));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, p2(SYM_TIMES, mk_var(0), mk_var(1)), p0(SYM_ONE)),
            p2(SYM_AND, p1(SYM_NOT, p2(SYM_EQUAL, mk_var(0), p0(SYM_ZERO))),
               p2(SYM_AND, p1(SYM_NOT, p2(SYM_EQUAL, mk_var(1), p0(SYM_ZERO))),
                  p2(SYM_AND, p1(SYM_NUMBERP, mk_var(0)),
                     p2(SYM_AND, p1(SYM_NUMBERP, mk_var(1)),
                        p2(SYM_AND, p2(SYM_EQUAL, p1(SYM_SUB1, mk_var(0)), p0(SYM_ZERO)),
                           p2(SYM_EQUAL, p1(SYM_SUB1, mk_var(1)), p0(SYM_ZERO))))))));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, p2(SYM_DIFFERENCE, mk_var(0), mk_var(1)), p2(SYM_DIFFERENCE, mk_var(2), mk_var(1))),
            p3(SYM_IF, p2(SYM_LESSP, mk_var(0), mk_var(1)), p1(SYM_NOT, p2(SYM_LESSP, mk_var(1), mk_var(2))),
               p3(SYM_IF, p2(SYM_LESSP, mk_var(2), mk_var(1)), p1(SYM_NOT, p2(SYM_LESSP, mk_var(1), mk_var(0))),
                  p2(SYM_EQUAL, p1(SYM_FIX, mk_var(0)), p1(SYM_FIX, mk_var(2))))));
  add_lemma(SYM_EQUAL,
            p2(SYM_EQUAL, p2(SYM_LESSP, mk_var(0), mk_var(1)), mk_var(2)),
            p3(SYM_IF, p2(SYM_LESSP, mk_var(0), mk_var(1)),
               p2(SYM_EQUAL, p0(SYM_TRUE), mk_var(2)),
               p2(SYM_EQUAL, p0(SYM_FALSE), mk_var(2))));
  add_lemma(SYM_EQUAL, p2(SYM_EQUAL, mk_var(0), mk_var(0)), p0(SYM_TRUE));
  add_lemma(SYM_EQUAL, p2(SYM_EQUAL, p0(SYM_TRUE), p0(SYM_FALSE)), p0(SYM_FALSE));
  add_lemma(SYM_EQUAL, p2(SYM_EQUAL, p0(SYM_FALSE), p0(SYM_TRUE)), p0(SYM_FALSE));

  /* PLUS lemmas */
  add_lemma(SYM_PLUS,
            p2(SYM_PLUS, p2(SYM_PLUS, mk_var(0), mk_var(1)), mk_var(2)),
            p2(SYM_PLUS, mk_var(0), p2(SYM_PLUS, mk_var(1), mk_var(2))));
  add_lemma(SYM_PLUS,
            p2(SYM_PLUS, p2(SYM_REMAINDER, mk_var(0), mk_var(1)),
               p2(SYM_TIMES, mk_var(1), p2(SYM_QUOTIENT, mk_var(0), mk_var(1)))),
            p1(SYM_FIX, mk_var(0)));
  add_lemma(SYM_PLUS,
            p2(SYM_PLUS, mk_var(0), p1(SYM_ADD1, mk_var(1))),
            p3(SYM_IF, p1(SYM_NUMBERP, mk_var(1)),
               p1(SYM_ADD1, p2(SYM_PLUS, mk_var(0), mk_var(1))),
               p1(SYM_ADD1, mk_var(0))));
  add_lemma(SYM_PLUS, p2(SYM_PLUS, mk_var(0), p0(SYM_ZERO)), p1(SYM_FIX, mk_var(0)));
  add_lemma(SYM_PLUS, p2(SYM_PLUS, p0(SYM_ZERO), mk_var(0)), p1(SYM_FIX, mk_var(0)));

  /* DIFFERENCE lemmas */
  add_lemma(SYM_DIFFERENCE, p2(SYM_DIFFERENCE, mk_var(0), mk_var(0)), p0(SYM_ZERO));
  add_lemma(SYM_DIFFERENCE,
            p2(SYM_DIFFERENCE, p2(SYM_PLUS, mk_var(0), mk_var(1)), mk_var(0)),
            p1(SYM_FIX, mk_var(1)));
  add_lemma(SYM_DIFFERENCE,
            p2(SYM_DIFFERENCE, p2(SYM_PLUS, mk_var(1), mk_var(0)), mk_var(0)),
            p1(SYM_FIX, mk_var(1)));
  add_lemma(SYM_DIFFERENCE,
            p2(SYM_DIFFERENCE, p2(SYM_PLUS, mk_var(0), mk_var(1)), p2(SYM_PLUS, mk_var(0), mk_var(2))),
            p2(SYM_DIFFERENCE, mk_var(1), mk_var(2)));
  add_lemma(SYM_DIFFERENCE,
            p2(SYM_DIFFERENCE, p2(SYM_TIMES, mk_var(1), mk_var(2)), p2(SYM_TIMES, mk_var(1), mk_var(0))),
            p2(SYM_TIMES, mk_var(1), p2(SYM_DIFFERENCE, mk_var(2), mk_var(0))));
  add_lemma(SYM_DIFFERENCE,
            p2(SYM_DIFFERENCE, p1(SYM_ADD1, p2(SYM_PLUS, mk_var(1), mk_var(2))), mk_var(2)),
            p1(SYM_ADD1, mk_var(1)));
  add_lemma(SYM_DIFFERENCE,
            p2(SYM_DIFFERENCE, p1(SYM_ADD1, p1(SYM_ADD1, mk_var(0))), p0(SYM_TWO)),
            p1(SYM_FIX, mk_var(0)));

  /* TIMES lemmas */
  add_lemma(SYM_TIMES,
            p2(SYM_TIMES, mk_var(0), p2(SYM_PLUS, mk_var(1), mk_var(2))),
            p2(SYM_PLUS, p2(SYM_TIMES, mk_var(0), mk_var(1)), p2(SYM_TIMES, mk_var(0), mk_var(2))));
  add_lemma(SYM_TIMES,
            p2(SYM_TIMES, p2(SYM_TIMES, mk_var(0), mk_var(1)), mk_var(2)),
            p2(SYM_TIMES, mk_var(0), p2(SYM_TIMES, mk_var(1), mk_var(2))));
  add_lemma(SYM_TIMES,
            p2(SYM_TIMES, mk_var(0), p2(SYM_DIFFERENCE, mk_var(2), mk_var(3))),
            p2(SYM_DIFFERENCE, p2(SYM_TIMES, mk_var(2), mk_var(0)), p2(SYM_TIMES, mk_var(3), mk_var(0))));
  add_lemma(SYM_TIMES,
            p2(SYM_TIMES, mk_var(0), p1(SYM_ADD1, mk_var(1))),
            p3(SYM_IF, p1(SYM_NUMBERP, mk_var(1)),
               p2(SYM_PLUS, mk_var(0), p2(SYM_TIMES, mk_var(0), mk_var(1))),
               p1(SYM_FIX, mk_var(0))));

  /* REMAINDER lemmas */
  add_lemma(SYM_REMAINDER, p2(SYM_REMAINDER, mk_var(0), p0(SYM_ONE)), p0(SYM_ZERO));
  add_lemma(SYM_REMAINDER, p2(SYM_REMAINDER, mk_var(0), mk_var(0)), p0(SYM_ZERO));
  add_lemma(SYM_REMAINDER, p2(SYM_REMAINDER, p2(SYM_TIMES, mk_var(0), mk_var(1)), mk_var(0)), p0(SYM_ZERO));
  add_lemma(SYM_REMAINDER, p2(SYM_REMAINDER, p2(SYM_TIMES, mk_var(0), mk_var(1)), mk_var(1)), p0(SYM_ZERO));

  /* QUOTIENT lemmas */
  add_lemma(SYM_QUOTIENT,
            p2(SYM_QUOTIENT, p2(SYM_PLUS, mk_var(0), p2(SYM_PLUS, mk_var(0), mk_var(1))), p0(SYM_TWO)),
            p2(SYM_PLUS, mk_var(0), p2(SYM_QUOTIENT, mk_var(1), p0(SYM_TWO))));
  add_lemma(SYM_QUOTIENT,
            p2(SYM_QUOTIENT, p2(SYM_TIMES, mk_var(1), mk_var(0)), mk_var(1)),
            p3(SYM_IF, p1(SYM_ZEROP, mk_var(1)), p0(SYM_ZERO), p1(SYM_FIX, mk_var(0))));

  /* LESSP lemmas */
  add_lemma(SYM_LESSP,
            p2(SYM_LESSP, p2(SYM_REMAINDER, mk_var(0), mk_var(1)), mk_var(1)),
            p1(SYM_NOT, p1(SYM_ZEROP, mk_var(1))));
  add_lemma(SYM_LESSP,
            p2(SYM_LESSP, p2(SYM_QUOTIENT, mk_var(0), mk_var(1)), mk_var(0)),
            p2(SYM_AND, p1(SYM_NOT, p1(SYM_ZEROP, mk_var(0))),
               p3(SYM_IF, p1(SYM_ZEROP, mk_var(1)), p0(SYM_TRUE),
                  p1(SYM_NOT, p2(SYM_EQUAL, mk_var(1), p0(SYM_ONE))))));
  add_lemma(SYM_LESSP,
            p2(SYM_LESSP, p2(SYM_REMAINDER, mk_var(0), mk_var(1)), mk_var(0)),
            p2(SYM_AND, p1(SYM_NOT, p1(SYM_ZEROP, mk_var(1))),
               p2(SYM_AND, p1(SYM_NOT, p1(SYM_ZEROP, mk_var(0))),
                  p1(SYM_NOT, p2(SYM_LESSP, mk_var(0), mk_var(1))))));
  add_lemma(SYM_LESSP,
            p2(SYM_LESSP, p2(SYM_PLUS, mk_var(0), mk_var(1)), p2(SYM_PLUS, mk_var(0), mk_var(2))),
            p2(SYM_LESSP, mk_var(1), mk_var(2)));
  add_lemma(SYM_LESSP,
            p2(SYM_LESSP, p2(SYM_TIMES, mk_var(0), mk_var(2)), p2(SYM_TIMES, mk_var(1), mk_var(2))),
            p2(SYM_AND, p1(SYM_NOT, p1(SYM_ZEROP, mk_var(2))), p2(SYM_LESSP, mk_var(0), mk_var(1))));
  add_lemma(SYM_LESSP,
            p2(SYM_LESSP, mk_var(1), p2(SYM_PLUS, mk_var(0), mk_var(1))),
            p1(SYM_NOT, p1(SYM_ZEROP, mk_var(0))));

  /* ZEROP / FIX / NUMBERP / LIST lemmas */
  add_lemma(SYM_ZEROP, p1(SYM_ZEROP, mk_var(0)), p2(SYM_EQUAL, mk_var(0), p0(SYM_ZERO)));
  add_lemma(SYM_FIX, p1(SYM_FIX, mk_var(0)), p3(SYM_IF, p1(SYM_NUMBERP, mk_var(0)), mk_var(0), p0(SYM_ZERO)));

  add_lemma(SYM_NUMBERP, p1(SYM_NUMBERP, p2(SYM_PLUS, mk_var(0), mk_var(1))), p0(SYM_TRUE));
  add_lemma(SYM_NUMBERP, p1(SYM_NUMBERP, p2(SYM_TIMES, mk_var(0), mk_var(1))), p0(SYM_TRUE));
  add_lemma(SYM_NUMBERP, p1(SYM_NUMBERP, p2(SYM_DIFFERENCE, mk_var(0), mk_var(1))), p0(SYM_TRUE));
  add_lemma(SYM_NUMBERP, p1(SYM_NUMBERP, p2(SYM_REMAINDER, mk_var(0), mk_var(1))), p0(SYM_TRUE));
  add_lemma(SYM_NUMBERP, p1(SYM_NUMBERP, p2(SYM_QUOTIENT, mk_var(0), mk_var(1))), p0(SYM_TRUE));
  add_lemma(SYM_NUMBERP, p1(SYM_NUMBERP, p1(SYM_LENGTH, mk_var(0))), p0(SYM_TRUE));
  add_lemma(SYM_NUMBERP, p1(SYM_NUMBERP, p1(SYM_ADD1, mk_var(0))), p0(SYM_TRUE));
  add_lemma(SYM_NUMBERP, p1(SYM_NUMBERP, p0(SYM_ZERO)), p0(SYM_TRUE));

  add_lemma(SYM_APPEND,
            p2(SYM_APPEND, p2(SYM_APPEND, mk_var(0), mk_var(1)), mk_var(2)),
            p2(SYM_APPEND, mk_var(0), p2(SYM_APPEND, mk_var(1), mk_var(2))));
  add_lemma(SYM_APPEND, p2(SYM_APPEND, mk_var(0), p0(SYM_NIL)), mk_var(0));

  add_lemma(SYM_REVERSE,
            p1(SYM_REVERSE, p2(SYM_APPEND, mk_var(0), mk_var(1))),
            p2(SYM_APPEND, p1(SYM_REVERSE, mk_var(1)), p1(SYM_REVERSE, mk_var(0))));
  add_lemma(SYM_REVERSE, p1(SYM_REVERSE, p0(SYM_NIL)), p0(SYM_NIL));

  add_lemma(SYM_MEMBER,
            p2(SYM_MEMBER, mk_var(0), p2(SYM_APPEND, mk_var(1), mk_var(2))),
            p2(SYM_OR, p2(SYM_MEMBER, mk_var(0), mk_var(1)), p2(SYM_MEMBER, mk_var(0), mk_var(2))));
  add_lemma(SYM_MEMBER, p2(SYM_MEMBER, mk_var(0), p1(SYM_REVERSE, mk_var(1))), p2(SYM_MEMBER, mk_var(0), mk_var(1)));
  add_lemma(SYM_MEMBER, p2(SYM_MEMBER, mk_var(0), p0(SYM_NIL)), p0(SYM_FALSE));

  add_lemma(SYM_LENGTH, p1(SYM_LENGTH, p1(SYM_REVERSE, mk_var(0))), p1(SYM_LENGTH, mk_var(0)));
  add_lemma(SYM_LENGTH,
            p1(SYM_LENGTH, p2(SYM_APPEND, mk_var(0), mk_var(1))),
            p2(SYM_PLUS, p1(SYM_LENGTH, mk_var(0)), p1(SYM_LENGTH, mk_var(1))));
}

static void free_lemmas(void) {
  for (int i = 0; i < SYM_COUNT; i++) {
    Lemma *cur = g_lemmas[i];
    while (cur) {
      Lemma *nx = cur->next;
      dec_term(cur->lhs);
      dec_term(cur->rhs);
      free(cur);
      cur = nx;
    }
    g_lemmas[i] = NULL;
  }
}

static Term *rewrite(uint32_t fuel, Term *t);

static TermList *rewrite_args(uint32_t fuel, const TermList *l) {
  if (!l) return NULL;
  Term *hd = rewrite(fuel, l->hd);
  TermList *tl = rewrite_args(fuel, l->tl);
  return mk_cons(hd, tl);
}

static Term *rewrite(uint32_t fuel, Term *t) {
  if (fuel == 0 || t->is_var) return inc_term(t);
  Term *t1 = mk_prop(t->head, rewrite_args(fuel - 1, t->args));
  const Lemma *lms = (t->head < SYM_COUNT) ? g_lemmas[t->head] : NULL;
  for (const Lemma *lm = lms; lm; lm = lm->next) {
    Subst *s = NULL;
    if (one_way_unify1(&s, lm->lhs, t1)) {
      Term *inst = apply_subst(s, lm->rhs);
      free_subst(s);
      dec_term(t1);
      Term *res = rewrite(fuel - 1, inst);
      dec_term(inst);
      return res;
    }
    free_subst(s);
  }
  return t1;
}

typedef struct Hyp {
  const Term *term;
  const struct Hyp *next;
} Hyp;

static bool mem_term(const Term *x, const Hyp *lst) {
  while (lst) {
    if (term_eq(x, lst->term)) return true;
    lst = lst->next;
  }
  return false;
}

static bool truep(const Term *x, const Hyp *lst) {
  if (!x->is_var && x->head == SYM_TRUE && x->args == NULL) return true;
  return mem_term(x, lst);
}

static bool falsep(const Term *x, const Hyp *lst) {
  if (!x->is_var && x->head == SYM_FALSE && x->args == NULL) return true;
  return mem_term(x, lst);
}

static bool tautologyp(uint32_t fuel, const Term *x, const Hyp *true_lst, const Hyp *false_lst) {
  if (fuel == 0) return false;
  if (truep(x, true_lst)) return true;
  if (falsep(x, false_lst)) return false;
  if (!x->is_var && x->head == SYM_IF && x->args && x->args->tl && x->args->tl->tl &&
      x->args->tl->tl->tl == NULL) {
    const Term *a = x->args->hd;
    const Term *b = x->args->tl->hd;
    const Term *c = x->args->tl->tl->hd;
    if (truep(a, true_lst)) return tautologyp(fuel - 1, b, true_lst, false_lst);
    if (falsep(a, false_lst)) return tautologyp(fuel - 1, c, true_lst, false_lst);
    Hyp ht;
    ht.term = a;
    ht.next = true_lst;
    if (!tautologyp(fuel - 1, b, &ht, false_lst)) return false;
    Hyp hf;
    hf.term = a;
    hf.next = false_lst;
    return tautologyp(fuel - 1, c, true_lst, &hf);
  }
  return false;
}

static Subst *mk_gabriel_subst(void) {
  Subst *s = NULL;
  s = mk_subst(4, p2(SYM_LESSP, p2(SYM_REMAINDER, p0(SYM_A), p0(SYM_B)),
                     p2(SYM_MEMBER, p0(SYM_A), p1(SYM_LENGTH, p0(SYM_B)))), s);
  s = mk_subst(3, p2(SYM_EQUAL, p2(SYM_PLUS, p0(SYM_A), p0(SYM_B)),
                     p2(SYM_DIFFERENCE, p0(SYM_X), p0(SYM_Y))), s);
  s = mk_subst(2, p1(SYM_F, p1(SYM_REVERSE, p2(SYM_APPEND, p2(SYM_APPEND, p0(SYM_A), p0(SYM_B)), p0(SYM_NIL)))), s);
  s = mk_subst(1, p1(SYM_F, p2(SYM_TIMES, p2(SYM_TIMES, p0(SYM_A), p0(SYM_B)), p2(SYM_PLUS, p0(SYM_C), p0(SYM_D)))), s);
  s = mk_subst(0, p1(SYM_F, p2(SYM_PLUS, p2(SYM_PLUS, p0(SYM_A), p0(SYM_B)), p2(SYM_PLUS, p0(SYM_C), p0(SYM_ZERO)))), s);
  return s;
}

static Term *mk_obligation(const Subst *sub, uint64_t idx) {
  uint64_t m = idx % 3ULL;
  Term *f;
  if (m == 0) {
    f = p2(SYM_IMPLIES,
           p2(SYM_AND, p2(SYM_IMPLIES, mk_var(0), mk_var(1)),
              p2(SYM_AND, p2(SYM_IMPLIES, mk_var(1), mk_var(2)),
                 p2(SYM_AND, p2(SYM_IMPLIES, mk_var(2), mk_var(3)),
                    p2(SYM_IMPLIES, mk_var(3), mk_var(4))))),
           p2(SYM_IMPLIES, mk_var(0), mk_var(4)));
  } else if (m == 1) {
    f = p2(SYM_IMPLIES,
           p2(SYM_AND, p2(SYM_IMPLIES, mk_var(0), mk_var(1)),
              p2(SYM_IMPLIES, mk_var(1), mk_var(2))),
           p2(SYM_IMPLIES, p1(SYM_NOT, mk_var(2)), p1(SYM_NOT, mk_var(0))));
  } else {
    f = p2(SYM_IMPLIES,
           p2(SYM_AND, p2(SYM_IMPLIES, mk_var(0), mk_var(1)),
              p2(SYM_IMPLIES, mk_var(2), mk_var(3))),
           p2(SYM_IMPLIES, mk_var(0), mk_var(4)));
  }
  Term *inst = apply_subst(sub, f);
  dec_term(f);
  return inst;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: boyer N\n");
    return 1;
  }
  char *end = NULL;
  unsigned long long n = strtoull(argv[1], &end, 10);
  if (*end != '\0' || end == argv[1]) {
    fprintf(stderr, "usage: boyer N\n");
    return 1;
  }
  init_lemmas();
  Subst *sub = mk_gabriel_subst();
  uint64_t iters = n == 0 ? 1 : (uint64_t)n;
  uint64_t acc = 0;
  for (uint64_t idx = 0; idx < iters; idx++) {
    Term *ob = mk_obligation(sub, idx);
    Term *rw = rewrite(128, ob);
    dec_term(ob);
    bool ok = tautologyp(256, rw, NULL, NULL);
    uint64_t sz = term_size(rw);
    dec_term(rw);
    acc += sz * 3ULL + (ok ? 1ULL : 0ULL);
  }
  free_subst(sub);
  free_lemmas();
  printf("%" PRIu64 "\n", acc);
  return 0;
}

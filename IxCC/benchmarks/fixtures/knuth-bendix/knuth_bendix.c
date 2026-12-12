/*
 * K3 `knuth-bendix`: pure C99 (CompCert-compatible) twin of KnuthBendix.lean.
 *
 * Exception-free Knuth-Bendix completion (`kb_no_exc`) of the free-group
 * axioms under RPO (`U < * < I`, left-to-right lex) with intrusive reference
 * counting on Terms and TermLists and deterministic deallocation (zero leaks).
 *
 * Build: ccomp -O -fstruct-passing knuth_bendix.c -o knuth_bendix
 *        cc -O2 knuth_bendix.c -o knuth_bendix
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
  SYM_U = 0,
  SYM_MUL = 1,
  SYM_INV = 2,
  SYM_A = 3,
  SYM_B = 4,
  SYM_C = 5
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
  uint32_t sym;
  TermList *args;
};

typedef struct Subst {
  uint32_t var;
  Term *term;
  struct Subst *next;
} Subst;

typedef struct Pair {
  Term *lhs;
  Term *rhs;
  struct Pair *next;
} Pair;

typedef struct Rule {
  Term *lhs;
  Term *rhs;
  struct Rule *next;
} Rule;

typedef struct PathNode {
  uint32_t idx;
  struct PathNode *next;
} PathNode;

static void dec_term(Term *t);
static void dec_tlist(TermList *l);

static Term *inc_term(Term *t) {
  if (t) t->rc++;
  return t;
}

static TermList *inc_tlist(TermList *l) {
  if (l) l->rc++;
  return l;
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
  t->sym = v;
  t->args = NULL;
  return t;
}

static Term *mk_app(uint32_t sym, TermList *args) {
  Term *t = (Term *)malloc(sizeof(Term));
  if (!t) abort();
  t->rc = 1;
  t->is_var = 0;
  t->sym = sym;
  t->args = args;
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

static Subst *mk_subst(uint32_t var, Term *term, Subst *next) {
  Subst *s = (Subst *)malloc(sizeof(Subst));
  if (!s) abort();
  s->var = var;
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

static Pair *mk_pair(Term *lhs, Term *rhs, Pair *next) {
  Pair *p = (Pair *)malloc(sizeof(Pair));
  if (!p) abort();
  p->lhs = lhs;
  p->rhs = rhs;
  p->next = next;
  return p;
}

static void free_pairs(Pair *p) {
  while (p) {
    Pair *n = p->next;
    dec_term(p->lhs);
    dec_term(p->rhs);
    free(p);
    p = n;
  }
}

static Rule *mk_rule(Term *lhs, Term *rhs, Rule *next) {
  Rule *r = (Rule *)malloc(sizeof(Rule));
  if (!r) abort();
  r->lhs = lhs;
  r->rhs = rhs;
  r->next = next;
  return r;
}

static void free_rules(Rule *r) {
  while (r) {
    Rule *n = r->next;
    dec_term(r->lhs);
    dec_term(r->rhs);
    free(r);
    r = n;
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
  if (a->is_var != b->is_var || a->sym != b->sym) return false;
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

static bool occurs(uint32_t v, const Term *t) {
  if (t->is_var) return t->sym == v;
  for (const TermList *l = t->args; l; l = l->tl) {
    if (occurs(v, l->hd)) return true;
  }
  return false;
}

static uint32_t max_var(const Term *t) {
  if (t->is_var) return t->sym + 1;
  uint32_t m = 0;
  for (const TermList *l = t->args; l; l = l->tl) {
    uint32_t c = max_var(l->hd);
    if (c > m) m = c;
  }
  return m;
}

static Term *shift_vars(uint32_t d, const Term *t);

static TermList *shift_vars_list(uint32_t d, const TermList *l) {
  if (!l) return NULL;
  Term *hd = shift_vars(d, l->hd);
  TermList *tl = shift_vars_list(d, l->tl);
  return mk_cons(hd, tl);
}

static Term *shift_vars(uint32_t d, const Term *t) {
  if (t->is_var) return mk_var(t->sym + d);
  return mk_app(t->sym, shift_vars_list(d, t->args));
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
    Term *found = lookup_subst(t->sym, s);
    return found ? inc_term(found) : mk_var(t->sym);
  }
  return mk_app(t->sym, apply_subst_list(s, t->args));
}

static Term *subst_one(uint32_t v, Term *rep, const Term *t);

static TermList *subst_one_list(uint32_t v, Term *rep, const TermList *l) {
  if (!l) return NULL;
  Term *hd = subst_one(v, rep, l->hd);
  TermList *tl = subst_one_list(v, rep, l->tl);
  return mk_cons(hd, tl);
}

static Term *subst_one(uint32_t v, Term *rep, const Term *t) {
  if (t->is_var) {
    return (t->sym == v) ? inc_term(rep) : mk_var(t->sym);
  }
  return mk_app(t->sym, subst_one_list(v, rep, t->args));
}

static bool match_term(Subst **s, const Term *pat, Term *t) {
  if (pat->is_var) {
    Term *existing = lookup_subst(pat->sym, *s);
    if (!existing) {
      *s = mk_subst(pat->sym, inc_term(t), *s);
      return true;
    }
    return term_eq(t, existing);
  }
  if (t->is_var || pat->sym != t->sym) return false;
  const TermList *pa = pat->args;
  const TermList *ta = t->args;
  while (pa && ta) {
    if (!match_term(s, pa->hd, ta->hd)) return false;
    pa = pa->tl;
    ta = ta->tl;
  }
  return pa == NULL && ta == NULL;
}

static bool zip_prepend(const TermList *a, const TermList *b, Pair **wl) {
  if (!a && !b) return true;
  if (!a || !b) return false;
  if (!zip_prepend(a->tl, b->tl, wl)) return false;
  *wl = mk_pair(inc_term(a->hd), inc_term(b->hd), *wl);
  return true;
}

static bool unify(Term *t1, Term *t2, Subst **out_s) {
  Pair *wl = mk_pair(inc_term(t1), inc_term(t2), NULL);
  Subst *s = NULL;
  for (uint32_t fuel = 128; fuel > 0 && wl != NULL; fuel--) {
    Pair *cur = wl;
    wl = cur->next;
    Term *a = cur->lhs;
    Term *b = cur->rhs;
    free(cur);
    if (term_eq(a, b)) {
      dec_term(a);
      dec_term(b);
      continue;
    }
    if (a->is_var || b->is_var) {
      uint32_t v;
      Term *rep;
      if (a->is_var) {
        v = a->sym;
        rep = b;
        dec_term(a);
      } else {
        v = b->sym;
        rep = a;
        dec_term(b);
      }
      if (occurs(v, rep)) {
        dec_term(rep);
        free_pairs(wl);
        free_subst(s);
        return false;
      }
      for (Pair *p = wl; p; p = p->next) {
        Term *nl = subst_one(v, rep, p->lhs);
        Term *nr = subst_one(v, rep, p->rhs);
        dec_term(p->lhs);
        dec_term(p->rhs);
        p->lhs = nl;
        p->rhs = nr;
      }
      for (Subst *e = s; e; e = e->next) {
        Term *nt = subst_one(v, rep, e->term);
        dec_term(e->term);
        e->term = nt;
      }
      s = mk_subst(v, rep, s);
      continue;
    }
    if (a->sym == b->sym) {
      Pair *saved = wl;
      if (zip_prepend(a->args, b->args, &wl)) {
        dec_term(a);
        dec_term(b);
        continue;
      }
      (void)saved;
    }
    dec_term(a);
    dec_term(b);
    free_pairs(wl);
    free_subst(s);
    return false;
  }
  if (wl != NULL) {
    free_pairs(wl);
    free_subst(s);
    return false;
  }
  *out_s = s;
  return true;
}

static bool rpo_gt(uint32_t fuel, const Term *s, const Term *t) {
  if (fuel == 0 || s->is_var) return false;
  for (const TermList *l = s->args; l; l = l->tl) {
    if (term_eq(l->hd, t) || rpo_gt(fuel - 1, l->hd, t)) return true;
  }
  if (t->is_var) return false;
  if (s->sym > t->sym) {
    for (const TermList *l = t->args; l; l = l->tl) {
      if (!rpo_gt(fuel - 1, s, l->hd)) return false;
    }
    return true;
  }
  if (s->sym == t->sym) {
    const TermList *sa = s->args;
    const TermList *ta = t->args;
    bool lex = false;
    while (sa && ta) {
      if (!term_eq(sa->hd, ta->hd)) {
        lex = rpo_gt(fuel - 1, sa->hd, ta->hd);
        break;
      }
      sa = sa->tl;
      ta = ta->tl;
    }
    if (!lex) return false;
    for (const TermList *l = t->args; l; l = l->tl) {
      if (!rpo_gt(fuel - 1, s, l->hd)) return false;
    }
    return true;
  }
  return false;
}

static Term *try_rules(const Rule *rules, Term *t) {
  for (const Rule *r = rules; r; r = r->next) {
    Subst *s = NULL;
    if (match_term(&s, r->lhs, t)) {
      Term *res = apply_subst(s, r->rhs);
      free_subst(s);
      return res;
    }
    free_subst(s);
  }
  return NULL;
}

static Term *rewrite_once(const Rule *rules, Term *t);

static TermList *rewrite_args(const Rule *rules, TermList *l) {
  if (!l) return NULL;
  Term *hd1 = rewrite_once(rules, l->hd);
  if (hd1) {
    return mk_cons(hd1, inc_tlist(l->tl));
  }
  TermList *tl1 = rewrite_args(rules, l->tl);
  if (tl1) {
    return mk_cons(inc_term(l->hd), tl1);
  }
  return NULL;
}

static Term *rewrite_once(const Rule *rules, Term *t) {
  if (t->is_var) return NULL;
  TermList *args1 = rewrite_args(rules, t->args);
  if (args1) return mk_app(t->sym, args1);
  return try_rules(rules, t);
}

static Term *normalize(const Rule *rules, uint32_t fuel, Term *t) {
  Term *cur = inc_term(t);
  for (uint32_t i = 0; i < fuel; i++) {
    Term *next = rewrite_once(rules, cur);
    if (!next) break;
    dec_term(cur);
    cur = next;
  }
  return cur;
}

static bool is_reducible_single(const Rule *r, Term *t) {
  Rule single;
  single.lhs = r->lhs;
  single.rhs = r->rhs;
  single.next = NULL;
  Term *res = rewrite_once(&single, t);
  if (res) {
    dec_term(res);
    return true;
  }
  return false;
}

static Term *replace_at(const Term *t, const uint32_t *path, uint32_t depth, Term *rep);

static TermList *replace_at_list(const TermList *l, uint32_t idx, const uint32_t *path, uint32_t depth, Term *rep) {
  if (!l) return NULL;
  if (idx == 0) {
    return mk_cons(replace_at(l->hd, path + 1, depth - 1, rep), inc_tlist(l->tl));
  }
  return mk_cons(inc_term(l->hd), replace_at_list(l->tl, idx - 1, path, depth, rep));
}

static Term *replace_at(const Term *t, const uint32_t *path, uint32_t depth, Term *rep) {
  if (depth == 0) return inc_term(rep);
  if (t->is_var) return inc_term((Term *)t);
  return mk_app(t->sym, replace_at_list(t->args, path[0], path, depth, rep));
}

static void superpose_aux(const Term *l1, const Term *r1, Term *l2, Term *r2, bool skip_root,
                          Term *sub, uint32_t *path, uint32_t depth, Pair **acc) {
  if (sub->is_var) return;
  if (!(skip_root && depth == 0)) {
    Subst *sigma = NULL;
    if (unify(sub, l2, &sigma)) {
      Term *rep_l1 = replace_at(l1, path, depth, r2);
      Term *left = apply_subst(sigma, rep_l1);
      Term *right = apply_subst(sigma, r1);
      dec_term(rep_l1);
      free_subst(sigma);
      if (term_eq(left, right)) {
        dec_term(left);
        dec_term(right);
      } else {
        *acc = mk_pair(left, right, *acc);
      }
    }
  }
  uint32_t idx = 0;
  for (const TermList *l = sub->args; l; l = l->tl) {
    if (depth < 64) {
      path[depth] = idx;
      superpose_aux(l1, r1, l2, r2, skip_root, l->hd, path, depth + 1, acc);
    }
    idx++;
  }
}

static void critical_pairs(const Rule *r1, const Rule *r2, bool same_rule, Pair **acc) {
  uint32_t m1 = max_var(r1->lhs);
  uint32_t m2 = max_var(r1->rhs);
  uint32_t shift = m1 > m2 ? m1 : m2;
  Term *l2 = shift_vars(shift, r2->lhs);
  Term *r2s = shift_vars(shift, r2->rhs);
  uint32_t path[64];
  superpose_aux(r1->lhs, r1->rhs, l2, r2s, same_rule, r1->lhs, path, 0, acc);
  dec_term(l2);
  dec_term(r2s);
  if (!same_rule) {
    uint32_t n1 = max_var(r2->lhs);
    uint32_t n2 = max_var(r2->rhs);
    uint32_t shift2 = n1 > n2 ? n1 : n2;
    Term *l1s = shift_vars(shift2, r1->lhs);
    Term *r1s = shift_vars(shift2, r1->rhs);
    superpose_aux(r2->lhs, r2->rhs, l1s, r1s, false, r2->lhs, path, 0, acc);
    dec_term(l1s);
    dec_term(r1s);
  }
}

static uint64_t pair_weight(const Pair *p) {
  return term_size(p->lhs) + term_size(p->rhs);
}

static Pair *insert_eq_sorted(Pair *node, Pair *queue) {
  uint64_t w = pair_weight(node);
  if (!queue || w <= pair_weight(queue)) {
    node->next = queue;
    return node;
  }
  Pair *cur = queue;
  while (cur->next && pair_weight(cur->next) < w) {
    cur = cur->next;
  }
  node->next = cur->next;
  cur->next = node;
  return queue;
}

static Pair *enqueue_eqs(Pair *ps, Pair *queue) {
  while (ps) {
    Pair *next = ps->next;
    ps->next = NULL;
    queue = insert_eq_sorted(ps, queue);
    ps = next;
  }
  return queue;
}

static Pair *append_pairs(Pair *a, Pair *b) {
  if (!a) return b;
  Pair *cur = a;
  while (cur->next) cur = cur->next;
  cur->next = b;
  return a;
}

static Rule *kb_loop(uint32_t fuel, Rule *rules, Pair *queue) {
  while (fuel > 0 && queue != NULL) {
    fuel--;
    Pair *cur = queue;
    queue = cur->next;
    Term *m = cur->lhs;
    Term *n = cur->rhs;
    free(cur);

    Term *m1 = normalize(rules, 64, m);
    Term *n1 = normalize(rules, 64, n);
    dec_term(m);
    dec_term(n);

    if (term_eq(m1, n1)) {
      dec_term(m1);
      dec_term(n1);
      continue;
    }

    Term *rlhs = NULL;
    Term *rrhs = NULL;
    if (rpo_gt(48, m1, n1)) {
      rlhs = m1;
      rrhs = n1;
    } else if (rpo_gt(48, n1, m1)) {
      rlhs = n1;
      rrhs = m1;
    } else {
      dec_term(m1);
      dec_term(n1);
      continue;
    }

    Rule *rnew = mk_rule(rlhs, rrhs, rules);
    Rule *kept_rev = NULL;
    Pair *requeued = NULL;
    for (Rule *r = rules; r; r = r->next) {
      if (is_reducible_single(rnew, r->lhs)) {
        requeued = mk_pair(inc_term(r->lhs), inc_term(r->rhs), requeued);
      } else {
        Term *nrhs = normalize(rnew, 64, r->rhs);
        kept_rev = mk_rule(inc_term(r->lhs), nrhs, kept_rev);
      }
    }
    /* Reverse kept_rev to preserve order */
    Rule *kept = NULL;
    while (kept_rev) {
      Rule *nx = kept_rev->next;
      kept_rev->next = kept;
      kept = kept_rev;
      kept_rev = nx;
    }
    /* Free old rules tail (rnew->next == old rules), keep rnew head */
    Rule *old_rules = rnew->next;
    rnew->next = kept;
    free_rules(old_rules);
    rules = rnew;

    Pair *cps = NULL;
    critical_pairs(rnew, rnew, true, &cps);
    for (const Rule *r = kept; r; r = r->next) {
      Pair *pair_cps = NULL;
      critical_pairs(rnew, r, false, &pair_cps);
      cps = append_pairs(pair_cps, cps);
    }
    Pair *to_add = append_pairs(requeued, cps);
    queue = enqueue_eqs(to_add, queue);
  }
  free_pairs(queue);
  return rules;
}

static Term *t_u(void) { return mk_app(SYM_U, NULL); }
static Term *t_mul(Term *a, Term *b) { return mk_app(SYM_MUL, mk_cons(a, mk_cons(b, NULL))); }
static Term *t_inv(Term *a) { return mk_app(SYM_INV, mk_cons(a, NULL)); }
static Term *t_a(void) { return mk_app(SYM_A, NULL); }
static Term *t_b(void) { return mk_app(SYM_B, NULL); }
static Term *t_c(void) { return mk_app(SYM_C, NULL); }

static Pair *group_axioms(uint32_t v0) {
  Pair *p3 = mk_pair(
      t_mul(t_mul(mk_var(v0), mk_var(v0 + 1)), mk_var(v0 + 2)),
      t_mul(mk_var(v0), t_mul(mk_var(v0 + 1), mk_var(v0 + 2))),
      NULL);
  Pair *p2 = mk_pair(t_mul(t_inv(mk_var(v0)), mk_var(v0)), t_u(), p3);
  Pair *p1 = mk_pair(t_mul(t_u(), mk_var(v0)), mk_var(v0), p2);
  return p1;
}

static Term *mk_test_word(uint64_t k) {
  uint64_t m = k % 3ULL;
  if (m == 0) {
    return t_mul(t_inv(t_mul(t_a(), t_mul(t_b(), t_c()))),
                 t_mul(t_a(), t_mul(t_b(), t_mul(t_c(), t_a()))));
  }
  if (m == 1) {
    return t_inv(t_mul(t_inv(t_a()), t_mul(t_b(), t_inv(t_mul(t_c(), t_b())))));
  }
  return t_mul(t_mul(t_inv(t_b()), t_inv(t_a())),
               t_mul(t_mul(t_a(), t_b()), t_inv(t_inv(t_c()))));
}

static uint64_t entry_aux(uint64_t n) {
  uint64_t iters = n == 0 ? 1 : n;
  uint64_t acc = 0;
  for (uint64_t idx = 0; idx < iters; idx++) {
    Rule *rules = kb_loop(512, NULL, group_axioms((uint32_t)(idx % 4ULL)));
    uint64_t rcount = 0;
    uint64_t rsize = 0;
    for (const Rule *r = rules; r; r = r->next) {
      rcount++;
      rsize += term_size(r->lhs) + term_size(r->rhs);
    }
    Term *tw = mk_test_word(idx);
    Term *wn = normalize(rules, 128, tw);
    uint64_t wsz = term_size(wn);
    dec_term(tw);
    dec_term(wn);
    free_rules(rules);
    acc += rcount * 1009ULL + rsize * 31ULL + wsz;
  }
  return acc;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: knuth_bendix N\n");
    return 1;
  }
  char *end = NULL;
  unsigned long long n = strtoull(argv[1], &end, 10);
  if (*end != '\0' || end == argv[1]) {
    fprintf(stderr, "usage: knuth_bendix N\n");
    return 1;
  }
  printf("%" PRIu64 "\n", entry_aux((uint64_t)n));
  return 0;
}

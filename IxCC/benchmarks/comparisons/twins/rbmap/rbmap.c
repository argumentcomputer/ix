/*
 * IxCC benchmark twin, pure C99 (CompCert-compatible): fixture `rbmap` (rung K3).
 *
 * Ports IxCC/benchmarks/fixtures/rbmap/Rbmap.lean (Okasaki-style functional
 * red-black tree): `Color`, `Tree`, `balance1`, `balance2`, `isRed`, `ins`,
 * `setBlack`, `insert`, `mkMapAux`, `fold`, `entry` and `main`.
 * Uses single-threaded intrusive reference counting with Perceus-style
 * in-place reuse when rc == 1 and deterministic deallocation at exit.
 *
 * Numeric domain: uint64_t; test n = 100000 (10000), bench n = 2000000 (200000).
 * Build: ccomp -O -fstruct-passing rbmap.c -o rbmap
 *        cc -O2 rbmap.c -o rbmap
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { COLOR_RED = 0, COLOR_BLACK = 1 };

typedef struct Tree {
  uint32_t rc;
  uint8_t color;
  uint8_t val;
  uint64_t key;
  struct Tree *left;
  struct Tree *right;
} Tree;

static Tree *mk_node(uint8_t color, Tree *l, uint64_t k, uint8_t v, Tree *r, Tree *reuse) {
  Tree *t = reuse;
  if (!t) {
    t = (Tree *)malloc(sizeof(Tree));
    if (!t) abort();
  }
  t->rc = 1;
  t->color = color;
  t->val = v;
  t->key = k;
  t->left = l;
  t->right = r;
  return t;
}

static bool is_red(const Tree *t) {
  return t != NULL && t->color == COLOR_RED;
}

static Tree *balance1(uint64_t kv, uint8_t vv, Tree *t, Tree *node, Tree *outer_reuse) {
  if (!node) {
    if (outer_reuse) free(outer_reuse);
    return NULL;
  }
  Tree *l = node->left;
  Tree *r = node->right;
  uint64_t ky = node->key;
  uint8_t vy = node->val;
  if (l && l->color == COLOR_RED) {
    Tree *ll = l->left;
    Tree *r1 = l->right;
    uint64_t kx = l->key;
    uint8_t vx = l->val;
    Tree *b_left = mk_node(COLOR_BLACK, ll, kx, vx, r1, l);
    Tree *b_right = mk_node(COLOR_BLACK, r, kv, vv, t, outer_reuse);
    return mk_node(COLOR_RED, b_left, ky, vy, b_right, node);
  }
  if (r && r->color == COLOR_RED) {
    Tree *l2 = r->left;
    Tree *rr = r->right;
    uint64_t kx = r->key;
    uint8_t vx = r->val;
    Tree *b_left = mk_node(COLOR_BLACK, l, ky, vy, l2, node);
    Tree *b_right = mk_node(COLOR_BLACK, rr, kv, vv, t, outer_reuse);
    return mk_node(COLOR_RED, b_left, kx, vx, b_right, r);
  }
  Tree *red_left = mk_node(COLOR_RED, l, ky, vy, r, node);
  return mk_node(COLOR_BLACK, red_left, kv, vv, t, outer_reuse);
}

static Tree *balance2(Tree *t, uint64_t kv, uint8_t vv, Tree *node, Tree *outer_reuse) {
  if (!node) {
    if (outer_reuse) free(outer_reuse);
    return NULL;
  }
  Tree *l = node->left;
  Tree *r = node->right;
  uint64_t ky = node->key;
  uint8_t vy = node->val;
  if (l && l->color == COLOR_RED) {
    Tree *ll = l->left;
    Tree *r1 = l->right;
    uint64_t kx = l->key;
    uint8_t vx = l->val;
    Tree *b_left = mk_node(COLOR_BLACK, t, kv, vv, ll, outer_reuse);
    Tree *b_right = mk_node(COLOR_BLACK, r1, ky, vy, r, node);
    return mk_node(COLOR_RED, b_left, kx, vx, b_right, l);
  }
  if (r && r->color == COLOR_RED) {
    Tree *l2 = r->left;
    Tree *rr = r->right;
    uint64_t kx = r->key;
    uint8_t vx = r->val;
    Tree *b_left = mk_node(COLOR_BLACK, t, kv, vv, l, outer_reuse);
    Tree *b_right = mk_node(COLOR_BLACK, l2, kx, vx, rr, r);
    return mk_node(COLOR_RED, b_left, ky, vy, b_right, node);
  }
  Tree *red_right = mk_node(COLOR_RED, l, ky, vy, r, node);
  return mk_node(COLOR_BLACK, t, kv, vv, red_right, outer_reuse);
}

static Tree *ins(uint64_t kx, uint8_t vx, Tree *t) {
  if (!t) return mk_node(COLOR_RED, NULL, kx, vx, NULL, NULL);
  uint8_t c = t->color;
  Tree *a = t->left;
  Tree *b = t->right;
  uint64_t ky = t->key;
  uint8_t vy = t->val;
  if (c == COLOR_RED) {
    if (kx < ky) return mk_node(COLOR_RED, ins(kx, vx, a), ky, vy, b, t);
    if (kx == ky) return mk_node(COLOR_RED, a, kx, vx, b, t);
    return mk_node(COLOR_RED, a, ky, vy, ins(kx, vx, b), t);
  }
  if (kx < ky) {
    if (is_red(a)) return balance1(ky, vy, b, ins(kx, vx, a), t);
    return mk_node(COLOR_BLACK, ins(kx, vx, a), ky, vy, b, t);
  }
  if (kx == ky) return mk_node(COLOR_BLACK, a, kx, vx, b, t);
  if (is_red(b)) return balance2(a, ky, vy, ins(kx, vx, b), t);
  return mk_node(COLOR_BLACK, a, ky, vy, ins(kx, vx, b), t);
}

static Tree *insert(uint64_t k, uint8_t v, Tree *t) {
  bool was_red = is_red(t);
  Tree *r = ins(k, v, t);
  if (was_red && r) r->color = COLOR_BLACK;
  return r;
}

static Tree *mk_map(uint64_t n) {
  Tree *m = NULL;
  while (n > 0) {
    n--;
    m = insert(n, (uint8_t)((n % 10ULL) == 0ULL), m);
  }
  return m;
}

static uint64_t fold_count(const Tree *t, uint64_t acc) {
  while (t) {
    acc = fold_count(t->left, acc);
    if (t->val) acc++;
    t = t->right;
  }
  return acc;
}

static void free_tree(Tree *t) {
  while (t) {
    free_tree(t->left);
    Tree *r = t->right;
    free(t);
    t = r;
  }
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: rbmap N\n");
    return 1;
  }
  char *end = NULL;
  unsigned long long n = strtoull(argv[1], &end, 10);
  if (*end != '\0' || end == argv[1]) {
    fprintf(stderr, "usage: rbmap N\n");
    return 1;
  }
  Tree *m = mk_map((uint64_t)n);
  uint64_t ans = fold_count(m, 0);
  free_tree(m);
  printf("%" PRIu64 "\n", ans);
  return 0;
}

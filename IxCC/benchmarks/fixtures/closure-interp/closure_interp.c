#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Env {
    uint64_t rc;
    uint64_t val;
    struct Env *next;
} Env;

static inline Env *env_inc(Env *e) {
    if (e) e->rc++;
    return e;
}

static inline Env *env_cons(uint64_t v, Env *next) {
    Env *e = (Env *)malloc(sizeof(Env));
    e->rc = 1;
    e->val = v;
    e->next = env_inc(next);
    return e;
}

static void env_dec(Env *e) {
    while (e) {
        if (--e->rc > 0) return;
        Env *nx = e->next;
        free(e);
        e = nx;
    }
}

static uint64_t env_get(Env *e, uint64_t idx) {
    while (e && idx > 0) {
        e = e->next;
        idx--;
    }
    return e ? e->val : 1ULL;
}

typedef struct Clos Clos;
typedef uint64_t (*ClosFn)(const Clos *self, Env *env);

struct Clos {
    ClosFn fn;
    uint64_t imm;
    Clos *c0;
    Clos *c1;
    Clos *c2;
};

static uint64_t clos_lit(const Clos *c, Env *env) { (void)env; return c->imm; }
static uint64_t clos_var(const Clos *c, Env *env) { return env_get(env, c->imm); }
static uint64_t clos_add(const Clos *c, Env *env) {
    return (c->c0->fn(c->c0, env) + c->c1->fn(c->c1, env)) % 1000000007ULL;
}
static uint64_t clos_mul(const Clos *c, Env *env) {
    return (c->c0->fn(c->c0, env) * c->c1->fn(c->c1, env)) % 1000000007ULL;
}
static uint64_t clos_xor(const Clos *c, Env *env) {
    return (c->c0->fn(c->c0, env) ^ c->c1->fn(c->c1, env)) % 1000000007ULL;
}
static uint64_t clos_let(const Clos *c, Env *env) {
    uint64_t v = c->c0->fn(c->c0, env);
    Env *e1 = env_cons(v, env);
    uint64_t r = c->c1->fn(c->c1, e1);
    env_dec(e1);
    return r;
}
static uint64_t clos_ifnz(const Clos *c, Env *env) {
    if ((c->c0->fn(c->c0, env) % 2ULL) == 0ULL) return c->c1->fn(c->c1, env);
    return c->c2->fn(c->c2, env);
}
static uint64_t clos_pipe(const Clos *c, Env *env) {
    uint64_t vx = c->c0->fn(c->c0, env);
    Env *e1 = env_cons((vx + 1ULL) % 1000000007ULL, env);
    Env *e2 = env_cons(vx, e1);
    uint64_t r = c->c1->fn(c->c1, e2);
    env_dec(e2);
    env_dec(e1);
    return r;
}
static uint64_t clos_comp(const Clos *c, Env *env) {
    uint64_t v = c->c1->fn(c->c1, env);
    Env *e1 = env_cons(v, env);
    uint64_t r = c->c0->fn(c->c0, e1);
    env_dec(e1);
    return r;
}

static Clos *mk_clos(ClosFn fn, uint64_t imm, Clos *c0, Clos *c1, Clos *c2) {
    Clos *c = (Clos *)malloc(sizeof(Clos));
    c->fn = fn; c->imm = imm; c->c0 = c0; c->c1 = c1; c->c2 = c2;
    return c;
}

static void free_clos(Clos *c) {
    if (!c) return;
    free_clos(c->c0);
    free_clos(c->c1);
    free_clos(c->c2);
    free(c);
}

typedef enum { E_LIT, E_VAR, E_ADD, E_MUL, E_XOR, E_LET, E_IF, E_PIPE } ETag;
typedef struct Expr {
    ETag tag;
    uint64_t imm;
    struct Expr *a, *b, *c;
} Expr;

static Expr *mk_expr_node(ETag tag, uint64_t imm, Expr *a, Expr *b, Expr *c) {
    Expr *e = (Expr *)malloc(sizeof(Expr));
    e->tag = tag; e->imm = imm; e->a = a; e->b = b; e->c = c;
    return e;
}

static void free_expr(Expr *e) {
    if (!e) return;
    free_expr(e->a); free_expr(e->b); free_expr(e->c);
    free(e);
}

static Expr *mk_expr(uint64_t d, uint64_t s) {
    if (d == 0) {
        if ((s % 3ULL) == 0ULL) return mk_expr_node(E_LIT, (s % 97ULL) + 1ULL, NULL, NULL, NULL);
        return mk_expr_node(E_VAR, s % 5ULL, NULL, NULL, NULL);
    }
    uint64_t s1 = (s * 31ULL + 7ULL) % 10007ULL;
    uint64_t s2 = (s * 17ULL + 13ULL) % 10007ULL;
    switch (s % 6ULL) {
        case 0: return mk_expr_node(E_ADD, 0, mk_expr(d - 1, s1), mk_expr(d - 1, s2), NULL);
        case 1: return mk_expr_node(E_MUL, 0, mk_expr(d - 1, s1), mk_expr(d - 1, s2), NULL);
        case 2: return mk_expr_node(E_XOR, 0, mk_expr(d - 1, s1), mk_expr(d - 1, s2), NULL);
        case 3: return mk_expr_node(E_LET, 0, mk_expr(d - 1, s1), mk_expr(d - 1, s2), NULL);
        case 4: return mk_expr_node(E_IF, 0, mk_expr(d - 1, s1), mk_expr(d - 1, s2), mk_expr(d - 1, s1 + s2));
        default: return mk_expr_node(E_PIPE, 0, mk_expr(d - 1, s1), mk_expr(d - 1, s2), NULL);
    }
}

static Clos *compile_expr(const Expr *e) {
    switch (e->tag) {
        case E_LIT: return mk_clos(clos_lit, e->imm, NULL, NULL, NULL);
        case E_VAR: return mk_clos(clos_var, e->imm, NULL, NULL, NULL);
        case E_ADD: return mk_clos(clos_add, 0, compile_expr(e->a), compile_expr(e->b), NULL);
        case E_MUL: return mk_clos(clos_mul, 0, compile_expr(e->a), compile_expr(e->b), NULL);
        case E_XOR: return mk_clos(clos_xor, 0, compile_expr(e->a), compile_expr(e->b), NULL);
        case E_LET: return mk_clos(clos_let, 0, compile_expr(e->a), compile_expr(e->b), NULL);
        case E_IF:  return mk_clos(clos_ifnz, 0, compile_expr(e->a), compile_expr(e->b), compile_expr(e->c));
        default:    return mk_clos(clos_pipe, 0, compile_expr(e->a), compile_expr(e->b), NULL);
    }
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: closure-interp N\n"); return 1; }
    uint64_t n = strtoull(argv[1], NULL, 10);
    Env *base = NULL;
    for (int k = 7; k >= 0; k--) {
        Env *nb = env_cons((uint64_t)k * 13ULL + 5ULL, base);
        env_dec(base);
        base = nb;
    }
    uint64_t acc = 17;
    for (uint64_t r = 0; r < n; r++) {
        Expr *e1 = mk_expr(5, r * 19ULL + 3ULL);
        Expr *e2 = mk_expr(4, r * 23ULL + 11ULL);
        Clos *f = mk_clos(clos_comp, 0, compile_expr(e1), compile_expr(e2), NULL);
        free_expr(e1);
        free_expr(e2);
        for (uint64_t j = 0; j < 50; j++) {
            uint64_t i = r * 50ULL + j;
            Env *e_inner = env_cons((acc + i) % 1009ULL, base);
            Env *env = env_cons((i * 7ULL + 3ULL) % 997ULL, e_inner);
            uint64_t res = f->fn(f, env);
            env_dec(env);
            env_dec(e_inner);
            acc = (acc * 131ULL + res) % 1000000007ULL;
        }
        free_clos(f);
    }
    env_dec(base);
    printf("%llu\n", (unsigned long long)acc);
    return 0;
}

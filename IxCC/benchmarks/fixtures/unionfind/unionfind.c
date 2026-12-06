#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static inline uint32_t uf_find(uint32_t *parent, uint32_t x) {
    while (parent[x] != x) {
        uint32_t gp = parent[parent[x]];
        parent[x] = gp;
        x = gp;
    }
    return x;
}

static inline void uf_union(uint32_t *parent, uint32_t *rank, uint32_t a, uint32_t b) {
    uint32_t ra = uf_find(parent, a);
    uint32_t rb = uf_find(parent, b);
    if (ra == rb) return;
    uint32_t rka = rank[ra];
    uint32_t rkb = rank[rb];
    if (rka < rkb) {
        parent[ra] = rb;
    } else if (rka > rkb) {
        parent[rb] = ra;
    } else {
        parent[rb] = ra;
        rank[ra] = rka + 1u;
    }
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: unionfind N\n"); return 1; }
    size_t n = (size_t)strtoull(argv[1], NULL, 10);
    if (n == 0) { printf("0\n"); return 0; }
    uint32_t *parent = (uint32_t *)malloc(n * sizeof(uint32_t));
    uint32_t *rank = (uint32_t *)calloc(n, sizeof(uint32_t));
    for (size_t i = 0; i < n; i++) parent[i] = (uint32_t)i;
    uint32_t seed = 0x12345678u;
    for (size_t i = 0; i < n * 2; i++) {
        seed = seed * 1664525u + 1013904223u;
        uint32_t a = (uint32_t)((size_t)seed % n);
        seed = seed * 1664525u + 1013904223u;
        uint32_t b = (uint32_t)((size_t)seed % n);
        uf_union(parent, rank, a, b);
    }
    uint64_t comps = 0, h = 0;
    for (size_t i = 0; i < n; i++) {
        uint32_t root = uf_find(parent, (uint32_t)i);
        if ((size_t)root == i) comps++;
        h = (h * 131ULL + root) % 1000000007ULL;
    }
    free(parent);
    free(rank);
    printf("%llu\n", (unsigned long long)(comps * 1000000007ULL + h));
    return 0;
}

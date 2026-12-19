#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline uint32_t hash32(uint32_t k) {
    uint32_t x = k ^ (k >> 16);
    x *= 0x85ebca6bu;
    x ^= x >> 13;
    x *= 0xc2b2ae35u;
    return x ^ (x >> 16);
}

typedef struct {
    uint32_t *keys;
    uint32_t *vals;
    size_t len;
    size_t cap;
} HMap;

static HMap empty_map(size_t cap) {
    HMap m;
    m.keys = (uint32_t *)calloc(cap, sizeof(uint32_t));
    m.vals = (uint32_t *)calloc(cap, sizeof(uint32_t));
    m.len = 0;
    m.cap = cap;
    return m;
}

static inline void probe_insert(uint32_t *keys, uint32_t *vals, size_t mask, uint32_t k, uint32_t v, size_t *len) {
    size_t idx = (size_t)hash32(k) & mask;
    for (;;) {
        uint32_t cur = keys[idx];
        if (cur == 0u) {
            keys[idx] = k;
            vals[idx] = v;
            (*len)++;
            return;
        }
        if (cur == k) {
            vals[idx] = v;
            return;
        }
        idx = (idx + 1u) & mask;
    }
}

static void rehash(HMap *m) {
    size_t ncap = m->cap * 2u;
    size_t nmask = ncap - 1u;
    uint32_t *nkeys = (uint32_t *)calloc(ncap, sizeof(uint32_t));
    uint32_t *nvals = (uint32_t *)calloc(ncap, sizeof(uint32_t));
    size_t nlen = 0;
    for (size_t i = 0; i < m->cap; i++) {
        uint32_t k = m->keys[i];
        if (k != 0u) {
            probe_insert(nkeys, nvals, nmask, k, m->vals[i], &nlen);
        }
    }
    free(m->keys);
    free(m->vals);
    m->keys = nkeys;
    m->vals = nvals;
    m->len = nlen;
    m->cap = ncap;
}

static inline void hm_insert(HMap *m, uint32_t k, uint32_t v) {
    if ((m->len + 1u) * 8u >= m->cap * 5u) rehash(m);
    probe_insert(m->keys, m->vals, m->cap - 1u, k, v, &m->len);
}

static inline uint32_t hm_get(const HMap *m, uint32_t k) {
    size_t mask = m->cap - 1u;
    size_t idx = (size_t)hash32(k) & mask;
    for (;;) {
        uint32_t cur = m->keys[idx];
        if (cur == 0u) return 0u;
        if (cur == k) return m->vals[idx];
        idx = (idx + 1u) & mask;
    }
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: hash-map N\n"); return 1; }
    size_t n = (size_t)strtoull(argv[1], NULL, 10);
    HMap m = empty_map(16);
    size_t key_mod = n == 0 ? 1 : n * 2;
    for (size_t i = 0; i < n; i++) {
        uint32_t raw = (uint32_t)i * 2654435761u + 17u;
        uint32_t k = (uint32_t)(((size_t)raw % key_mod) + 1u);
        uint32_t v = (uint32_t)(((i * 131ULL + 7ULL) % 1000000007ULL) + 1ULL);
        hm_insert(&m, k, v);
    }
    size_t q_mod = n == 0 ? 1 : n * 3;
    uint64_t hits = 0, acc = 0;
    for (size_t i = 0; i < n * 2; i++) {
        uint32_t raw = (uint32_t)i * 1103515245u + 12345u;
        uint32_t k = (uint32_t)(((size_t)raw % q_mod) + 1u);
        uint32_t v = hm_get(&m, k);
        if (v != 0u) {
            hits++;
            acc = (acc * 31ULL + v) % 1000000007ULL;
        }
    }
    for (size_t i = 0; i < n / 2; i++) {
        uint32_t raw = (uint32_t)i * 2654435761u + 17u;
        uint32_t k = (uint32_t)(((size_t)raw % key_mod) + 1u);
        uint32_t cur = hm_get(&m, k);
        hm_insert(&m, k, cur + (uint32_t)(i + 1u));
    }
    uint64_t final_hash = (m.len + hits + acc) % 1000000007ULL;
    for (size_t i = 0; i < n / 4; i++) {
        uint32_t raw = (uint32_t)i * 2654435761u + 17u;
        uint32_t k = (uint32_t)(((size_t)raw % key_mod) + 1u);
        uint32_t v = hm_get(&m, k);
        final_hash = (final_hash * 131ULL + v) % 1000000007ULL;
    }
    free(m.keys);
    free(m.vals);
    printf("%llu\n", (unsigned long long)final_hash);
    return 0;
}

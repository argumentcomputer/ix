#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t run_kernel_a(size_t passes) {
    const size_t len = 131072;
    uint8_t *a = (uint8_t *)malloc(len);
    uint8_t *b = (uint8_t *)malloc(len);
    for (size_t i = 0; i < len; i++) {
        a[i] = (uint8_t)((i * 37u + 11u) & 0xffu);
        b[i] = (uint8_t)((i * 73u + 29u) & 0xffu);
    }
    for (size_t p = 0; p < passes; p++) {
        for (size_t i = 0; i < len; i++) {
            a[i] = (uint8_t)((a[i] ^ b[i]) + 17u);
        }
        uint8_t *tmp = a; a = b; b = tmp;
    }
    uint64_t h = 0;
    for (size_t i = 0; i < len; i++) {
        h = (h * 131ULL + b[i]) % 1000000007ULL;
    }
    free(a); free(b);
    return h;
}

static uint64_t run_kernel_b(size_t passes) {
    const size_t len = 65536;
    uint32_t *u = (uint32_t *)malloc(len * sizeof(uint32_t));
    uint32_t *v = (uint32_t *)calloc(len, sizeof(uint32_t));
    for (size_t i = 0; i < len; i++) {
        u[i] = (uint32_t)i * 2654435761u + 17u;
    }
    for (size_t p = 0; p < passes; p++) {
        v[0] = u[0];
        for (size_t i = 1; i < len - 1; i++) {
            v[i] = u[i - 1] + (u[i] << 1) + u[i + 1];
        }
        v[len - 1] = u[len - 1];
        uint32_t *tmp = u; u = v; v = tmp;
    }
    uint64_t h = 0;
    for (size_t i = 0; i < len; i++) {
        h = (h * 131ULL + u[i]) % 1000000007ULL;
    }
    free(u); free(v);
    return h;
}

static uint64_t run_kernel_c(size_t gens) {
    const size_t w = 128, h = 128, sz = w * h;
    uint8_t *cur = (uint8_t *)calloc(sz, 1);
    uint8_t *nxt = (uint8_t *)calloc(sz, 1);
    for (size_t r = 1; r < h - 1; r++) {
        for (size_t c = 1; c < w - 1; c++) {
            if (((r * 31u + c * 17u + r * c * 7u) % 5u) == 0u) {
                cur[r * w + c] = 1u;
            }
        }
    }
    for (size_t g = 0; g < gens; g++) {
        for (size_t r = 1; r < h - 1; r++) {
            size_t rp = (r - 1) * w, rc = r * w, rn = (r + 1) * w;
            for (size_t c = 1; c < w - 1; c++) {
                uint8_t nb = (uint8_t)(
                    cur[rp + c - 1] + cur[rp + c] + cur[rp + c + 1] +
                    cur[rc + c - 1] +               cur[rc + c + 1] +
                    cur[rn + c - 1] + cur[rn + c] + cur[rn + c + 1]);
                uint8_t cell = cur[rc + c];
                nxt[rc + c] = (nb == 3u || (cell == 1u && nb == 2u)) ? 1u : 0u;
            }
        }
        uint8_t *tmp = cur; cur = nxt; nxt = tmp;
    }
    uint64_t hash = 0;
    for (size_t i = 0; i < sz; i++) {
        hash = (hash * 131ULL + cur[i]) % 1000000007ULL;
    }
    free(cur); free(nxt);
    return hash;
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: vec-stencil N\n"); return 1; }
    size_t n = (size_t)strtoull(argv[1], NULL, 10);
    uint64_t ha = run_kernel_a(n / 5);
    uint64_t hb = run_kernel_b(n / 10);
    uint64_t hc = run_kernel_c(n / 4);
    uint64_t ans = (ha * 1000003ULL + hb * 131ULL + hc) % 1000000007ULL;
    printf("%llu\n", (unsigned long long)ans);
    return 0;
}

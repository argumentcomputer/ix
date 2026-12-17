#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static inline uint32_t rotl32(uint32_t x, uint32_t c) {
    return (x << c) | (x >> (32u - c));
}

static inline void qr(uint32_t st[16], int a, int b, int c, int d) {
    uint32_t va = st[a], vb = st[b], vc = st[c], vd = st[d];
    va += vb; vd = rotl32(vd ^ va, 16);
    vc += vd; vb = rotl32(vb ^ vc, 12);
    va += vb; vd = rotl32(vd ^ va, 8);
    vc += vd; vb = rotl32(vb ^ vc, 7);
    st[a] = va; st[b] = vb; st[c] = vc; st[d] = vd;
}

static void chacha_block(uint32_t out[16], uint32_t counter) {
    static const uint32_t init[16] = {
        0x61707865u, 0x3320646eu, 0x79622d32u, 0x6b206574u,
        0x03020100u, 0x07060504u, 0x0b0a0908u, 0x0f0e0d0cu,
        0x13121110u, 0x17161514u, 0x1b1a1918u, 0x1f1e1d1cu,
        0u,          0x00000000u, 0x4a000000u, 0x00000000u
    };
    uint32_t st[16];
    for (int i = 0; i < 16; i++) st[i] = init[i];
    st[12] = counter;
    for (int r = 0; r < 10; r++) {
        qr(st, 0, 4, 8, 12);
        qr(st, 1, 5, 9, 13);
        qr(st, 2, 6, 10, 14);
        qr(st, 3, 7, 11, 15);
        qr(st, 0, 5, 10, 15);
        qr(st, 1, 6, 11, 12);
        qr(st, 2, 7, 8, 13);
        qr(st, 3, 4, 9, 14);
    }
    for (int i = 0; i < 16; i++) {
        out[i] = st[i] + (i == 12 ? counter : init[i]);
    }
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: chacha20 N\n");
        return 1;
    }
    size_t n = (size_t)strtoull(argv[1], NULL, 10);
    uint8_t *buf = (uint8_t *)malloc(n > 0 ? n : 1);
    if (!buf) return 2;
    for (size_t i = 0; i < n; i++) {
        buf[i] = (uint8_t)((i * 31u + 17u) & 0xffu);
    }
    size_t full_blocks = n / 64;
    uint32_t ks[16];
    for (size_t b = 0; b < full_blocks; b++) {
        chacha_block(ks, (uint32_t)(b + 1));
        size_t off = b * 64;
        for (int w = 0; w < 16; w++) {
            uint32_t word = ks[w];
            size_t base = off + (size_t)w * 4;
            buf[base]     ^= (uint8_t)(word & 0xffu);
            buf[base + 1] ^= (uint8_t)((word >> 8) & 0xffu);
            buf[base + 2] ^= (uint8_t)((word >> 16) & 0xffu);
            buf[base + 3] ^= (uint8_t)((word >> 24) & 0xffu);
        }
    }
    size_t rem = n % 64;
    if (rem > 0) {
        chacha_block(ks, (uint32_t)(full_blocks + 1));
        size_t off = full_blocks * 64;
        for (size_t j = 0; j < rem; j++) {
            uint32_t word = ks[j / 4];
            uint8_t kb = (uint8_t)((word >> ((j % 4) * 8)) & 0xffu);
            buf[off + j] ^= kb;
        }
    }
    uint64_t h = 0;
    for (size_t i = 0; i < n; i++) {
        h = (h * 131ULL + buf[i]) % 1000000007ULL;
    }
    free(buf);
    printf("%llu\n", (unsigned long long)h);
    return 0;
}

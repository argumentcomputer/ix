/*
 * Minimal self-contained BLAKE3-256 implementation for IxOS Stage 1 tender
 * (public-domain BLAKE3 specification, 32-byte output).
 */
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define B3_CHUNK_LEN 1024
#define B3_BLOCK_LEN 64
#define B3_CHUNK_START 1u
#define B3_CHUNK_END   2u
#define B3_PARENT      4u
#define B3_ROOT        8u

static const uint32_t B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

static const uint8_t B3_MSG_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32 - n));
}

static inline uint32_t load32_le(const uint8_t *p) {
    return ((uint32_t)p[0]) | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline void store32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline void b3_g(uint32_t s[16], size_t a, size_t b, size_t c, size_t d,
                        uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my;
    s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 7);
}

static void b3_round(uint32_t s[16], const uint32_t m[16]) {
    b3_g(s, 0, 4,  8, 12, m[0],  m[1]);
    b3_g(s, 1, 5,  9, 13, m[2],  m[3]);
    b3_g(s, 2, 6, 10, 14, m[4],  m[5]);
    b3_g(s, 3, 7, 11, 15, m[6],  m[7]);
    b3_g(s, 0, 5, 10, 15, m[8],  m[9]);
    b3_g(s, 1, 6, 11, 12, m[10], m[11]);
    b3_g(s, 2, 7,  8, 13, m[12], m[13]);
    b3_g(s, 3, 4,  9, 14, m[14], m[15]);
}

static void b3_compress(const uint32_t cv[8], const uint8_t block[B3_BLOCK_LEN],
                        uint32_t block_len, uint64_t counter, uint32_t flags,
                        uint32_t out[16]) {
    uint32_t m[16], m2[16];
    for (int i = 0; i < 16; i++) m[i] = load32_le(block + 4 * i);
    uint32_t s[16] = {
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        B3_IV[0], B3_IV[1], B3_IV[2], B3_IV[3],
        (uint32_t)counter, (uint32_t)(counter >> 32), block_len, flags
    };
    for (int r = 0; r < 7; r++) {
        b3_round(s, m);
        if (r < 6) {
            for (int i = 0; i < 16; i++) m2[i] = m[B3_MSG_PERM[i]];
            memcpy(m, m2, sizeof(m));
        }
    }
    for (int i = 0; i < 8; i++) {
        out[i] = s[i] ^ s[i + 8];
        out[i + 8] = s[i + 8] ^ cv[i];
    }
}

typedef struct {
    uint32_t cv[8];
    uint8_t  block[B3_BLOCK_LEN];
    uint32_t block_len;
    uint64_t counter;
    uint32_t flags;
} B3Out;

static void b3_out_cv(const B3Out *o, uint32_t cv_out[8]) {
    uint32_t words[16];
    b3_compress(o->cv, o->block, o->block_len, o->counter, o->flags, words);
    memcpy(cv_out, words, 8 * sizeof(uint32_t));
}

static B3Out b3_parent_out(const uint32_t left[8], const uint32_t right[8]) {
    B3Out o;
    memcpy(o.cv, B3_IV, sizeof(B3_IV));
    for (int i = 0; i < 8; i++) {
        store32_le(o.block + 4 * i, left[i]);
        store32_le(o.block + 32 + 4 * i, right[i]);
    }
    o.block_len = B3_BLOCK_LEN;
    o.counter = 0;
    o.flags = B3_PARENT;
    return o;
}

static B3Out b3_chunk_out(const uint8_t *data, size_t len, uint64_t chunk_idx) {
    uint32_t cv[8];
    memcpy(cv, B3_IV, sizeof(B3_IV));
    size_t pos = 0;
    uint32_t blocks = 0;
    while (len - pos > B3_BLOCK_LEN) {
        uint32_t words[16];
        uint32_t fl = (blocks == 0) ? B3_CHUNK_START : 0u;
        b3_compress(cv, data + pos, B3_BLOCK_LEN, chunk_idx, fl, words);
        memcpy(cv, words, 8 * sizeof(uint32_t));
        pos += B3_BLOCK_LEN;
        blocks++;
    }
    B3Out o;
    memcpy(o.cv, cv, sizeof(cv));
    memset(o.block, 0, B3_BLOCK_LEN);
    size_t rem = len - pos;
    if (rem > 0) memcpy(o.block, data + pos, rem);
    o.block_len = (uint32_t)rem;
    o.counter = chunk_idx;
    o.flags = ((blocks == 0) ? B3_CHUNK_START : 0u) | B3_CHUNK_END;
    return o;
}

void ixos_blake3_256(const uint8_t *input, size_t len, uint8_t out[32]) {
    uint32_t stack[54][8];
    size_t sp = 0;
    uint64_t chunk_idx = 0;

    if (len <= B3_CHUNK_LEN) {
        B3Out root = b3_chunk_out(input, len, 0);
        uint32_t words[16];
        b3_compress(root.cv, root.block, root.block_len, root.counter, root.flags | B3_ROOT, words);
        for (int i = 0; i < 8; i++) store32_le(out + 4 * i, words[i]);
        return;
    }

    size_t pos = 0;
    while (len - pos > B3_CHUNK_LEN) {
        B3Out co = b3_chunk_out(input + pos, B3_CHUNK_LEN, chunk_idx);
        uint32_t new_cv[8];
        b3_out_cv(&co, new_cv);
        uint64_t total = chunk_idx + 1;
        while ((total & 1u) == 0u) {
            B3Out po = b3_parent_out(stack[--sp], new_cv);
            b3_out_cv(&po, new_cv);
            total >>= 1;
        }
        memcpy(stack[sp++], new_cv, sizeof(new_cv));
        pos += B3_CHUNK_LEN;
        chunk_idx++;
    }

    B3Out out_node = b3_chunk_out(input + pos, len - pos, chunk_idx);
    while (sp > 0) {
        uint32_t right[8];
        b3_out_cv(&out_node, right);
        out_node = b3_parent_out(stack[--sp], right);
    }
    uint32_t words[16];
    b3_compress(out_node.cv, out_node.block, out_node.block_len, out_node.counter,
                out_node.flags | B3_ROOT, words);
    for (int i = 0; i < 8; i++) store32_le(out + 4 * i, words[i]);
}

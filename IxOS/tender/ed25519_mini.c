/*
 * Minimal freestanding zero-libc C11 SHA-512 (FIPS 180-4) + Ed25519 (RFC 8032)
 * signature verifier for `ixosd-native` (`IxOS/tender/ed25519_mini.c`).
 *
 * Matches `IxOS.NetAsymCrypto.ed25519Verify` bit-for-bit:
 * - Zero dynamic allocation (100% stack-allocated, no libc beyond stdint/stddef/stdbool/string);
 * - Strict canonical scalar check `S < L` (defeating signature malleability);
 * - Strict canonical point decoding for both `A` and `R` (`y < p`, square-root check,
 *   and rejection of non-canonical negative zero `x == 0 && sign_bit == 1`);
 * - Complete extended twisted Edwards group verification `[S]B = R + [k]A`.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* ========================= FIPS 180-4 SHA-512 ========================= */

static const uint64_t SHA512_K[80] = {
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

typedef struct {
    uint64_t h[8];
    uint8_t  buf[128];
    size_t   buf_len;
    uint64_t total_lo;
    uint64_t total_hi;
} Sha512Ctx;

static inline uint64_t rotr64(uint64_t x, unsigned n) {
    return (x >> n) | (x << (64u - n));
}

static inline uint64_t load64_be(const uint8_t *p) {
    return ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) |
           ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
           ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) |
           ((uint64_t)p[6] << 8)  |  (uint64_t)p[7];
}

static inline void store64_be(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v >> 56);
    p[1] = (uint8_t)(v >> 48);
    p[2] = (uint8_t)(v >> 40);
    p[3] = (uint8_t)(v >> 32);
    p[4] = (uint8_t)(v >> 24);
    p[5] = (uint8_t)(v >> 16);
    p[6] = (uint8_t)(v >> 8);
    p[7] = (uint8_t)v;
}

static void sha512_compress(uint64_t h[8], const uint8_t block[128]) {
    uint64_t w[80];
    for (int i = 0; i < 16; i++) {
        w[i] = load64_be(block + 8 * i);
    }
    for (int i = 16; i < 80; i++) {
        uint64_t s0 = rotr64(w[i - 15], 1u) ^ rotr64(w[i - 15], 8u) ^ (w[i - 15] >> 7);
        uint64_t s1 = rotr64(w[i - 2], 19u) ^ rotr64(w[i - 2], 61u) ^ (w[i - 2] >> 6);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint64_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint64_t e = h[4], f = h[5], g = h[6], hh = h[7];

    for (int i = 0; i < 80; i++) {
        uint64_t S1  = rotr64(e, 14u) ^ rotr64(e, 18u) ^ rotr64(e, 41u);
        uint64_t ch  = (e & f) ^ ((~e) & g);
        uint64_t t1  = hh + S1 + ch + SHA512_K[i] + w[i];
        uint64_t S0  = rotr64(a, 28u) ^ rotr64(a, 34u) ^ rotr64(a, 39u);
        uint64_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint64_t t2  = S0 + maj;

        hh = g;
        g  = f;
        f  = e;
        e  = d + t1;
        d  = c;
        c  = b;
        b  = a;
        a  = t1 + t2;
    }

    h[0] += a;
    h[1] += b;
    h[2] += c;
    h[3] += d;
    h[4] += e;
    h[5] += f;
    h[6] += g;
    h[7] += hh;
}

static void sha512_init(Sha512Ctx *ctx) {
    ctx->h[0] = 0x6a09e667f3bcc908ULL;
    ctx->h[1] = 0xbb67ae8584caa73bULL;
    ctx->h[2] = 0x3c6ef372fe94f82bULL;
    ctx->h[3] = 0xa54ff53a5f1d36f1ULL;
    ctx->h[4] = 0x510e527fade682d1ULL;
    ctx->h[5] = 0x9b05688c2b3e6c1fULL;
    ctx->h[6] = 0x1f83d9abfb41bd6bULL;
    ctx->h[7] = 0x5be0cd19137e2179ULL;
    ctx->buf_len  = 0u;
    ctx->total_lo = 0ULL;
    ctx->total_hi = 0ULL;
}

static void sha512_update(Sha512Ctx *ctx, const uint8_t *data, size_t len) {
    if (len == 0u) return;
    uint64_t prev_lo = ctx->total_lo;
    ctx->total_lo += (uint64_t)len;
    if (ctx->total_lo < prev_lo) ctx->total_hi++;

    size_t pos = 0u;
    if (ctx->buf_len > 0u) {
        size_t need = 128u - ctx->buf_len;
        if (len < need) {
            memcpy(ctx->buf + ctx->buf_len, data, len);
            ctx->buf_len += len;
            return;
        }
        memcpy(ctx->buf + ctx->buf_len, data, need);
        sha512_compress(ctx->h, ctx->buf);
        ctx->buf_len = 0u;
        pos = need;
    }
    while (len - pos >= 128u) {
        sha512_compress(ctx->h, data + pos);
        pos += 128u;
    }
    size_t rem = len - pos;
    if (rem > 0u) {
        memcpy(ctx->buf, data + pos, rem);
        ctx->buf_len = rem;
    }
}

static void sha512_final(Sha512Ctx *ctx, uint8_t out[64]) {
    uint64_t bit_hi = (ctx->total_hi << 3) | (ctx->total_lo >> 61);
    uint64_t bit_lo = ctx->total_lo << 3;

    ctx->buf[ctx->buf_len++] = 0x80u;
    if (ctx->buf_len > 112u) {
        memset(ctx->buf + ctx->buf_len, 0, 128u - ctx->buf_len);
        sha512_compress(ctx->h, ctx->buf);
        ctx->buf_len = 0u;
    }
    memset(ctx->buf + ctx->buf_len, 0, 112u - ctx->buf_len);
    store64_be(ctx->buf + 112u, bit_hi);
    store64_be(ctx->buf + 120u, bit_lo);
    sha512_compress(ctx->h, ctx->buf);

    for (int i = 0; i < 8; i++) {
        store64_be(out + 8 * i, ctx->h[i]);
    }
}

/* ==================== Prime Field F_p (p = 2^255 - 19) ==================== */

/* Unsigned 16-limb radix-2^16 representation: normalized limbs are in [0, 65535]. */
typedef uint64_t Fe[16];

static const uint8_t ED25519_P_BYTES[32] = {
    0xedu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu,
    0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu,
    0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu,
    0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0x7fu
};

static const uint8_t ED25519_L[32] = {
    0xedu, 0xd3u, 0xf5u, 0x5cu, 0x1au, 0x63u, 0x12u, 0x58u,
    0xd6u, 0x9cu, 0xf7u, 0xa2u, 0xdeu, 0xf9u, 0xdeu, 0x14u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u,
    0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x10u
};

static const uint8_t ED25519_EXP_P58[32] = {
    0xfdu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu,
    0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu,
    0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu,
    0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0xffu, 0x0fu
};

static const Fe ED25519_D = {
    0x78a3ULL, 0x1359ULL, 0x4dcaULL, 0x75ebULL, 0xd8abULL, 0x4141ULL, 0x0a4dULL, 0x0070ULL,
    0xe898ULL, 0x7779ULL, 0x4079ULL, 0x8cc7ULL, 0xfe73ULL, 0x2b6fULL, 0x6ceeULL, 0x5203ULL
};

static const Fe ED25519_D2 = {
    0xf159ULL, 0x26b2ULL, 0x9b94ULL, 0xebd6ULL, 0xb156ULL, 0x8283ULL, 0x149aULL, 0x00e0ULL,
    0xd130ULL, 0xeef3ULL, 0x80f2ULL, 0x198eULL, 0xfce7ULL, 0x56dfULL, 0xd9dcULL, 0x2406ULL
};

static const Fe ED25519_SQRT_M1 = {
    0xa0b0ULL, 0x4a0eULL, 0x1b27ULL, 0xc4eeULL, 0xe478ULL, 0xad2fULL, 0x1806ULL, 0x2f43ULL,
    0xd7a7ULL, 0x3dfbULL, 0x0099ULL, 0x2b4dULL, 0xdf0bULL, 0x4fc1ULL, 0x2480ULL, 0x2b83ULL
};

static const Fe ED25519_BASE_X = {
    0xd51aULL, 0x8f25ULL, 0x2d60ULL, 0xc956ULL, 0xa7b2ULL, 0x9525ULL, 0xc760ULL, 0x692cULL,
    0xdc5cULL, 0xfdd6ULL, 0xe231ULL, 0xc0a4ULL, 0x53feULL, 0xcd6eULL, 0x36d3ULL, 0x2169ULL
};

static const Fe ED25519_BASE_Y = {
    0x6658ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL,
    0x6666ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL, 0x6666ULL
};

static const Fe ED25519_BASE_T = {
    0xdda3ULL, 0xa5b7ULL, 0x8ab3ULL, 0x6ddeULL, 0x52f5ULL, 0x7751ULL, 0x9f80ULL, 0x20f0ULL,
    0xe37dULL, 0x64abULL, 0x4e8eULL, 0x66eaULL, 0x7665ULL, 0xd78bULL, 0x5f0fULL, 0x6787ULL
};

static void fe_zero(Fe o) {
    memset(o, 0, sizeof(Fe));
}

static void fe_one(Fe o) {
    fe_zero(o);
    o[0] = 1ULL;
}

static void fe_copy(Fe o, const Fe a) {
    memcpy(o, a, sizeof(Fe));
}

static void fe_carry(Fe o) {
    for (int pass = 0; pass < 2; pass++) {
        uint64_t c = 0ULL;
        for (int i = 0; i < 16; i++) {
            uint64_t v = o[i] + c;
            o[i] = v & 0xFFFFULL;
            c = v >> 16;
        }
        o[0] += 38ULL * c;
    }
    uint64_t c = 0ULL;
    for (int i = 0; i < 16; i++) {
        uint64_t v = o[i] + c;
        o[i] = v & 0xFFFFULL;
        c = v >> 16;
    }
    if (c != 0ULL) {
        o[0] += 38ULL * c;
        for (int i = 0; i < 16; i++) {
            uint64_t v = o[i];
            o[i] = v & 0xFFFFULL;
            if (i < 15) o[i + 1] += v >> 16;
        }
    }
}

static void fe_reduce_canonical(Fe a) {
    static const Fe P_LIMBS = {
        0xFFEDULL, 0xFFFFULL, 0xFFFFULL, 0xFFFFULL,
        0xFFFFULL, 0xFFFFULL, 0xFFFFULL, 0xFFFFULL,
        0xFFFFULL, 0xFFFFULL, 0xFFFFULL, 0xFFFFULL,
        0xFFFFULL, 0xFFFFULL, 0xFFFFULL, 0x7FFFULL
    };
    fe_carry(a);
    for (int pass = 0; pass < 2; pass++) {
        Fe t;
        uint64_t borrow = 0ULL;
        for (int i = 0; i < 16; i++) {
            uint64_t sub = P_LIMBS[i] + borrow;
            if (a[i] >= sub) {
                t[i] = a[i] - sub;
                borrow = 0ULL;
            } else {
                t[i] = (a[i] + 0x10000ULL) - sub;
                borrow = 1ULL;
            }
        }
        if (borrow == 0ULL) {
            fe_copy(a, t);
        }
    }
}

static void fe_add(Fe out, const Fe a, const Fe b) {
    Fe r;
    for (int i = 0; i < 16; i++) {
        r[i] = a[i] + b[i];
    }
    fe_carry(r);
    fe_copy(out, r);
}

static void fe_sub(Fe out, const Fe a, const Fe b) {
    /* Add 4 * p = 2 * (2^256 - 38) so every limb difference is strictly positive. */
    Fe r;
    r[0] = a[0] + 0x1FFB4ULL - b[0];
    for (int i = 1; i < 16; i++) {
        r[i] = a[i] + 0x1FFFEULL - b[i];
    }
    fe_carry(r);
    fe_copy(out, r);
}

static void fe_neg(Fe out, const Fe a) {
    Fe z;
    fe_zero(z);
    fe_sub(out, z, a);
}

static void fe_mul(Fe out, const Fe a, const Fe b) {
    uint64_t t[31];
    memset(t, 0, sizeof(t));
    for (int i = 0; i < 16; i++) {
        for (int j = 0; j < 16; j++) {
            t[i + j] += a[i] * b[j];
        }
    }
    for (int i = 0; i < 15; i++) {
        t[i] += 38ULL * t[i + 16];
    }
    Fe r;
    for (int i = 0; i < 16; i++) {
        r[i] = t[i];
    }
    fe_carry(r);
    fe_copy(out, r);
}

static void fe_sq(Fe out, const Fe a) {
    fe_mul(out, a, a);
}

static void fe_pow(Fe out, const Fe base, const uint8_t exp_le[32]) {
    Fe acc, cur;
    fe_one(acc);
    fe_copy(cur, base);
    for (int i = 0; i < 32; i++) {
        uint8_t byte = exp_le[i];
        for (int bit = 0; bit < 8; bit++) {
            if ((byte >> bit) & 1u) {
                fe_mul(acc, acc, cur);
            }
            fe_sq(cur, cur);
        }
    }
    fe_copy(out, acc);
}

static bool fe_eq(const Fe a, const Fe b) {
    Fe ac, bc;
    fe_copy(ac, a);
    fe_copy(bc, b);
    fe_reduce_canonical(ac);
    fe_reduce_canonical(bc);
    uint64_t diff = 0ULL;
    for (int i = 0; i < 16; i++) {
        diff |= ac[i] ^ bc[i];
    }
    return diff == 0ULL;
}

static bool fe_is_zero(const Fe a) {
    Fe ac;
    fe_copy(ac, a);
    fe_reduce_canonical(ac);
    uint64_t acc = 0ULL;
    for (int i = 0; i < 16; i++) {
        acc |= ac[i];
    }
    return acc == 0ULL;
}

static void fe_from_bytes32(Fe out, const uint8_t bs[32]) {
    for (int i = 0; i < 16; i++) {
        out[i] = (uint64_t)bs[2 * i] | ((uint64_t)bs[2 * i + 1] << 8);
    }
}

/* ==================== Extended Twisted Edwards Curve ==================== */

typedef struct {
    Fe x;
    Fe y;
    Fe z;
    Fe t;
} EdPoint;

static void ed_identity(EdPoint *p) {
    fe_zero(p->x);
    fe_one(p->y);
    fe_one(p->z);
    fe_zero(p->t);
}

static void ed_basepoint(EdPoint *p) {
    fe_copy(p->x, ED25519_BASE_X);
    fe_copy(p->y, ED25519_BASE_Y);
    fe_one(p->z);
    fe_copy(p->t, ED25519_BASE_T);
}

static void ed_add(EdPoint *out, const EdPoint *p, const EdPoint *q) {
    Fe ymx1, ypx1, ymx2, ypx2, a, b, c, d, e, f, g, h, t1;
    fe_sub(ymx1, p->y, p->x);
    fe_sub(ymx2, q->y, q->x);
    fe_mul(a, ymx1, ymx2);

    fe_add(ypx1, p->y, p->x);
    fe_add(ypx2, q->y, q->x);
    fe_mul(b, ypx1, ypx2);

    fe_mul(t1, p->t, ED25519_D2);
    fe_mul(c, t1, q->t);

    fe_add(t1, p->z, p->z);
    fe_mul(d, t1, q->z);

    fe_sub(e, b, a);
    fe_sub(f, d, c);
    fe_add(g, d, c);
    fe_add(h, b, a);

    EdPoint r;
    fe_mul(r.x, e, f);
    fe_mul(r.y, g, h);
    fe_mul(r.z, f, g);
    fe_mul(r.t, e, h);
    *out = r;
}

static void ed_double(EdPoint *out, const EdPoint *p) {
    Fe a, b, z2, c, h, xpy, xpy2, e, g, f;
    fe_sq(a, p->x);
    fe_sq(b, p->y);
    fe_sq(z2, p->z);
    fe_add(c, z2, z2);
    fe_add(h, a, b);
    fe_add(xpy, p->x, p->y);
    fe_sq(xpy2, xpy);
    fe_sub(e, h, xpy2);
    fe_sub(g, a, b);
    fe_add(f, c, g);

    EdPoint r;
    fe_mul(r.x, e, f);
    fe_mul(r.y, g, h);
    fe_mul(r.z, f, g);
    fe_mul(r.t, e, h);
    *out = r;
}

static void ed_scalar_mul(EdPoint *out, const uint8_t scalar_le[32], const EdPoint *base) {
    EdPoint acc, cur;
    ed_identity(&acc);
    cur = *base;
    for (int i = 0; i < 32; i++) {
        uint8_t byte = scalar_le[i];
        for (int bit = 0; bit < 8; bit++) {
            if ((byte >> bit) & 1u) {
                ed_add(&acc, &acc, &cur);
            }
            ed_double(&cur, &cur);
        }
    }
    *out = acc;
}

static bool ed_point_eq(const EdPoint *p, const EdPoint *q) {
    if (fe_is_zero(p->z) || fe_is_zero(q->z)) return false;
    Fe xz1, xz2, yz1, yz2;
    fe_mul(xz1, p->x, q->z);
    fe_mul(xz2, q->x, p->z);
    fe_mul(yz1, p->y, q->z);
    fe_mul(yz2, q->y, p->z);
    return fe_eq(xz1, xz2) && fe_eq(yz1, yz2);
}

static bool bytes32_lt(const uint8_t a[32], const uint8_t b[32]) {
    for (int i = 31; i >= 0; i--) {
        if (a[i] < b[i]) return true;
        if (a[i] > b[i]) return false;
    }
    return false;
}

/* Strict RFC 8032 §5.1.3 canonical 32-byte point decoding matching `NetAsymCrypto.edDecodePoint`. */
static bool ed_decode_point(EdPoint *out, const uint8_t bs[32]) {
    uint8_t sign_bit = (uint8_t)((bs[31] >> 7) & 1u);
    uint8_t y_bytes[32];
    memcpy(y_bytes, bs, 32u);
    y_bytes[31] &= 0x7Fu;

    /* Reject non-canonical y >= p25519. */
    if (!bytes32_lt(y_bytes, ED25519_P_BYTES)) {
        return false;
    }

    Fe y, one, y2, u, v, dy2, v2, v3, v6, v7, uv3, uv7, pw, x0, x0_2, vx2, neg_u, x;
    fe_from_bytes32(y, y_bytes);
    fe_one(one);

    fe_sq(y2, y);
    fe_sub(u, y2, one);
    fe_mul(dy2, ED25519_D, y2);
    fe_add(v, dy2, one);

    fe_sq(v2, v);
    fe_mul(v3, v2, v);
    fe_sq(v6, v3);
    fe_mul(v7, v6, v);

    fe_mul(uv3, u, v3);
    fe_mul(uv7, u, v7);
    fe_pow(pw, uv7, ED25519_EXP_P58);
    fe_mul(x0, uv3, pw);

    fe_sq(x0_2, x0);
    fe_mul(vx2, v, x0_2);
    fe_neg(neg_u, u);

    if (fe_eq(vx2, u)) {
        fe_copy(x, x0);
    } else if (fe_eq(vx2, neg_u)) {
        fe_mul(x, x0, ED25519_SQRT_M1);
    } else {
        return false;
    }

    fe_reduce_canonical(x);
    if (fe_is_zero(x) && sign_bit == 1u) {
        return false;
    }
    if ((x[0] & 1ULL) != (uint64_t)sign_bit) {
        fe_neg(x, x);
        fe_reduce_canonical(x);
    }

    fe_copy(out->x, x);
    fe_copy(out->y, y);
    fe_one(out->z);
    fe_mul(out->t, x, y);
    return true;
}

/* Exact 512-bit little-endian modular reduction `out = hram mod L` (`0 <= out < L`). */
static void scalar_reduce64_mod_L(uint8_t out[32], const uint8_t hram[64]) {
    memset(out, 0, 32u);
    for (int bit = 511; bit >= 0; bit--) {
        uint8_t in_bit = (uint8_t)((hram[bit / 8] >> (bit % 8)) & 1u);
        uint32_t carry = (uint32_t)in_bit;
        for (int i = 0; i < 32; i++) {
            uint32_t v = ((uint32_t)out[i] << 1) | carry;
            out[i] = (uint8_t)(v & 0xFFu);
            carry  = v >> 8;
        }
        /* Since out < L < 2^253 before doubling, 2*out + in_bit < 2*L < 2^254 < 2^256. */
        if (!bytes32_lt(out, ED25519_L)) {
            uint32_t borrow = 0u;
            for (int i = 0; i < 32; i++) {
                uint32_t sub = (uint32_t)ED25519_L[i] + borrow;
                if ((uint32_t)out[i] >= sub) {
                    out[i] = (uint8_t)((uint32_t)out[i] - sub);
                    borrow = 0u;
                } else {
                    out[i] = (uint8_t)(((uint32_t)out[i] + 256u) - sub);
                    borrow = 1u;
                }
            }
        }
    }
}

/* ==================== Public RFC 8032 Ed25519 Verifier ==================== */

bool ixos_ed25519_verify(const uint8_t pub32[32],
                         const uint8_t *msg, size_t msg_len,
                         const uint8_t sig64[64]) {
    if (!pub32 || !sig64) return false;
    if (msg_len > 0u && !msg) return false;

    const uint8_t *r_bytes = sig64;
    const uint8_t *s_bytes = sig64 + 32;

    /* Strict RFC 8032 canonical S < L check (rejects malleable S >= L). */
    if (!bytes32_lt(s_bytes, ED25519_L)) {
        return false;
    }

    EdPoint ptA, ptR;
    if (!ed_decode_point(&ptA, pub32)) return false;
    if (!ed_decode_point(&ptR, r_bytes)) return false;

    /* k = SHA-512(R || A || M) mod L. */
    Sha512Ctx hctx;
    uint8_t hram[64];
    uint8_t k_scalar[32];
    sha512_init(&hctx);
    sha512_update(&hctx, r_bytes, 32u);
    sha512_update(&hctx, pub32, 32u);
    if (msg_len > 0u) {
        sha512_update(&hctx, msg, msg_len);
    }
    sha512_final(&hctx, hram);
    scalar_reduce64_mod_L(k_scalar, hram);

    /* Verify exact group equation [S]B = R + [k]A. */
    EdPoint base, lhs, kA, rhs;
    ed_basepoint(&base);
    ed_scalar_mul(&lhs, s_bytes, &base);
    ed_scalar_mul(&kA, k_scalar, &ptA);
    ed_add(&rhs, &ptR, &kA);
    return ed_point_eq(&lhs, &rhs);
}

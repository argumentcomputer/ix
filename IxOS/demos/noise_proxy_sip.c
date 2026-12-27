/*
 * Isolated Zero-Libc RFC 8439 ChaCha20-Poly1305 Transport Security & Authenticated
 * Remote Code Admission Proxy SIP (`noise_proxy_sip.c`)
 *
 * A capability-confined, zero-libc, zero-syscall x86-64 SIP that isolates ALL
 * session symmetric keys (`tx_key`, `rx_key`), monotonic 64-bit AEAD nonces,
 * RFC 8439 ChaCha20-Poly1305 AEAD cryptography, and an attenuated TCP-connect-only
 * `NetCap` `(net_req_cid, net_resp_cid)` from unprivileged application SIPs!
 *
 * Unprivileged clients on `(cli_req_cid, cli_resp_cid)` hold ZERO key material and
 * ZERO `NetCap`, speaking the canonical native `IxCC` heap ABI (`TlsProxyReq` /
 * `TlsProxyResp`, matching `ixos_net_abi.h` and `IxOS/NetCrypto.lean`):
 *
 *   - `CONNECT(ip4, port, peerName)` -> TCP connect + AEAD handshake -> `OK_CONN(connId)`
 *   - `SEND(connId, plaintext)`      -> seals `[seq:8B LE][len:4B LE][ct][tag:16B]` -> `OK_SENT`
 *   - `RECV(connId, maxLen)`         -> strict monotonic nonce replay check (`ERR(1)`) +
 *                                       constant-time Poly1305 verification (`ERR(13)`) ->
 *                                       `PF_R` `OK_BYTES(eof, plaintext)`
 *   - `FETCH_MODULE(ip4, port, path, expectedHash32)` -> fetches `.ixsip` over an
 *                                       authenticated AEAD tunnel, verifies exact 256-bit
 *                                       BLAKE3 hash against `expectedHash32` BEFORE calling
 *                                       `ixos_load_code` / `ixos_load_code_chunks`, refuses
 *                                       mismatched or tampered images fail-closed!
 *   - `CLOSE(connId)`, `STATS`, `QUIT(code)`.
 *
 * NOTE (Demo Static PSKs): The Noise transport in this proxy currently uses
 * deterministic demo static pre-shared keys (`IXOS_SESSION_KEY_C2S` /
 * `IXOS_SESSION_KEY_S2C`) until wired to `IxOS.NetHandshake`
 * (`Noise_XX_25519_ChaChaPoly_BLAKE3` is implemented and formally proved in
 * `IxOS/IxOS/NetHandshake.lean`).
 */

#include "ixos_net_abi.h"

#define PROXY_MAX_CONNS      8
#define PROXY_MAX_MOD_SLABS  8
#define PROXY_MAX_POLL_ITERS 40000ULL
#define PROXY_HDR_LEN        12ULL
#define PROXY_TAG_LEN        16ULL
#define PROXY_HS_C2S_SEQ     0xFFFFFFFFFFFFFFFEULL
#define PROXY_HS_S2C_SEQ     0xFFFFFFFFFFFFFFFFULL

#define PROXY_EPERM  1LL
#define PROXY_ENOENT 2LL
#define PROXY_EIO    5LL
#define PROXY_EBADF  9LL
#define PROXY_ENOMEM 12LL
#define PROXY_EACCES 13LL
#define PROXY_EINVAL 22LL
#define PROXY_EMFILE 24LL

/* Directional session keys held ONLY inside `noise_proxy_sip` & peer server (NEVER in clients!). */
static const uint8_t IXOS_SESSION_KEY_C2S[32] = {
    0x49, 0x78, 0x4f, 0x53, 0x2d, 0x43, 0x32, 0x53,
    0x10, 0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87,
    0x98, 0xa9, 0xba, 0xcb, 0xdc, 0xed, 0xfe, 0x0f,
    0x1f, 0x2e, 0x3d, 0x4c, 0x5b, 0x6a, 0x79, 0x88
};

static const uint8_t IXOS_SESSION_KEY_S2C[32] = {
    0x49, 0x78, 0x4f, 0x53, 0x2d, 0x53, 0x32, 0x43,
    0xf1, 0xe2, 0xd3, 0xc4, 0xb5, 0xa6, 0x97, 0x88,
    0x79, 0x6a, 0x5b, 0x4c, 0x3d, 0x2e, 0x1f, 0x00,
    0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18
};

/* ==================== Zero-Libc Memory & Endian Helpers ==================== */

static void prx_zero_mem(void *p, uint64_t n) {
    volatile uint8_t *d = (volatile uint8_t *)p;
    for (uint64_t i = 0ULL; i < n; i++) d[i] = 0U;
}

static void prx_copy_mem(void *dst, const void *src, uint64_t n) {
    volatile uint8_t *d = (volatile uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (uint64_t i = 0ULL; i < n; i++) d[i] = s[i];
}

static int prx_ct_eq(const uint8_t *a, const uint8_t *b, uint64_t n) {
    uint8_t diff = 0U;
    for (uint64_t i = 0ULL; i < n; i++) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return (diff == 0U) ? 1 : 0;
}

static inline uint32_t le32_load(const uint8_t *p) {
    return ((uint32_t)p[0]) | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline void le32_store(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
    p[2] = (uint8_t)((v >> 16) & 0xFFU);
    p[3] = (uint8_t)((v >> 24) & 0xFFU);
}

static inline uint64_t le64_load(const uint8_t *p) {
    return (uint64_t)le32_load(p) | ((uint64_t)le32_load(p + 4) << 32);
}

static inline void le64_store(uint8_t *p, uint64_t v) {
    le32_store(p, (uint32_t)(v & 0xFFFFFFFFULL));
    le32_store(p + 4, (uint32_t)(v >> 32));
}

static inline uint32_t rotl32(uint32_t x, uint32_t n) {
    return (x << n) | (x >> (32U - n));
}

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

/* ==================== Pure Freestanding RFC 8439 ChaCha20 ==================== */

static inline void chacha_qr(uint32_t s[16], int a, int b, int c, int d) {
    s[a] += s[b]; s[d] = rotl32(s[d] ^ s[a], 16U);
    s[c] += s[d]; s[b] = rotl32(s[b] ^ s[c], 12U);
    s[a] += s[b]; s[d] = rotl32(s[d] ^ s[a], 8U);
    s[c] += s[d]; s[b] = rotl32(s[b] ^ s[c], 7U);
}

static void chacha20_block(const uint8_t key[32], uint32_t counter,
                           const uint8_t nonce[12], uint8_t out[64]) {
    uint32_t st[16];
    uint32_t ws[16];
    st[0]  = 0x61707865U;
    st[1]  = 0x3320646EU;
    st[2]  = 0x79622D32U;
    st[3]  = 0x6B206574U;
    for (int i = 0; i < 8; i++) st[4 + i] = le32_load(key + 4 * i);
    st[12] = counter;
    st[13] = le32_load(nonce + 0);
    st[14] = le32_load(nonce + 4);
    st[15] = le32_load(nonce + 8);

    for (int i = 0; i < 16; i++) ws[i] = st[i];
    for (int r = 0; r < 10; r++) {
        chacha_qr(ws, 0, 4,  8, 12);
        chacha_qr(ws, 1, 5,  9, 13);
        chacha_qr(ws, 2, 6, 10, 14);
        chacha_qr(ws, 3, 7, 11, 15);
        chacha_qr(ws, 0, 5, 10, 15);
        chacha_qr(ws, 1, 6, 11, 12);
        chacha_qr(ws, 2, 7,  8, 13);
        chacha_qr(ws, 3, 4,  9, 14);
    }
    for (int i = 0; i < 16; i++) {
        le32_store(out + 4 * i, ws[i] + st[i]);
    }
}

static void chacha20_xor(const uint8_t key[32], uint32_t counter,
                         const uint8_t nonce[12],
                         const uint8_t *in, uint8_t *out, uint64_t len) {
    uint8_t ks[64];
    uint64_t off = 0ULL;
    uint32_t ctr = counter;
    while (off < len) {
        chacha20_block(key, ctr++, nonce, ks);
        uint64_t take = len - off;
        if (take > 64ULL) take = 64ULL;
        for (uint64_t i = 0ULL; i < take; i++) {
            out[off + i] = (uint8_t)(in[off + i] ^ ks[i]);
        }
        off += take;
    }
    prx_zero_mem(ks, sizeof(ks));
}

/* ==================== Pure Freestanding RFC 8439 Poly1305 (5x26-bit limbs) ==================== */

struct poly1305_ctx {
    uint64_t r0, r1, r2, r3, r4;
    uint64_t s1, s2, s3, s4;
    uint64_t h0, h1, h2, h3, h4;
    uint32_t pad[4];
    uint8_t  buf[16];
    uint64_t leftover;
};

static void poly1305_init(struct poly1305_ctx *st, const uint8_t otk[32]) {
    st->r0 = ((uint64_t)le32_load(otk + 0)) & 0x3FFFFFFULL;
    st->r1 = ((uint64_t)(le32_load(otk + 3) >> 2)) & 0x3FFFF03ULL;
    st->r2 = ((uint64_t)(le32_load(otk + 6) >> 4)) & 0x3FFC0FFULL;
    st->r3 = ((uint64_t)(le32_load(otk + 9) >> 6)) & 0x3F03FFFULL;
    st->r4 = ((uint64_t)(le32_load(otk + 12) >> 8)) & 0x00FFFFFULL;

    st->s1 = st->r1 * 5ULL;
    st->s2 = st->r2 * 5ULL;
    st->s3 = st->r3 * 5ULL;
    st->s4 = st->r4 * 5ULL;

    st->h0 = 0ULL; st->h1 = 0ULL; st->h2 = 0ULL; st->h3 = 0ULL; st->h4 = 0ULL;
    st->pad[0] = le32_load(otk + 16);
    st->pad[1] = le32_load(otk + 20);
    st->pad[2] = le32_load(otk + 24);
    st->pad[3] = le32_load(otk + 28);
    st->leftover = 0ULL;
}

static void poly1305_block(struct poly1305_ctx *st, const uint8_t *blk,
                           uint64_t len, int is_final_partial) {
    uint8_t tmp[17];
    prx_zero_mem(tmp, sizeof(tmp));
    if (len > 0ULL) prx_copy_mem(tmp, blk, len);
    if (is_final_partial) {
        tmp[len] = 1U;
    } else {
        tmp[16] = 1U;
    }

    uint64_t h0 = st->h0 + (((uint64_t)le32_load(tmp + 0)) & 0x3FFFFFFULL);
    uint64_t h1 = st->h1 + (((uint64_t)(le32_load(tmp + 3) >> 2)) & 0x3FFFFFFULL);
    uint64_t h2 = st->h2 + (((uint64_t)(le32_load(tmp + 6) >> 4)) & 0x3FFFFFFULL);
    uint64_t h3 = st->h3 + (((uint64_t)(le32_load(tmp + 9) >> 6)) & 0x3FFFFFFULL);
    uint64_t h4 = st->h4 + ((uint64_t)(le32_load(tmp + 12) >> 8) |
                            ((uint64_t)tmp[16] << 24));

    uint64_t d0 = h0 * st->r0 + h1 * st->s4 + h2 * st->s3 + h3 * st->s2 + h4 * st->s1;
    uint64_t d1 = h0 * st->r1 + h1 * st->r0 + h2 * st->s4 + h3 * st->s3 + h4 * st->s2;
    uint64_t d2 = h0 * st->r2 + h1 * st->r1 + h2 * st->r0 + h3 * st->s4 + h4 * st->s3;
    uint64_t d3 = h0 * st->r3 + h1 * st->r2 + h2 * st->r1 + h3 * st->r0 + h4 * st->s4;
    uint64_t d4 = h0 * st->r4 + h1 * st->r3 + h2 * st->r2 + h3 * st->r1 + h4 * st->r0;

    uint64_t c;
    c = d0 >> 26; st->h0 = d0 & 0x3FFFFFFULL;
    d1 += c; c = d1 >> 26; st->h1 = d1 & 0x3FFFFFFULL;
    d2 += c; c = d2 >> 26; st->h2 = d2 & 0x3FFFFFFULL;
    d3 += c; c = d3 >> 26; st->h3 = d3 & 0x3FFFFFFULL;
    d4 += c; c = d4 >> 26; st->h4 = d4 & 0x3FFFFFFULL;
    st->h0 += c * 5ULL; c = st->h0 >> 26; st->h0 &= 0x3FFFFFFULL;
    st->h1 += c;
}

static void poly1305_update(struct poly1305_ctx *st, const uint8_t *data, uint64_t len) {
    uint64_t off = 0ULL;
    if (st->leftover > 0ULL) {
        uint64_t want = 16ULL - st->leftover;
        if (want > len) want = len;
        prx_copy_mem(st->buf + st->leftover, data, want);
        st->leftover += want;
        off += want;
        if (st->leftover == 16ULL) {
            poly1305_block(st, st->buf, 16ULL, 0);
            st->leftover = 0ULL;
        }
    }
    while (off + 16ULL <= len) {
        poly1305_block(st, data + off, 16ULL, 0);
        off += 16ULL;
    }
    if (off < len) {
        uint64_t rem = len - off;
        prx_copy_mem(st->buf, data + off, rem);
        st->leftover = rem;
    }
}

static void poly1305_finish(struct poly1305_ctx *st, uint8_t tag[16]) {
    if (st->leftover > 0ULL) {
        poly1305_block(st, st->buf, st->leftover, 1);
        st->leftover = 0ULL;
    }

    uint64_t h0 = st->h0, h1 = st->h1, h2 = st->h2, h3 = st->h3, h4 = st->h4;
    uint64_t c;
    c = h1 >> 26; h1 &= 0x3FFFFFFULL;
    h2 += c; c = h2 >> 26; h2 &= 0x3FFFFFFULL;
    h3 += c; c = h3 >> 26; h3 &= 0x3FFFFFFULL;
    h4 += c; c = h4 >> 26; h4 &= 0x3FFFFFFULL;
    h0 += c * 5ULL; c = h0 >> 26; h0 &= 0x3FFFFFFULL;
    h1 += c;

    uint64_t g0 = h0 + 5ULL; c = g0 >> 26; g0 &= 0x3FFFFFFULL;
    uint64_t g1 = h1 + c;    c = g1 >> 26; g1 &= 0x3FFFFFFULL;
    uint64_t g2 = h2 + c;    c = g2 >> 26; g2 &= 0x3FFFFFFULL;
    uint64_t g3 = h3 + c;    c = g3 >> 26; g3 &= 0x3FFFFFFULL;
    uint64_t g4 = h4 + c - (1ULL << 26);

    uint64_t mask = (g4 >> 63) - 1ULL;
    h0 = (h0 & ~mask) | (g0 & mask);
    h1 = (h1 & ~mask) | (g1 & mask);
    h2 = (h2 & ~mask) | (g2 & mask);
    h3 = (h3 & ~mask) | (g3 & mask);
    h4 = (h4 & ~mask) | (g4 & mask);

    uint64_t f0 = (h0 | (h1 << 26)) & 0xFFFFFFFFULL;
    uint64_t f1 = ((h1 >> 6) | (h2 << 20)) & 0xFFFFFFFFULL;
    uint64_t f2 = ((h2 >> 12) | (h3 << 14)) & 0xFFFFFFFFULL;
    uint64_t f3 = ((h3 >> 18) | (h4 << 8)) & 0xFFFFFFFFULL;

    f0 += (uint64_t)st->pad[0];
    f1 += (uint64_t)st->pad[1] + (f0 >> 32);
    f2 += (uint64_t)st->pad[2] + (f1 >> 32);
    f3 += (uint64_t)st->pad[3] + (f2 >> 32);

    le32_store(tag + 0,  (uint32_t)f0);
    le32_store(tag + 4,  (uint32_t)f1);
    le32_store(tag + 8,  (uint32_t)f2);
    le32_store(tag + 12, (uint32_t)f3);
}

/* ==================== RFC 8439 §2.8 AEAD_CHACHA20_POLY1305 ==================== */

static void aead_compute_tag(const uint8_t key[32], const uint8_t nonce[12],
                             const uint8_t *aad, uint64_t aad_len,
                             const uint8_t *ct, uint64_t ct_len,
                             uint8_t tag_out[16]) {
    uint8_t block0[64];
    chacha20_block(key, 0U, nonce, block0);

    struct poly1305_ctx pctx;
    poly1305_init(&pctx, block0);
    prx_zero_mem(block0, sizeof(block0));

    uint8_t zeros[16];
    prx_zero_mem(zeros, sizeof(zeros));

    if (aad_len > 0ULL) poly1305_update(&pctx, aad, aad_len);
    uint64_t aad_pad = (16ULL - (aad_len & 15ULL)) & 15ULL;
    if (aad_pad > 0ULL) poly1305_update(&pctx, zeros, aad_pad);

    if (ct_len > 0ULL) poly1305_update(&pctx, ct, ct_len);
    uint64_t ct_pad = (16ULL - (ct_len & 15ULL)) & 15ULL;
    if (ct_pad > 0ULL) poly1305_update(&pctx, zeros, ct_pad);

    uint8_t lens[16];
    le64_store(lens + 0, aad_len);
    le64_store(lens + 8, ct_len);
    poly1305_update(&pctx, lens, 16ULL);

    poly1305_finish(&pctx, tag_out);
}

static void aead_seal(const uint8_t key[32], const uint8_t nonce[12],
                      const uint8_t *aad, uint64_t aad_len,
                      const uint8_t *pt, uint64_t pt_len,
                      uint8_t *ct_out, uint8_t tag_out[16]) {
    if (pt_len > 0ULL) {
        chacha20_xor(key, 1U, nonce, pt, ct_out, pt_len);
    }
    aead_compute_tag(key, nonce, aad, aad_len, ct_out, pt_len, tag_out);
}

/* Fail-closed AEAD open: verifies 16-byte Poly1305 tag BEFORE decrypting plaintext! */
static int aead_open(const uint8_t key[32], const uint8_t nonce[12],
                     const uint8_t *aad, uint64_t aad_len,
                     const uint8_t *ct, uint64_t ct_len,
                     const uint8_t tag[16], uint8_t *pt_out) {
    uint8_t expected[16];
    aead_compute_tag(key, nonce, aad, aad_len, ct, ct_len, expected);
    int ok = prx_ct_eq(tag, expected, 16ULL);
    prx_zero_mem(expected, sizeof(expected));
    if (!ok) return 0;
    if (ct_len > 0ULL) {
        chacha20_xor(key, 1U, nonce, ct, pt_out, ct_len);
    }
    return 1;
}

/* Encode monotonic 64-bit sequence counter into 96-bit RFC 8439 / Noise nonce
 * (`[0,0,0,0] ++ LE64(seq)`, matching `IxOS.NetCrypto.encodeNonce96`). */
static void encode_nonce96(uint64_t seq, uint8_t nonce[12]) {
    nonce[0] = 0U; nonce[1] = 0U; nonce[2] = 0U; nonce[3] = 0U;
    le64_store(nonce + 4, seq);
}

/* ==================== Pure Freestanding BLAKE3-256 (Zero Libc, Slab-Stack) ==================== */

#define B3_CHUNK_LEN   1024ULL
#define B3_BLOCK_LEN   64ULL
#define B3_CHUNK_START 1U
#define B3_CHUNK_END   2U
#define B3_PARENT      4U
#define B3_ROOT        8U

static const uint32_t B3_IV[8] = {
    0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,
    0x510E527FU, 0x9B05688CU, 0x1F83D9ABU, 0x5BE0CD19U
};

static const uint8_t B3_MSG_PERM[16] = {
    2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8
};

static inline void b3_g(uint32_t s[16], int a, int b, int c, int d,
                        uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx;
    s[d] = rotr32(s[d] ^ s[a], 16U);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 12U);
    s[a] = s[a] + s[b] + my;
    s[d] = rotr32(s[d] ^ s[a], 8U);
    s[c] = s[c] + s[d];
    s[b] = rotr32(s[b] ^ s[c], 7U);
}

static void b3_compress(const uint32_t cv[8], const uint8_t block[64],
                        uint32_t block_len, uint64_t counter, uint32_t flags,
                        uint32_t out[16]) {
    uint32_t m[16], m2[16], s[16];
    for (int i = 0; i < 16; i++) m[i] = le32_load(block + 4 * i);
    for (int i = 0; i < 8; i++) s[i] = cv[i];
    s[8]  = B3_IV[0]; s[9]  = B3_IV[1]; s[10] = B3_IV[2]; s[11] = B3_IV[3];
    s[12] = (uint32_t)counter;
    s[13] = (uint32_t)(counter >> 32);
    s[14] = block_len;
    s[15] = flags;

    for (int r = 0; r < 7; r++) {
        b3_g(s, 0, 4,  8, 12, m[0],  m[1]);
        b3_g(s, 1, 5,  9, 13, m[2],  m[3]);
        b3_g(s, 2, 6, 10, 14, m[4],  m[5]);
        b3_g(s, 3, 7, 11, 15, m[6],  m[7]);
        b3_g(s, 0, 5, 10, 15, m[8],  m[9]);
        b3_g(s, 1, 6, 11, 12, m[10], m[11]);
        b3_g(s, 2, 7,  8, 13, m[12], m[13]);
        b3_g(s, 3, 4,  9, 14, m[14], m[15]);
        if (r < 6) {
            for (int i = 0; i < 16; i++) m2[i] = m[B3_MSG_PERM[i]];
            for (int i = 0; i < 16; i++) m[i]  = m2[i];
        }
    }
    for (int i = 0; i < 8; i++) {
        out[i]     = s[i] ^ s[i + 8];
        out[i + 8] = s[i + 8] ^ cv[i];
    }
}

struct b3_out_node {
    uint32_t cv[8];
    uint8_t  block[64];
    uint32_t block_len;
    uint64_t counter;
    uint32_t flags;
};

static void b3_node_cv(const struct b3_out_node *o, uint32_t cv_out[8]) {
    uint32_t words[16];
    b3_compress(o->cv, o->block, o->block_len, o->counter, o->flags, words);
    for (int i = 0; i < 8; i++) cv_out[i] = words[i];
}

static void b3_make_parent(const uint32_t left[8], const uint32_t right[8],
                           struct b3_out_node *o) {
    for (int i = 0; i < 8; i++) o->cv[i] = B3_IV[i];
    for (int i = 0; i < 8; i++) {
        le32_store(o->block + 4 * i, left[i]);
        le32_store(o->block + 32 + 4 * i, right[i]);
    }
    o->block_len = 64U;
    o->counter   = 0ULL;
    o->flags     = B3_PARENT;
}

static void b3_chunk_from_buf(const uint8_t *chunk, uint64_t len, uint64_t chunk_idx,
                              struct b3_out_node *o) {
    uint32_t cv[8];
    for (int i = 0; i < 8; i++) cv[i] = B3_IV[i];
    uint64_t pos = 0ULL;
    uint32_t blocks = 0U;
    while (len - pos > B3_BLOCK_LEN) {
        uint32_t words[16];
        uint32_t fl = (blocks == 0U) ? B3_CHUNK_START : 0U;
        b3_compress(cv, chunk + pos, 64U, chunk_idx, fl, words);
        for (int i = 0; i < 8; i++) cv[i] = words[i];
        pos += B3_BLOCK_LEN;
        blocks++;
    }
    for (int i = 0; i < 8; i++) o->cv[i] = cv[i];
    prx_zero_mem(o->block, 64ULL);
    uint64_t rem = len - pos;
    if (rem > 0ULL) prx_copy_mem(o->block, chunk + pos, rem);
    o->block_len = (uint32_t)rem;
    o->counter   = chunk_idx;
    o->flags     = ((blocks == 0U) ? B3_CHUNK_START : 0U) | B3_CHUNK_END;
}

/* Read `n` bytes starting at global offset `off` across a multi-slab `ixos_code_iovec`. */
static void b3_iovec_read(const struct ixos_code_iovec *iov, uint64_t off,
                          uint8_t *dst, uint64_t n) {
    uint64_t written = 0ULL;
    uint64_t cur = 0ULL;
    for (uint64_t ci = 0ULL; ci < iov->count && written < n; ci++) {
        uint64_t clen = iov->chunks[ci].len;
        if (off + written < cur + clen) {
            uint64_t c_off = (off + written) - cur;
            uint64_t take  = clen - c_off;
            if (take > n - written) take = n - written;
            prx_copy_mem(dst + written, (const uint8_t *)iov->chunks[ci].ptr + c_off, take);
            written += take;
        }
        cur += clen;
    }
}

/* Exact BLAKE3-256 over a multi-slab `ixos_code_iovec`, using caller-provided slab scratch. */
static void b3_hash_iovec(const struct ixos_code_iovec *iov,
                          uint32_t cv_stack[54][8], uint8_t chunk_buf[1024],
                          uint8_t out[32]) {
    uint64_t len = iov->total_len;
    uint64_t sp = 0ULL;
    uint64_t chunk_idx = 0ULL;

    if (len <= B3_CHUNK_LEN) {
        if (len > 0ULL) b3_iovec_read(iov, 0ULL, chunk_buf, len);
        struct b3_out_node root;
        b3_chunk_from_buf(chunk_buf, len, 0ULL, &root);
        uint32_t words[16];
        b3_compress(root.cv, root.block, root.block_len, root.counter,
                    root.flags | B3_ROOT, words);
        for (int i = 0; i < 8; i++) le32_store(out + 4 * i, words[i]);
        return;
    }

    uint64_t pos = 0ULL;
    while (len - pos > B3_CHUNK_LEN) {
        b3_iovec_read(iov, pos, chunk_buf, B3_CHUNK_LEN);
        struct b3_out_node co;
        b3_chunk_from_buf(chunk_buf, B3_CHUNK_LEN, chunk_idx, &co);
        uint32_t new_cv[8];
        b3_node_cv(&co, new_cv);
        uint64_t total = chunk_idx + 1ULL;
        while ((total & 1ULL) == 0ULL) {
            struct b3_out_node po;
            b3_make_parent(cv_stack[--sp], new_cv, &po);
            b3_node_cv(&po, new_cv);
            total >>= 1;
        }
        for (int i = 0; i < 8; i++) cv_stack[sp][i] = new_cv[i];
        sp++;
        pos += B3_CHUNK_LEN;
        chunk_idx++;
    }

    uint64_t rem = len - pos;
    if (rem > 0ULL) b3_iovec_read(iov, pos, chunk_buf, rem);
    struct b3_out_node out_node;
    b3_chunk_from_buf(chunk_buf, rem, chunk_idx, &out_node);
    while (sp > 0ULL) {
        uint32_t right[8];
        b3_node_cv(&out_node, right);
        b3_make_parent(cv_stack[--sp], right, &out_node);
    }
    uint32_t words[16];
    b3_compress(out_node.cv, out_node.block, out_node.block_len, out_node.counter,
                out_node.flags | B3_ROOT, words);
    for (int i = 0; i < 8; i++) le32_store(out + 4 * i, words[i]);
}

/* ==================== Startup Crypto Self-Tests (RFC 8439 §2.8.2 + BLAKE3) ==================== */

static int proxy_crypto_self_test(uint8_t scratch_ct[128], uint8_t scratch_pt[128],
                                  uint32_t b3_stack[54][8], uint8_t b3_chunk[1024]) {
    static const uint8_t key[32] = {
        0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
        0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f,
        0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
        0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f
    };
    static const uint8_t nonce[12] = {
        0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47
    };
    static const uint8_t aad[12] = {
        0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7
    };
    static const uint8_t pt[114] = {
        0x4c, 0x61, 0x64, 0x69, 0x65, 0x73, 0x20, 0x61, 0x6e, 0x64, 0x20, 0x47, 0x65, 0x6e, 0x74, 0x6c,
        0x65, 0x6d, 0x65, 0x6e, 0x20, 0x6f, 0x66, 0x20, 0x74, 0x68, 0x65, 0x20, 0x63, 0x6c, 0x61, 0x73,
        0x73, 0x20, 0x6f, 0x66, 0x20, 0x27, 0x39, 0x39, 0x3a, 0x20, 0x49, 0x66, 0x20, 0x49, 0x20, 0x63,
        0x6f, 0x75, 0x6c, 0x64, 0x20, 0x6f, 0x66, 0x66, 0x65, 0x72, 0x20, 0x79, 0x6f, 0x75, 0x20, 0x6f,
        0x6e, 0x6c, 0x79, 0x20, 0x6f, 0x6e, 0x65, 0x20, 0x74, 0x69, 0x70, 0x20, 0x66, 0x6f, 0x72, 0x20,
        0x74, 0x68, 0x65, 0x20, 0x66, 0x75, 0x74, 0x75, 0x72, 0x65, 0x2c, 0x20, 0x73, 0x75, 0x6e, 0x73,
        0x63, 0x72, 0x65, 0x65, 0x6e, 0x20, 0x77, 0x6f, 0x75, 0x6c, 0x64, 0x20, 0x62, 0x65, 0x20, 0x69,
        0x74, 0x2e
    };
    static const uint8_t want_ct[114] = {
        0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb, 0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e, 0xc2,
        0xa4, 0xad, 0xed, 0x51, 0x29, 0x6e, 0x08, 0xfe, 0xa9, 0xe2, 0xb5, 0xa7, 0x36, 0xee, 0x62, 0xd6,
        0x3d, 0xbe, 0xa4, 0x5e, 0x8c, 0xa9, 0x67, 0x12, 0x82, 0xfa, 0xfb, 0x69, 0xda, 0x92, 0x72, 0x8b,
        0x1a, 0x71, 0xde, 0x0a, 0x9e, 0x06, 0x0b, 0x29, 0x05, 0xd6, 0xa5, 0xb6, 0x7e, 0xcd, 0x3b, 0x36,
        0x92, 0xdd, 0xbd, 0x7f, 0x2d, 0x77, 0x8b, 0x8c, 0x98, 0x03, 0xae, 0xe3, 0x28, 0x09, 0x1b, 0x58,
        0xfa, 0xb3, 0x24, 0xe4, 0xfa, 0xd6, 0x75, 0x94, 0x55, 0x85, 0x80, 0x8b, 0x48, 0x31, 0xd7, 0xbc,
        0x3f, 0xf4, 0xde, 0xf0, 0x8e, 0x4b, 0x7a, 0x9d, 0xe5, 0x76, 0xd2, 0x65, 0x86, 0xce, 0xc6, 0x4b,
        0x61, 0x16
    };
    static const uint8_t want_tag[16] = {
        0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a, 0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91
    };
    static const uint8_t want_b3_empty[32] = {
        0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
        0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62
    };

    uint8_t tag[16];
    aead_seal(key, nonce, aad, 12ULL, pt, 114ULL, scratch_ct, tag);
    if (!prx_ct_eq(scratch_ct, want_ct, 114ULL)) return 0;
    if (!prx_ct_eq(tag, want_tag, 16ULL)) return 0;
    if (!aead_open(key, nonce, aad, 12ULL, scratch_ct, 114ULL, tag, scratch_pt)) return 0;
    if (!prx_ct_eq(scratch_pt, pt, 114ULL)) return 0;

    /* Verify flipped tag fails closed! */
    tag[0] ^= 0x01U;
    if (aead_open(key, nonce, aad, 12ULL, scratch_ct, 114ULL, tag, scratch_pt)) return 0;

    /* Verify BLAKE3-256 empty input test vector! */
    struct ixos_code_iovec empty_iov;
    prx_zero_mem(&empty_iov, sizeof(empty_iov));
    empty_iov.count = 0ULL;
    empty_iov.total_len = 0ULL;
    uint8_t b3_out[32];
    b3_hash_iovec(&empty_iov, b3_stack, b3_chunk, b3_out);
    if (!prx_ct_eq(b3_out, want_b3_empty, 32ULL)) return 0;

    return 1;
}

/* ==================== Proxy State & Native `IxCC` Protocol ==================== */

struct proxy_conn {
    uint64_t active;
    uint64_t conn_id;
    uint64_t net_sock_id;
    uint64_t tx_nonce;
    uint64_t rx_nonce;
    uint8_t  tx_key[32];
    uint8_t  rx_key[32];
};

struct noise_proxy_state {
    uint64_t          net_req_cid;
    uint64_t          net_resp_cid;
    uint64_t          next_conn_id;
    uint64_t          sessions_active;
    uint64_t          frames_sealed;
    uint64_t          frames_opened;
    uint64_t          tamper_rejected;
    uint64_t          replay_rejected;
    struct proxy_conn conns[PROXY_MAX_CONNS];
    uint8_t           frame_buf[4200];
    uint8_t           pt_buf[4100];
    uint32_t          b3_stack[54][8];
    uint8_t           b3_chunk[1024];
    char              req_str[256];
    uint8_t           req_hash[32];
    uint8_t           got_hash[32];
};

static void prx_release_msg(const struct ixos_msg *m) {
    if (m->kind == IXOS_MSG_OWNED && m->value != 0ULL) {
        (void)ixos_slab_free((void *)(uintptr_t)(m->value & ~0xFFFFULL));
    } else if (m->kind == IXOS_MSG_FROZEN) {
        (void)ixos_drop_arena(m->handle);
    }
}

struct tls_req_view {
    uint64_t                   op;
    uint64_t                   ip4;
    uint64_t                   port;
    uint64_t                   conn_id;
    uint64_t                   max_len;
    uint64_t                   code;
    struct ixos_ixcc_bytes_ref data;
};

static int tls_decode_req(uint64_t root_word, struct tls_req_view *out,
                          char *str_dst, uint64_t str_cap) {
    out->op = 999ULL;
    out->ip4 = 0ULL; out->port = 0ULL;
    out->conn_id = 0ULL; out->max_len = 0ULL; out->code = 0ULL;
    out->data.len = 0ULL; out->data.is_boxed = 0;
    out->data.boxed_words = 0; out->data.packed_data = 0;
    if (str_cap > 0ULL) str_dst[0] = '\0';
    if (root_word == 0ULL || (root_word & 7ULL) != 0ULL) return 0;

    const uint64_t *c = (const uint64_t *)(uintptr_t)root_word;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    out->op = tag;

    if (tag == IXOS_TLS_PROXY_REQ_CONNECT) {
        if (scan != 3ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        out->ip4  = ixos_ixcc_untag_u64(c[1]);
        out->port = ixos_ixcc_untag_u64(c[2]);
        return ixos_ixcc_read_cstr(c[3], str_dst, str_cap);
    } else if (tag == IXOS_TLS_PROXY_REQ_SEND) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->conn_id = ixos_ixcc_untag_u64(c[1]);
        return ixos_ixcc_read_bytes_ref(c[2], &out->data);
    } else if (tag == IXOS_TLS_PROXY_REQ_RECV) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        out->conn_id = ixos_ixcc_untag_u64(c[1]);
        out->max_len = ixos_ixcc_untag_u64(c[2]);
        return 1;
    } else if (tag == IXOS_TLS_PROXY_REQ_FETCH_MODULE) {
        if (scan != 4ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        out->ip4  = ixos_ixcc_untag_u64(c[1]);
        out->port = ixos_ixcc_untag_u64(c[2]);
        if (!ixos_ixcc_read_cstr(c[3], str_dst, str_cap)) return 0;
        return ixos_ixcc_read_bytes_ref(c[4], &out->data);
    } else if (tag == IXOS_TLS_PROXY_REQ_CLOSE) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->conn_id = ixos_ixcc_untag_u64(c[1]);
        return 1;
    } else if (tag == IXOS_TLS_PROXY_REQ_STATS || tag == IXOS_TLS_PROXY_REQ_QUIT) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->code = ixos_ixcc_untag_u64(c[1]);
        return 1;
    }
    return 0;
}

static int64_t tls_send_frozen_slab(uint64_t resp_cid, void *slab) {
    int64_t aid = ixos_freeze_arena(slab, IXOS_TLS_PROXY_RESP_TYPE);
    if (aid < 0LL) {
        (void)ixos_slab_free(slab);
        return aid;
    }
    int64_t rc = ixos_ipc_send_blocking(resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
                                        IXOS_IXCC_ROOT_OFFSET, IXOS_TLS_PROXY_RESP_TYPE);
    (void)ixos_drop_arena((uint64_t)aid);
    return rc;
}

static void tls_send_err(uint64_t resp_cid, int64_t err_no) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_RESP_ERR, 1);
    if (!r) { (void)ixos_slab_free(slab); return; }
    uint64_t code = (err_no < 0LL) ? (uint64_t)(-err_no) : (uint64_t)err_no;
    if (code == 0ULL) code = 1ULL;
    r[1] = ixos_ixcc_tag_u64(code);
    ixos_ixcc_builder_commit(&b);
    (void)tls_send_frozen_slab(resp_cid, slab);
}

static void tls_send_ok_conn(uint64_t resp_cid, uint64_t conn_id) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_RESP_OK_CONN, 1);
    if (!r) { (void)ixos_slab_free(slab); return; }
    r[1] = ixos_ixcc_tag_u64(conn_id);
    ixos_ixcc_builder_commit(&b);
    (void)tls_send_frozen_slab(resp_cid, slab);
}

static void tls_send_ok_sent(uint64_t resp_cid, uint64_t written) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_RESP_OK_SENT, 1);
    if (!r) { (void)ixos_slab_free(slab); return; }
    r[1] = ixos_ixcc_tag_u64(written);
    ixos_ixcc_builder_commit(&b);
    (void)tls_send_frozen_slab(resp_cid, slab);
}

static void tls_send_ok_bytes(uint64_t resp_cid, uint64_t eof,
                              const void *data, uint64_t len) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) { tls_send_err(resp_cid, -PROXY_ENOMEM); return; }
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r  = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_RESP_OK_BYTES, 2);
    uint64_t  bs = ixos_ixcc_alloc_bytes(&b, data, len);
    if (!r || !bs) {
        (void)ixos_slab_free(slab);
        tls_send_err(resp_cid, -PROXY_ENOMEM);
        return;
    }
    r[1] = ixos_ixcc_tag_u64(eof);
    r[2] = bs;
    ixos_ixcc_builder_commit(&b);
    (void)tls_send_frozen_slab(resp_cid, slab);
}

static void tls_send_ok_module(uint64_t resp_cid, uint64_t code_id, uint64_t verified_bytes) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_RESP_OK_MODULE, 2);
    if (!r) { (void)ixos_slab_free(slab); return; }
    r[1] = ixos_ixcc_tag_u64(code_id);
    r[2] = ixos_ixcc_tag_u64(verified_bytes);
    ixos_ixcc_builder_commit(&b);
    (void)tls_send_frozen_slab(resp_cid, slab);
}

static void tls_send_ok_stats(uint64_t resp_cid, const struct noise_proxy_state *st) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_RESP_OK_STATS, 5);
    if (!r) { (void)ixos_slab_free(slab); return; }
    r[1] = ixos_ixcc_tag_u64(st->sessions_active);
    r[2] = ixos_ixcc_tag_u64(st->frames_sealed);
    r[3] = ixos_ixcc_tag_u64(st->frames_opened);
    r[4] = ixos_ixcc_tag_u64(st->tamper_rejected);
    r[5] = ixos_ixcc_tag_u64(st->replay_rejected);
    ixos_ixcc_builder_commit(&b);
    (void)tls_send_frozen_slab(resp_cid, slab);
}

static void tls_send_ok_unit(uint64_t resp_cid, uint64_t code) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_RESP_OK_UNIT, 1);
    if (!r) { (void)ixos_slab_free(slab); return; }
    r[1] = ixos_ixcc_tag_u64(code);
    ixos_ixcc_builder_commit(&b);
    (void)tls_send_frozen_slab(resp_cid, slab);
}

/* ==================== Attenuated TCP-Connect NetCap Helpers ==================== */

static int64_t prx_net_connect(struct noise_proxy_state *st, uint64_t ip4, uint64_t port,
                               uint64_t *out_sock) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -PROXY_ENOMEM;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_tcp_connect(&b, ip4, port)) {
        (void)ixos_slab_free(slab);
        return -PROXY_EINVAL;
    }
    ixos_ixcc_builder_commit(&b);
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    int64_t rc = ixos_net_call_slab(st->net_req_cid, st->net_resp_cid, slab, &r, &aid);
    if (rc != 0LL) return rc;
    int64_t ret = (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_SOCKET) ? 0LL :
                  ((r.status < 0LL) ? r.status : -PROXY_EIO);
    if (ret == 0LL) *out_sock = r.sock_id;
    (void)ixos_drop_arena(aid);
    return ret;
}

static void prx_net_close(struct noise_proxy_state *st, uint64_t sock_id) {
    if (sock_id == 0ULL) return;
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_close(&b, sock_id)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    if (ixos_net_call_slab(st->net_req_cid, st->net_resp_cid, slab, &r, &aid) == 0LL) {
        (void)ixos_drop_arena(aid);
    }
}

static int64_t prx_net_send_all(struct noise_proxy_state *st, uint64_t sock_id,
                                const uint8_t *data, uint64_t len) {
    uint64_t sent = 0ULL;
    for (uint64_t it = 0ULL; sent < len && it < PROXY_MAX_POLL_ITERS; it++) {
        uint64_t chunk = len - sent;
        if (chunk > IXOS_NET_MAX_DATA) chunk = IXOS_NET_MAX_DATA;
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -PROXY_ENOMEM;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_send(&b, sock_id, 0ULL, data + sent, chunk)) {
            (void)ixos_slab_free(slab);
            return -PROXY_EINVAL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(st->net_req_cid, st->net_resp_cid, slab, &r, &aid);
        if (rc != 0LL) return rc;
        if (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_SENT) {
            uint64_t w = r.written;
            (void)ixos_drop_arena(aid);
            if (w == 0ULL) return -PROXY_EIO;
            sent += w;
            continue;
        }
        int64_t st_err = r.status;
        (void)ixos_drop_arena(aid);
        if (st_err == -11LL) { ixos_yield(); continue; }
        return (st_err < 0LL) ? st_err : -PROXY_EIO;
    }
    return (sent == len) ? 0LL : -110LL;
}

/* Returns 0 on exact `want_len` bytes read, 1 on clean EOF with 0 bytes read, < 0 on error. */
static int64_t prx_net_recv_exact(struct noise_proxy_state *st, uint64_t sock_id,
                                  uint8_t *dst, uint64_t want_len, int allow_eof_at_zero) {
    uint64_t got = 0ULL;
    for (uint64_t it = 0ULL; got < want_len && it < PROXY_MAX_POLL_ITERS; it++) {
        uint64_t ask = want_len - got;
        if (ask > IXOS_NET_MAX_DATA) ask = IXOS_NET_MAX_DATA;
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -PROXY_ENOMEM;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_recv(&b, sock_id, ask, 0ULL)) {
            (void)ixos_slab_free(slab);
            return -PROXY_EINVAL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(st->net_req_cid, st->net_resp_cid, slab, &r, &aid);
        if (rc != 0LL) return rc;
        if (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_BYTES) {
            uint64_t n = r.data.len;
            if (n > want_len - got) n = want_len - got;
            if (n > 0ULL) {
                ixos_ixcc_bytes_copy_out(&r.data, dst + got, n);
                got += n;
            }
            uint64_t eof = r.eof;
            (void)ixos_drop_arena(aid);
            if (eof != 0ULL) {
                if (got == 0ULL && allow_eof_at_zero) return 1LL;
                if (got < want_len) return -104LL;
            }
            continue;
        }
        int64_t st_err = r.status;
        (void)ixos_drop_arena(aid);
        if (st_err == -11LL) { ixos_yield(); continue; }
        return (st_err < 0LL) ? st_err : -PROXY_EIO;
    }
    return (got == want_len) ? 0LL : -110LL;
}

/* ==================== AEAD Wire Framing & Handshake ==================== */

/* Seal and transmit `[seq:8B LE][len:4B LE][ct:len][tag:16B]` using `st->frame_buf`. */
static int64_t prx_send_aead_frame(struct noise_proxy_state *st, uint64_t sock_id,
                                   const uint8_t key[32], uint64_t seq,
                                   const uint8_t *pt, uint64_t pt_len) {
    if (pt_len > IXOS_NET_MAX_DATA) return -PROXY_EINVAL;
    uint8_t nonce[12];
    encode_nonce96(seq, nonce);

    le64_store(st->frame_buf + 0, seq);
    le32_store(st->frame_buf + 8, (uint32_t)pt_len);
    aead_seal(key, nonce, st->frame_buf, PROXY_HDR_LEN,
              pt, pt_len,
              st->frame_buf + PROXY_HDR_LEN,
              st->frame_buf + PROXY_HDR_LEN + pt_len);

    return prx_net_send_all(st, sock_id, st->frame_buf,
                            PROXY_HDR_LEN + pt_len + PROXY_TAG_LEN);
}

/* Receive, replay-check, and Poly1305-verify a framed AEAD packet into `pt_out`.
 * Returns:
 *   0  -> authenticated plaintext written to `pt_out`, `*out_len = ct_len`
 *   1  -> clean EOF before frame header
 *  -1  -> replay / out-of-sequence (`seq != expected_seq`)
 *  -13 -> Poly1305 authentication failure (tampered ciphertext / header / tag)
 *  < 0 -> transport or framing error */
static int64_t prx_recv_aead_frame(struct noise_proxy_state *st, uint64_t sock_id,
                                   const uint8_t key[32], uint64_t expected_seq,
                                   uint8_t *pt_out, uint64_t *out_len) {
    *out_len = 0ULL;
    int64_t hrc = prx_net_recv_exact(st, sock_id, st->frame_buf, PROXY_HDR_LEN, 1);
    if (hrc != 0LL) return hrc; /* 1 = clean EOF, < 0 = error */

    uint64_t seq    = le64_load(st->frame_buf + 0);
    uint64_t ct_len = (uint64_t)le32_load(st->frame_buf + 8);
    if (ct_len > IXOS_NET_MAX_DATA) return -PROXY_EINVAL;

    int64_t brc = prx_net_recv_exact(st, sock_id, st->frame_buf + PROXY_HDR_LEN,
                                     ct_len + PROXY_TAG_LEN, 0);
    if (brc != 0LL) return brc;

    if (seq != expected_seq) {
        return -PROXY_EPERM;
    }

    uint8_t nonce[12];
    encode_nonce96(seq, nonce);
    if (!aead_open(key, nonce, st->frame_buf, PROXY_HDR_LEN,
                   st->frame_buf + PROXY_HDR_LEN, ct_len,
                   st->frame_buf + PROXY_HDR_LEN + ct_len,
                   pt_out)) {
        return -PROXY_EACCES;
    }

    *out_len = ct_len;
    return 0LL;
}

static int64_t prx_handshake(struct noise_proxy_state *st, uint64_t sock_id,
                             const char *peer_name) {
    const char *pfx = "IXOS-NOISE-HELLO:";
    uint64_t pfx_len = ixos_fs_cstrlen(pfx);
    uint64_t pn_len  = ixos_fs_cstrlen(peer_name);
    if (pfx_len + pn_len > 256ULL) return -PROXY_EINVAL;

    prx_copy_mem(st->pt_buf, pfx, pfx_len);
    if (pn_len > 0ULL) prx_copy_mem(st->pt_buf + pfx_len, peer_name, pn_len);

    int64_t rc = prx_send_aead_frame(st, sock_id, IXOS_SESSION_KEY_C2S,
                                     PROXY_HS_C2S_SEQ, st->pt_buf, pfx_len + pn_len);
    if (rc != 0LL) return rc;

    uint64_t ack_len = 0ULL;
    rc = prx_recv_aead_frame(st, sock_id, IXOS_SESSION_KEY_S2C,
                             PROXY_HS_S2C_SEQ, st->pt_buf, &ack_len);
    if (rc != 0LL) return (rc > 0LL) ? -PROXY_EIO : rc;

    const char *want_ack = "IXOS-NOISE-ACK";
    uint64_t want_len = ixos_fs_cstrlen(want_ack);
    if (ack_len != want_len || !prx_ct_eq(st->pt_buf, (const uint8_t *)want_ack, want_len)) {
        return -PROXY_EACCES;
    }
    return 0LL;
}

static int prx_find_conn(const struct noise_proxy_state *st, uint64_t conn_id) {
    if (conn_id == 0ULL) return -1;
    for (int i = 0; i < PROXY_MAX_CONNS; i++) {
        if (st->conns[i].active && st->conns[i].conn_id == conn_id) return i;
    }
    return -1;
}

static int prx_alloc_conn(const struct noise_proxy_state *st) {
    for (int i = 0; i < PROXY_MAX_CONNS; i++) {
        if (!st->conns[i].active) return i;
    }
    return -1;
}

/* ==================== Authenticated Remote `.ixsip` Fetch & Admission ==================== */

static void prx_handle_fetch_module(struct noise_proxy_state *st, uint64_t cli_resp_cid,
                                    uint64_t ip4, uint64_t port,
                                    const char *path, const uint8_t expected_hash[32]) {
    uint64_t sock_id = 0ULL;
    int64_t rc = prx_net_connect(st, ip4, port, &sock_id);
    if (rc != 0LL) {
        tls_send_err(cli_resp_cid, rc);
        return;
    }

    rc = prx_handshake(st, sock_id, "module-server");
    if (rc != 0LL) {
        prx_net_close(st, sock_id);
        tls_send_err(cli_resp_cid, rc);
        return;
    }

    /* Send AEAD request frame 0: "GET_MODULE:<path>" */
    const char *pfx = "GET_MODULE:";
    uint64_t pfx_len  = ixos_fs_cstrlen(pfx);
    uint64_t path_len = ixos_fs_cstrlen(path);
    if (path_len == 0ULL || pfx_len + path_len > 256ULL) {
        prx_net_close(st, sock_id);
        tls_send_err(cli_resp_cid, -PROXY_EINVAL);
        return;
    }
    prx_copy_mem(st->pt_buf, pfx, pfx_len);
    prx_copy_mem(st->pt_buf + pfx_len, path, path_len);

    uint64_t tx_seq = 0ULL;
    uint64_t rx_seq = 0ULL;
    rc = prx_send_aead_frame(st, sock_id, IXOS_SESSION_KEY_C2S, tx_seq++,
                             st->pt_buf, pfx_len + path_len);
    if (rc != 0LL) {
        prx_net_close(st, sock_id);
        tls_send_err(cli_resp_cid, rc);
        return;
    }
    st->frames_sealed++;

    /* Receive AEAD metadata frame 0: 8-byte LE total_size. */
    uint64_t meta_len = 0ULL;
    rc = prx_recv_aead_frame(st, sock_id, IXOS_SESSION_KEY_S2C, rx_seq++,
                             st->pt_buf, &meta_len);
    if (rc != 0LL || meta_len != 8ULL) {
        if (rc == -PROXY_EACCES) st->tamper_rejected++;
        else if (rc == -PROXY_EPERM) st->replay_rejected++;
        prx_net_close(st, sock_id);
        tls_send_err(cli_resp_cid, (rc < 0LL) ? rc : -PROXY_EIO);
        return;
    }
    st->frames_opened++;

    uint64_t total_size = le64_load(st->pt_buf);
    if (total_size == 0ULL || total_size > PROXY_MAX_MOD_SLABS * IXOS_IXCC_SLAB_BYTES) {
        prx_net_close(st, sock_id);
        tls_send_err(cli_resp_cid, (total_size == 0ULL) ? -PROXY_ENOENT : -PROXY_EINVAL);
        return;
    }

    /* Allocate slab buffers for the incoming encrypted `.ixsip` stream. */
    struct ixos_code_iovec iov;
    prx_zero_mem(&iov, sizeof(iov));
    uint64_t need_slabs = (total_size + IXOS_IXCC_SLAB_BYTES - 1ULL) / IXOS_IXCC_SLAB_BYTES;
    uint8_t *slabs[PROXY_MAX_MOD_SLABS];
    for (uint64_t i = 0ULL; i < PROXY_MAX_MOD_SLABS; i++) slabs[i] = 0;

    for (uint64_t i = 0ULL; i < need_slabs; i++) {
        slabs[i] = (uint8_t *)ixos_slab_alloc(4);
        if (!slabs[i]) {
            for (uint64_t j = 0ULL; j < i; j++) (void)ixos_slab_free(slabs[j]);
            prx_net_close(st, sock_id);
            tls_send_err(cli_resp_cid, -PROXY_ENOMEM);
            return;
        }
        uint64_t rem = total_size - i * IXOS_IXCC_SLAB_BYTES;
        iov.chunks[i].ptr = slabs[i];
        iov.chunks[i].len = (rem > IXOS_IXCC_SLAB_BYTES) ? IXOS_IXCC_SLAB_BYTES : rem;
    }
    iov.count     = need_slabs;
    iov.total_len = total_size;

    /* Receive authenticated AEAD chunk frames until `received == total_size`. */
    uint64_t received = 0ULL;
    while (received < total_size) {
        uint64_t clen = 0ULL;
        rc = prx_recv_aead_frame(st, sock_id, IXOS_SESSION_KEY_S2C, rx_seq++,
                                 st->pt_buf, &clen);
        if (rc != 0LL || clen == 0ULL || received + clen > total_size) {
            if (rc == -PROXY_EACCES) st->tamper_rejected++;
            else if (rc == -PROXY_EPERM) st->replay_rejected++;
            for (uint64_t i = 0ULL; i < need_slabs; i++) (void)ixos_slab_free(slabs[i]);
            prx_net_close(st, sock_id);
            tls_send_err(cli_resp_cid, (rc < 0LL) ? rc : -PROXY_EIO);
            return;
        }
        st->frames_opened++;

        /* Copy decrypted chunk into the corresponding slab(s). */
        uint64_t copied = 0ULL;
        while (copied < clen) {
            uint64_t gpos  = received + copied;
            uint64_t sidx  = gpos / IXOS_IXCC_SLAB_BYTES;
            uint64_t soff  = gpos % IXOS_IXCC_SLAB_BYTES;
            uint64_t space = IXOS_IXCC_SLAB_BYTES - soff;
            uint64_t take  = clen - copied;
            if (take > space) take = space;
            prx_copy_mem(slabs[sidx] + soff, st->pt_buf + copied, take);
            copied += take;
        }
        received += clen;
    }

    prx_net_close(st, sock_id);

    /* Verify EXACT 256-bit BLAKE3 digest BEFORE touching `ixos_load_code`! */
    b3_hash_iovec(&iov, st->b3_stack, st->b3_chunk, st->got_hash);
    if (!prx_ct_eq(st->got_hash, expected_hash, 32ULL)) {
        for (uint64_t i = 0ULL; i < need_slabs; i++) (void)ixos_slab_free(slabs[i]);
        tls_send_err(cli_resp_cid, -PROXY_EACCES);
        return;
    }

    int64_t code_id = (need_slabs == 1ULL)
        ? ixos_load_code(slabs[0], total_size)
        : ixos_load_code_chunks(&iov);

    for (uint64_t i = 0ULL; i < need_slabs; i++) (void)ixos_slab_free(slabs[i]);

    if (code_id < 0LL) {
        tls_send_err(cli_resp_cid, code_id);
        return;
    }

    tls_send_ok_module(cli_resp_cid, (uint64_t)code_id, total_size);
}

/* ==================== Core Proxy Service Loop & Entrypoints ==================== */

static int noise_proxy_serve(uint64_t cli_req_cid, uint64_t cli_resp_cid,
                             uint64_t net_req_cid, uint64_t net_resp_cid) {
    struct noise_proxy_state *st = (struct noise_proxy_state *)ixos_slab_alloc(4);
    if (!st) return 1;
    prx_zero_mem(st, sizeof(*st));

    /* Fail closed on startup if RFC 8439 §2.8.2 or BLAKE3 self-test disagrees! */
    if (!proxy_crypto_self_test(st->frame_buf, st->pt_buf, st->b3_stack, st->b3_chunk)) {
        (void)ixos_slab_free(st);
        return 99;
    }

    st->net_req_cid  = net_req_cid;
    st->net_resp_cid = net_resp_cid;
    st->next_conn_id = 1ULL;

    int running = 1;
    while (running) {
        struct ixos_msg m;
        m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
        int64_t rrc = ixos_ipc_recv(cli_req_cid, 4ULL, &m);
        if (rrc != 0LL) break;

        if ((m.kind != IXOS_MSG_OWNED && m.kind != IXOS_MSG_FROZEN) || m.value == 0ULL) {
            prx_release_msg(&m);
            continue;
        }

        struct tls_req_view req;
        if (!tls_decode_req(m.value, &req, st->req_str, sizeof(st->req_str))) {
            tls_send_err(cli_resp_cid, -PROXY_EINVAL);
            prx_release_msg(&m);
            continue;
        }

        if (req.op == IXOS_TLS_PROXY_REQ_CONNECT) {
            int cidx = prx_alloc_conn(st);
            if (cidx < 0) {
                tls_send_err(cli_resp_cid, -PROXY_EMFILE);
            } else {
                uint64_t sock_id = 0ULL;
                int64_t rc = prx_net_connect(st, req.ip4, req.port, &sock_id);
                if (rc != 0LL) {
                    tls_send_err(cli_resp_cid, rc);
                } else {
                    rc = prx_handshake(st, sock_id, st->req_str);
                    if (rc != 0LL) {
                        prx_net_close(st, sock_id);
                        tls_send_err(cli_resp_cid, rc);
                    } else {
                        uint64_t cid = st->next_conn_id++;
                        st->conns[cidx].active      = 1ULL;
                        st->conns[cidx].conn_id     = cid;
                        st->conns[cidx].net_sock_id = sock_id;
                        st->conns[cidx].tx_nonce    = 0ULL;
                        st->conns[cidx].rx_nonce    = 0ULL;
                        prx_copy_mem(st->conns[cidx].tx_key, IXOS_SESSION_KEY_C2S, 32ULL);
                        prx_copy_mem(st->conns[cidx].rx_key, IXOS_SESSION_KEY_S2C, 32ULL);
                        st->sessions_active++;
                        tls_send_ok_conn(cli_resp_cid, cid);
                    }
                }
            }

        } else if (req.op == IXOS_TLS_PROXY_REQ_SEND) {
            int cidx = prx_find_conn(st, req.conn_id);
            if (cidx < 0) {
                tls_send_err(cli_resp_cid, -PROXY_EBADF);
            } else {
                uint64_t plen = req.data.len;
                if (plen > IXOS_NET_MAX_DATA) plen = IXOS_NET_MAX_DATA;
                if (plen > 0ULL) ixos_ixcc_bytes_copy_out(&req.data, st->pt_buf, plen);
                struct proxy_conn *pc = &st->conns[cidx];
                int64_t rc = prx_send_aead_frame(st, pc->net_sock_id, pc->tx_key,
                                                 pc->tx_nonce, st->pt_buf, plen);
                if (rc != 0LL) {
                    tls_send_err(cli_resp_cid, rc);
                } else {
                    pc->tx_nonce++;
                    st->frames_sealed++;
                    tls_send_ok_sent(cli_resp_cid, plen);
                }
            }

        } else if (req.op == IXOS_TLS_PROXY_REQ_RECV) {
            int cidx = prx_find_conn(st, req.conn_id);
            if (cidx < 0) {
                tls_send_err(cli_resp_cid, -PROXY_EBADF);
            } else {
                struct proxy_conn *pc = &st->conns[cidx];
                uint64_t pt_len = 0ULL;
                int64_t rc = prx_recv_aead_frame(st, pc->net_sock_id, pc->rx_key,
                                                 pc->rx_nonce, st->pt_buf, &pt_len);
                if (rc == 1LL) {
                    tls_send_ok_bytes(cli_resp_cid, 1ULL, st->pt_buf, 0ULL);
                } else if (rc == -PROXY_EPERM) {
                    st->replay_rejected++;
                    tls_send_err(cli_resp_cid, -PROXY_EPERM);
                } else if (rc == -PROXY_EACCES) {
                    st->tamper_rejected++;
                    tls_send_err(cli_resp_cid, -PROXY_EACCES);
                } else if (rc < 0LL) {
                    tls_send_err(cli_resp_cid, rc);
                } else {
                    pc->rx_nonce++;
                    st->frames_opened++;
                    uint64_t out_len = pt_len;
                    if (req.max_len < out_len) out_len = req.max_len;
                    tls_send_ok_bytes(cli_resp_cid, 0ULL, st->pt_buf, out_len);
                }
            }

        } else if (req.op == IXOS_TLS_PROXY_REQ_FETCH_MODULE) {
            if (req.data.len != 32ULL) {
                tls_send_err(cli_resp_cid, -PROXY_EINVAL);
            } else {
                ixos_ixcc_bytes_copy_out(&req.data, st->req_hash, 32ULL);
                prx_handle_fetch_module(st, cli_resp_cid, req.ip4, req.port,
                                        st->req_str, st->req_hash);
            }

        } else if (req.op == IXOS_TLS_PROXY_REQ_CLOSE) {
            int cidx = prx_find_conn(st, req.conn_id);
            if (cidx < 0) {
                tls_send_err(cli_resp_cid, -PROXY_EBADF);
            } else {
                prx_net_close(st, st->conns[cidx].net_sock_id);
                prx_zero_mem(&st->conns[cidx], sizeof(st->conns[cidx]));
                if (st->sessions_active > 0ULL) st->sessions_active--;
                tls_send_ok_unit(cli_resp_cid, 0ULL);
            }

        } else if (req.op == IXOS_TLS_PROXY_REQ_STATS) {
            tls_send_ok_stats(cli_resp_cid, st);

        } else if (req.op == IXOS_TLS_PROXY_REQ_QUIT) {
            tls_send_ok_unit(cli_resp_cid, req.code);
            running = 0;

        } else {
            tls_send_err(cli_resp_cid, -PROXY_EINVAL);
        }

        prx_release_msg(&m);
    }

    for (int i = 0; i < PROXY_MAX_CONNS; i++) {
        if (st->conns[i].active) {
            prx_net_close(st, st->conns[i].net_sock_id);
            prx_zero_mem(&st->conns[i], sizeof(st->conns[i]));
        }
    }
    prx_zero_mem(st, sizeof(*st));
    (void)ixos_slab_free(st);
    return 0;
}

void noise_proxy_main(void *region_base, uint64_t cli_req_cid, uint64_t cli_resp_cid,
                      uint64_t net_req_cid, uint64_t net_resp_cid) {
    (void)region_base;
    int rc = noise_proxy_serve(cli_req_cid, cli_resp_cid, net_req_cid, net_resp_cid);
    ixos_exit((uint64_t)rc);
}

/* Root-capability Suite 3 bootstrap entrypoint (`spawn-net-bidir`): holds `SipCap.load`,
 * `SipCap.lookup`, and `SipCap.spawn` from the control plane; spawns the encrypted server
 * and zero-NetCap/zero-key client SIPs, self-attenuates its own NetCap to a single-port
 * TCP-connect-only capability for `noise_proxy_serve`, verifies that `FETCH_MODULE` admitted
 * `REMOTE_HELLO_ADDR` into the Monitor via `ixos_load_code`, and executes the newly admitted
 * remote `.ixsip` live! */
static const uint64_t PRX_NAT_WORD_TYPE[4] = {
    0x0000000000007e03ULL, 0ULL, 0ULL, 0x0000000000000003ULL
};
static const uint64_t PRX_ENC_SERVER_ADDR[4] = {
    0x0000000000007e20ULL, 0ULL, 0ULL, 0x0000000000000014ULL
};
static const uint64_t PRX_TLS_CLIENT_ADDR[4] = {
    0x0000000000007e20ULL, 0ULL, 0ULL, 0x0000000000000015ULL
};
static const uint64_t PRX_REMOTE_HELLO_ADDR[4] = {
    0x0000000000007e20ULL, 0ULL, 0ULL, 0x0000000000000099ULL
};

static void prx_copy_digest(uint64_t dst[4], const uint64_t src[4]) {
    for (int i = 0; i < 4; i++) dst[i] = src[i];
}

static int64_t prx_root_mint(uint64_t rq, uint64_t rs, uint64_t mask,
                             uint64_t pmin, uint64_t pmax, uint64_t msocks,
                             uint64_t *out_req, uint64_t *out_resp) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -PROXY_ENOMEM;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_mint_cap(&b, mask, pmin, pmax, msocks)) {
        (void)ixos_slab_free(slab);
        return -PROXY_EINVAL;
    }
    ixos_ixcc_builder_commit(&b);
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    int64_t rc = ixos_net_call_slab(rq, rs, slab, &r, &aid);
    if (rc != 0LL) return rc;
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        int64_t st_err = (r.status < 0LL) ? r.status : -PROXY_EIO;
        (void)ixos_drop_arena(aid);
        return st_err;
    }
    *out_req  = r.sub_req_cid;
    *out_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);
    return 0LL;
}

static void prx_root_quit_net(uint64_t rq, uint64_t rs, uint64_t code) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_quit(&b, code)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    if (ixos_net_call_slab(rq, rs, slab, &r, &aid) == 0LL) {
        (void)ixos_drop_arena(aid);
    }
}

static int prx_wait_word(uint64_t cid, uint64_t *out_val) {
    struct ixos_msg m;
    m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
    if (ixos_ipc_recv(cid, 4ULL, &m) != 0LL || m.kind != IXOS_MSG_INLINE_WORD) return 0;
    *out_val = m.value;
    return 1;
}

uint64_t noise_proxy_suite3_main(void *region_base, uint64_t root_net_req,
                                 uint64_t root_net_resp, uint64_t account) {
    (void)region_base;

    /* 1. Confirm `REMOTE_HELLO_ADDR` is NOT loaded in the Monitor before Suite 3! */
    if (ixos_lookup_entry(PRX_REMOTE_HELLO_ADDR) != -2LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 80ULL);
        return 80ULL;
    }

    /* 2. Spawn isolated encrypted server SIP with TCP-listen-only NetCap. */
    uint64_t es_req = 0ULL, es_resp = 0ULL;
    if (prx_root_mint(root_net_req, root_net_resp, IXOS_NET_CAP_TCP_LISTEN,
                      1ULL, 65535ULL, 4ULL, &es_req, &es_resp) != 0LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 81ULL);
        return 81ULL;
    }
    int64_t port_ch  = ixos_open_chan(IXOS_SELF_SIP, PRX_NAT_WORD_TYPE, 1ULL);
    int64_t srv_done = ixos_open_chan(IXOS_SELF_SIP, PRX_NAT_WORD_TYPE, 1ULL);
    if (port_ch < 0LL || srv_done < 0LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 82ULL);
        return 82ULL;
    }

    struct ixos_spawn_arg sa[5];
    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[0].arg0 = es_req; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    prx_copy_digest(sa[0].type_addr, IXOS_NET_REQ_TYPE);
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = es_resp; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    prx_copy_digest(sa[1].type_addr, IXOS_NET_RESP_TYPE);
    sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = (uint64_t)port_ch; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    prx_copy_digest(sa[2].type_addr, PRX_NAT_WORD_TYPE);
    sa[3].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[3].arg0 = (uint64_t)srv_done; sa[3].offset = 0ULL; sa[3].cls = 0ULL;
    prx_copy_digest(sa[3].type_addr, PRX_NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, PRX_ENC_SERVER_ADDR, sa, 4ULL) < 0LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 83ULL);
        return 83ULL;
    }

    uint64_t enc_port = 0ULL;
    if (!prx_wait_word((uint64_t)port_ch, &enc_port) || enc_port == 0ULL) {
        prx_root_quit_net(root_net_req, root_net_resp, 84ULL);
        return 84ULL;
    }

    /* 3. Self-attenuate proxy NetCap to single-port TCP-connect-only `[enc_port..enc_port]`. */
    uint64_t att_req = 0ULL, att_resp = 0ULL;
    if (prx_root_mint(root_net_req, root_net_resp, IXOS_NET_CAP_TCP_CONNECT,
                      enc_port, enc_port, 4ULL, &att_req, &att_resp) != 0LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 85ULL);
        return 85ULL;
    }

    /* 4. Open typed TLS proxy channels and spawn ZERO-NetCap, ZERO-key client SIP! */
    int64_t tls_req  = ixos_open_chan(IXOS_SELF_SIP, IXOS_TLS_PROXY_REQ_TYPE, 4ULL);
    int64_t tls_resp = ixos_open_chan(IXOS_SELF_SIP, IXOS_TLS_PROXY_RESP_TYPE, 4ULL);
    int64_t cli_done = ixos_open_chan(IXOS_SELF_SIP, PRX_NAT_WORD_TYPE, 1ULL);
    if (tls_req < 0LL || tls_resp < 0LL || cli_done < 0LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 86ULL);
        return 86ULL;
    }

    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[0].arg0 = (uint64_t)tls_req; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    prx_copy_digest(sa[0].type_addr, IXOS_TLS_PROXY_REQ_TYPE);
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = (uint64_t)tls_resp; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    prx_copy_digest(sa[1].type_addr, IXOS_TLS_PROXY_RESP_TYPE);
    sa[2].kind = IXOS_SPAWN_ARG_WORD; sa[2].arg0 = enc_port; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    prx_copy_digest(sa[2].type_addr, PRX_NAT_WORD_TYPE);
    sa[3].kind = IXOS_SPAWN_ARG_WORD; sa[3].arg0 = account; sa[3].offset = 0ULL; sa[3].cls = 0ULL;
    prx_copy_digest(sa[3].type_addr, PRX_NAT_WORD_TYPE);
    sa[4].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[4].arg0 = (uint64_t)cli_done; sa[4].offset = 0ULL; sa[4].cls = 0ULL;
    prx_copy_digest(sa[4].type_addr, PRX_NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, PRX_TLS_CLIENT_ADDR, sa, 5ULL) < 0LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 87ULL);
        return 87ULL;
    }

    /* 5. Serve the isolated proxy protocol using ONLY the attenuated TCP-connect NetCap! */
    int prc = noise_proxy_serve((uint64_t)tls_req, (uint64_t)tls_resp, att_req, att_resp);
    if (prc != 0) {
        prx_root_quit_net(root_net_req, root_net_resp, (uint64_t)prc);
        return (uint64_t)prc;
    }

    uint64_t cli_rc = 0ULL, srv_rc = 0ULL;
    if (!prx_wait_word((uint64_t)cli_done, &cli_rc) || cli_rc != 1ULL ||
        !prx_wait_word((uint64_t)srv_done, &srv_rc) || srv_rc != 1ULL) {
        prx_root_quit_net(root_net_req, root_net_resp, 88ULL);
        return 88ULL;
    }

    /* 6. Confirm `REMOTE_HELLO_ADDR` is now admitted by `ixos_load_code` & execute it live! */
    if (ixos_lookup_entry(PRX_REMOTE_HELLO_ADDR) < 0LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 89ULL);
        return 89ULL;
    }
    int64_t rem_done = ixos_open_chan(IXOS_SELF_SIP, PRX_NAT_WORD_TYPE, 1ULL);
    if (rem_done < 0LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 90ULL);
        return 90ULL;
    }
    struct ixos_spawn_arg rsa[1];
    rsa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    rsa[0].arg0 = (uint64_t)rem_done; rsa[0].offset = 0ULL; rsa[0].cls = 0ULL;
    prx_copy_digest(rsa[0].type_addr, PRX_NAT_WORD_TYPE);
    if (ixos_spawn_typed(account, PRX_REMOTE_HELLO_ADDR, rsa, 1ULL) < 0LL) {
        prx_root_quit_net(root_net_req, root_net_resp, 91ULL);
        return 91ULL;
    }
    uint64_t rem_rc = 0ULL;
    if (!prx_wait_word((uint64_t)rem_done, &rem_rc) || rem_rc != 42ULL) {
        prx_root_quit_net(root_net_req, root_net_resp, 92ULL);
        return 92ULL;
    }

    const char *ok_msg = "STAGE2B_CRYPTO_REMOTE_OK\n";
    (void)ixos_io(IXOS_IO_WRITE, 1ULL, ok_msg, ixos_fs_cstrlen(ok_msg));
    prx_root_quit_net(root_net_req, root_net_resp, 0ULL);
    return 0ULL;
}

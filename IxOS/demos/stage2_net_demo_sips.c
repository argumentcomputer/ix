/*
 * Stage 2A + 2B Multi-SIP Networking, IPv6, Zero-Copy RX DMA, Rate-Limit Quota,
 * Isolated DNS Resolver & RFC 8439 ChaCha20-Poly1305 Remote Code Admission Test
 * Suite SIPs (`stage2_net_demo_sips.c`)
 *
 * Six freestanding, zero-libc, zero-syscall x86-64 SIP entrypoints exercising the
 * complete Stage 2A + 2B architecture live on 4-core `ixosd`:
 *
 *   1. `stage2_orchestrator_main`: Root orchestrator wired to `linux_net_sip` via
 *      `spawn-net-bidir`. Orchestrates Suites 1, 2, and 3 sequentially and shuts
 *      down `linux_net_sip` cleanly with `QUIT(0)`.
 *   2. `stage2_s1_worker_main`: Attenuated IPv6 TCP-connect-only worker that sends a
 *      multi-chunk `10,000B` (`4093 + 4093 + 1814`) stream over `::1` TCP and verifies
 *      the server's exact-sum confirmation.
 *   3. `stage2_mock_dns_server_main`: Isolated loopback UDP RFC 1035 mock DNS server
 *      serving `ixos.local` (`A -> 127.0.0.42`), `v6.ixos.local` (`AAAA -> ::1`), and
 *      adversarial `evil-loop.local` (self-looping compression pointer `[0xC0, 0x0C]`).
 *   4. `stage2_dns_client_main`: Zero-`NetCap` client holding ONLY `DnsCap` to
 *      `dns_resolver_sip`. Verifies cache miss (`fromCache=0`), zero-copy `PF_R`
 *      cache hit (`fromCache=1` + exact same physical `PF_R` slab base), AAAA query,
 *      compression-loop rejection (`ERR(22)`), `STATS`, `FLUSH`, and `QUIT`.
 *   5. `stage2_enc_server_main`: Isolated RFC 8439 ChaCha20-Poly1305 encrypted TCP
 *      server serving encrypted echo, adversarial tag-tamper (`SEND_TAMPER`),
 *      adversarial nonce-0 replay (`SEND_REPLAY`), and encrypted `.ixsip` remote
 *      code streaming (`GET_MODULE:hello_remote.ixsip`).
 *   6. `stage2_tls_client_main`: Zero-`NetCap`, zero-key client holding ONLY `TlsCap`
 *      to `noise_proxy_sip`. Verifies encrypted echo, tamper rejection (`ERR(13)`),
 *      replay rejection (`ERR(1)`), post-attack recovery, wrong-hash remote `.ixsip`
 *      rejection BEFORE `ixos_load_code`, valid-BLAKE3 remote `.ixsip` admission +
 *      live execution (`REMOTE_ADMITTED_SIP_EXECUTED`), `STATS`, and `QUIT`.
 */

#include "ixos_net_abi.h"

#define S2_MAX_POLL_ITERS 40000ULL
#define S2_STREAM_BYTES   10000ULL
#define S2_HDR_LEN        12ULL
#define S2_TAG_LEN        16ULL
#define S2_HS_C2S_SEQ     0xFFFFFFFFFFFFFFFEULL
#define S2_HS_S2C_SEQ     0xFFFFFFFFFFFFFFFFULL

/* Pinned 256-bit type & entrypoint addresses matching `run_net_stage2_demo.sh`. */
static const uint64_t NAT_WORD_TYPE[4] = {
    0x0000000000007e03ULL, 0ULL, 0ULL, 0x0000000000000003ULL
};
static const uint64_t DNS_RESOLVER_ADDR[4] = {
    0x0000000000007e20ULL, 0ULL, 0ULL, 0x0000000000000001ULL
};
static const uint64_t S2_S1_WORKER_ADDR[4] = {
    0x0000000000007e20ULL, 0ULL, 0ULL, 0x0000000000000011ULL
};
static const uint64_t S2_MOCK_DNS_ADDR[4] = {
    0x0000000000007e20ULL, 0ULL, 0ULL, 0x0000000000000012ULL
};
static const uint64_t S2_DNS_CLIENT_ADDR[4] = {
    0x0000000000007e20ULL, 0ULL, 0ULL, 0x0000000000000013ULL
};
static const uint64_t IX_DNS_RESOLVER_ADDR[4] = {
    0x000000000000a802ULL, 0ULL, 0ULL, 0x0000000000000001ULL
};
static const uint64_t S2C_DNS_CLIENT_ADDR[4] = {
    0x0000000000007e20ULL, 0ULL, 0ULL, 0x0000000000000021ULL
};

static const uint64_t IPV6_LOOPBACK[4]    = { 0ULL, 0ULL, 0ULL, 1ULL };
static const uint64_t IPV6_V4MAPPED[4]    = { 0ULL, 0ULL, 0xFFFFULL, 0x7F000001ULL };
static const uint64_t IPV6_EXTERNAL[4]    = { 0x20010DB8ULL, 0ULL, 0ULL, 1ULL };

/* Pre-shared directional keys matching `noise_proxy_sip.c` (held ONLY by `stage2_enc_server_main`!). */
static const uint8_t SRV_SESSION_KEY_C2S[32] = {
    0x49, 0x78, 0x4f, 0x53, 0x2d, 0x43, 0x32, 0x53,
    0x10, 0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87,
    0x98, 0xa9, 0xba, 0xcb, 0xdc, 0xed, 0xfe, 0x0f,
    0x1f, 0x2e, 0x3d, 0x4c, 0x5b, 0x6a, 0x79, 0x88
};

static const uint8_t SRV_SESSION_KEY_S2C[32] = {
    0x49, 0x78, 0x4f, 0x53, 0x2d, 0x53, 0x32, 0x43,
    0xf1, 0xe2, 0xd3, 0xc4, 0xb5, 0xa6, 0x97, 0x88,
    0x79, 0x6a, 0x5b, 0x4c, 0x3d, 0x2e, 0x1f, 0x00,
    0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18
};

/* ==================== Zero-Libc Utility Helpers ==================== */

static void s2_log(const char *s) {
    uint64_t n = ixos_fs_cstrlen(s);
    if (n > 0ULL) (void)ixos_io(IXOS_IO_WRITE, 1ULL, s, n);
}

static void s2_zero(void *p, uint64_t n) {
    volatile uint8_t *d = (volatile uint8_t *)p;
    for (uint64_t i = 0ULL; i < n; i++) d[i] = 0U;
}

static void s2_copy(void *dst, const void *src, uint64_t n) {
    volatile uint8_t *d = (volatile uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (uint64_t i = 0ULL; i < n; i++) d[i] = s[i];
}

static int s2_memeq(const uint8_t *a, const void *b, uint64_t n) {
    const uint8_t *pb = (const uint8_t *)b;
    uint8_t diff = 0U;
    for (uint64_t i = 0ULL; i < n; i++) diff |= (uint8_t)(a[i] ^ pb[i]);
    return (diff == 0U) ? 1 : 0;
}

static void s2_copy_digest(uint64_t dst[4], const uint64_t src[4]) {
    for (int i = 0; i < 4; i++) dst[i] = src[i];
}

static inline uint32_t s2_le32(const uint8_t *p) {
    return ((uint32_t)p[0]) | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline void s2_put_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
    p[2] = (uint8_t)((v >> 16) & 0xFFU);
    p[3] = (uint8_t)((v >> 24) & 0xFFU);
}

static inline uint64_t s2_le64(const uint8_t *p) {
    return (uint64_t)s2_le32(p) | ((uint64_t)s2_le32(p + 4) << 32);
}

static inline void s2_put_le64(uint8_t *p, uint64_t v) {
    s2_put_le32(p, (uint32_t)(v & 0xFFFFFFFFULL));
    s2_put_le32(p + 4, (uint32_t)(v >> 32));
}

static inline uint32_t s2_rotl32(uint32_t x, uint32_t n) {
    return (x << n) | (x >> (32U - n));
}

static uint8_t s2_pattern_byte(uint64_t i) {
    return (uint8_t)(((i * 37ULL) + 13ULL) & 0xFFULL);
}

/* ==================== Pure Freestanding RFC 8439 ChaCha20-Poly1305 (Server Side) ==================== */

static inline void s2_qr(uint32_t s[16], int a, int b, int c, int d) {
    s[a] += s[b]; s[d] = s2_rotl32(s[d] ^ s[a], 16U);
    s[c] += s[d]; s[b] = s2_rotl32(s[b] ^ s[c], 12U);
    s[a] += s[b]; s[d] = s2_rotl32(s[d] ^ s[a], 8U);
    s[c] += s[d]; s[b] = s2_rotl32(s[b] ^ s[c], 7U);
}

static void s2_chacha20_block(const uint8_t key[32], uint32_t counter,
                              const uint8_t nonce[12], uint8_t out[64]) {
    uint32_t st[16], ws[16];
    st[0] = 0x61707865U; st[1] = 0x3320646EU;
    st[2] = 0x79622D32U; st[3] = 0x6B206574U;
    for (int i = 0; i < 8; i++) st[4 + i] = s2_le32(key + 4 * i);
    st[12] = counter;
    st[13] = s2_le32(nonce + 0);
    st[14] = s2_le32(nonce + 4);
    st[15] = s2_le32(nonce + 8);
    for (int i = 0; i < 16; i++) ws[i] = st[i];
    for (int r = 0; r < 10; r++) {
        s2_qr(ws, 0, 4,  8, 12); s2_qr(ws, 1, 5,  9, 13);
        s2_qr(ws, 2, 6, 10, 14); s2_qr(ws, 3, 7, 11, 15);
        s2_qr(ws, 0, 5, 10, 15); s2_qr(ws, 1, 6, 11, 12);
        s2_qr(ws, 2, 7,  8, 13); s2_qr(ws, 3, 4,  9, 14);
    }
    for (int i = 0; i < 16; i++) s2_put_le32(out + 4 * i, ws[i] + st[i]);
}

static void s2_chacha20_xor(const uint8_t key[32], uint32_t counter,
                            const uint8_t nonce[12],
                            const uint8_t *in, uint8_t *out, uint64_t len) {
    uint8_t ks[64];
    uint64_t off = 0ULL;
    uint32_t ctr = counter;
    while (off < len) {
        s2_chacha20_block(key, ctr++, nonce, ks);
        uint64_t take = len - off;
        if (take > 64ULL) take = 64ULL;
        for (uint64_t i = 0ULL; i < take; i++) out[off + i] = (uint8_t)(in[off + i] ^ ks[i]);
        off += take;
    }
    s2_zero(ks, sizeof(ks));
}

struct s2_poly_ctx {
    uint64_t r0, r1, r2, r3, r4;
    uint64_t s1, s2, s3, s4;
    uint64_t h0, h1, h2, h3, h4;
    uint32_t pad[4];
    uint8_t  buf[16];
    uint64_t leftover;
};

static void s2_poly_init(struct s2_poly_ctx *st, const uint8_t otk[32]) {
    st->r0 = ((uint64_t)s2_le32(otk + 0)) & 0x3FFFFFFULL;
    st->r1 = ((uint64_t)(s2_le32(otk + 3) >> 2)) & 0x3FFFF03ULL;
    st->r2 = ((uint64_t)(s2_le32(otk + 6) >> 4)) & 0x3FFC0FFULL;
    st->r3 = ((uint64_t)(s2_le32(otk + 9) >> 6)) & 0x3F03FFFULL;
    st->r4 = ((uint64_t)(s2_le32(otk + 12) >> 8)) & 0x00FFFFFULL;
    st->s1 = st->r1 * 5ULL; st->s2 = st->r2 * 5ULL;
    st->s3 = st->r3 * 5ULL; st->s4 = st->r4 * 5ULL;
    st->h0 = 0ULL; st->h1 = 0ULL; st->h2 = 0ULL; st->h3 = 0ULL; st->h4 = 0ULL;
    st->pad[0] = s2_le32(otk + 16); st->pad[1] = s2_le32(otk + 20);
    st->pad[2] = s2_le32(otk + 24); st->pad[3] = s2_le32(otk + 28);
    st->leftover = 0ULL;
}

static void s2_poly_block(struct s2_poly_ctx *st, const uint8_t *blk,
                          uint64_t len, int is_partial) {
    uint8_t tmp[17];
    s2_zero(tmp, sizeof(tmp));
    if (len > 0ULL) s2_copy(tmp, blk, len);
    if (is_partial) tmp[len] = 1U; else tmp[16] = 1U;
    uint64_t h0 = st->h0 + (((uint64_t)s2_le32(tmp + 0)) & 0x3FFFFFFULL);
    uint64_t h1 = st->h1 + (((uint64_t)(s2_le32(tmp + 3) >> 2)) & 0x3FFFFFFULL);
    uint64_t h2 = st->h2 + (((uint64_t)(s2_le32(tmp + 6) >> 4)) & 0x3FFFFFFULL);
    uint64_t h3 = st->h3 + (((uint64_t)(s2_le32(tmp + 9) >> 6)) & 0x3FFFFFFULL);
    uint64_t h4 = st->h4 + ((uint64_t)(s2_le32(tmp + 12) >> 8) | ((uint64_t)tmp[16] << 24));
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

static void s2_poly_update(struct s2_poly_ctx *st, const uint8_t *data, uint64_t len) {
    uint64_t off = 0ULL;
    if (st->leftover > 0ULL) {
        uint64_t want = 16ULL - st->leftover;
        if (want > len) want = len;
        s2_copy(st->buf + st->leftover, data, want);
        st->leftover += want;
        off += want;
        if (st->leftover == 16ULL) {
            s2_poly_block(st, st->buf, 16ULL, 0);
            st->leftover = 0ULL;
        }
    }
    while (off + 16ULL <= len) {
        s2_poly_block(st, data + off, 16ULL, 0);
        off += 16ULL;
    }
    if (off < len) {
        s2_copy(st->buf, data + off, len - off);
        st->leftover = len - off;
    }
}

static void s2_poly_finish(struct s2_poly_ctx *st, uint8_t tag[16]) {
    if (st->leftover > 0ULL) {
        s2_poly_block(st, st->buf, st->leftover, 1);
        st->leftover = 0ULL;
    }
    uint64_t h0 = st->h0, h1 = st->h1, h2 = st->h2, h3 = st->h3, h4 = st->h4, c;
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
    s2_put_le32(tag + 0, (uint32_t)f0); s2_put_le32(tag + 4, (uint32_t)f1);
    s2_put_le32(tag + 8, (uint32_t)f2); s2_put_le32(tag + 12, (uint32_t)f3);
}

static void s2_aead_tag(const uint8_t key[32], const uint8_t nonce[12],
                        const uint8_t *aad, uint64_t aad_len,
                        const uint8_t *ct, uint64_t ct_len, uint8_t tag[16]) {
    uint8_t blk0[64], zeros[16], lens[16];
    s2_chacha20_block(key, 0U, nonce, blk0);
    struct s2_poly_ctx ctx;
    s2_poly_init(&ctx, blk0);
    s2_zero(blk0, sizeof(blk0));
    s2_zero(zeros, sizeof(zeros));
    if (aad_len > 0ULL) s2_poly_update(&ctx, aad, aad_len);
    uint64_t ap = (16ULL - (aad_len & 15ULL)) & 15ULL;
    if (ap > 0ULL) s2_poly_update(&ctx, zeros, ap);
    if (ct_len > 0ULL) s2_poly_update(&ctx, ct, ct_len);
    uint64_t cp = (16ULL - (ct_len & 15ULL)) & 15ULL;
    if (cp > 0ULL) s2_poly_update(&ctx, zeros, cp);
    s2_put_le64(lens + 0, aad_len);
    s2_put_le64(lens + 8, ct_len);
    s2_poly_update(&ctx, lens, 16ULL);
    s2_poly_finish(&ctx, tag);
}

static void s2_aead_seal(const uint8_t key[32], uint64_t seq,
                         const uint8_t *aad, uint64_t aad_len,
                         const uint8_t *pt, uint64_t pt_len,
                         uint8_t *ct_out, uint8_t tag_out[16]) {
    uint8_t nonce[12];
    nonce[0] = 0U; nonce[1] = 0U; nonce[2] = 0U; nonce[3] = 0U;
    s2_put_le64(nonce + 4, seq);
    if (pt_len > 0ULL) s2_chacha20_xor(key, 1U, nonce, pt, ct_out, pt_len);
    s2_aead_tag(key, nonce, aad, aad_len, ct_out, pt_len, tag_out);
}

static int s2_aead_open(const uint8_t key[32], uint64_t seq,
                        const uint8_t *aad, uint64_t aad_len,
                        const uint8_t *ct, uint64_t ct_len,
                        const uint8_t tag[16], uint8_t *pt_out) {
    uint8_t nonce[12], expected[16];
    nonce[0] = 0U; nonce[1] = 0U; nonce[2] = 0U; nonce[3] = 0U;
    s2_put_le64(nonce + 4, seq);
    s2_aead_tag(key, nonce, aad, aad_len, ct, ct_len, expected);
    if (!s2_memeq(tag, expected, 16ULL)) return 0;
    if (ct_len > 0ULL) s2_chacha20_xor(key, 1U, nonce, ct, pt_out, ct_len);
    return 1;
}

/* ==================== NetCap RPC Helpers ==================== */

static int64_t net_rpc_get_info_flags(uint64_t rq, uint64_t rs, uint64_t flags,
                                      struct ixos_net_resp_view *out, uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_get_info(&b, flags)) { (void)ixos_slab_free(slab); return -22LL; }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

static int64_t net_rpc_get_info(uint64_t rq, uint64_t rs,
                                struct ixos_net_resp_view *out, uint64_t *aid) {
    return net_rpc_get_info_flags(rq, rs, 0ULL, out, aid);
}

static int64_t net_rpc_tcp_listen(uint64_t rq, uint64_t rs, uint64_t ip4, uint64_t port,
                                  uint64_t backlog, struct ixos_net_resp_view *out, uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_tcp_listen(&b, ip4, port, backlog)) {
        (void)ixos_slab_free(slab); return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

static int64_t net_rpc_tcp6_listen(uint64_t rq, uint64_t rs, const uint64_t ip6[4],
                                   uint64_t port, uint64_t backlog,
                                   struct ixos_net_resp_view *out, uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_tcp6_listen(&b, ip6, port, backlog)) {
        (void)ixos_slab_free(slab); return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

static int64_t net_rpc_tcp6_connect(uint64_t rq, uint64_t rs, const uint64_t ip6[4],
                                    uint64_t port, struct ixos_net_resp_view *out, uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_tcp6_connect(&b, ip6, port)) {
        (void)ixos_slab_free(slab); return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

static int64_t net_rpc_tcp_accept_wait(uint64_t rq, uint64_t rs, uint64_t listen_id,
                                       uint64_t *out_conn) {
    for (uint64_t it = 0ULL; it < S2_MAX_POLL_ITERS; it++) {
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -12LL;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_tcp_accept(&b, listen_id)) {
            (void)ixos_slab_free(slab); return -22LL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(rq, rs, slab, &r, &aid);
        if (rc != 0LL) return rc;
        if (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_ACCEPT) {
            *out_conn = r.sock_id;
            (void)ixos_drop_arena(aid);
            return 0LL;
        }
        int64_t st = r.status;
        (void)ixos_drop_arena(aid);
        if (st == -11LL) { ixos_yield(); continue; }
        return (st < 0LL) ? st : -5LL;
    }
    return -110LL;
}

static int64_t net_rpc_send_all(uint64_t rq, uint64_t rs, uint64_t sock_id,
                                const uint8_t *data, uint64_t len) {
    uint64_t sent = 0ULL;
    for (uint64_t it = 0ULL; sent < len && it < S2_MAX_POLL_ITERS; it++) {
        uint64_t chunk = len - sent;
        if (chunk > IXOS_NET_MAX_DATA) chunk = IXOS_NET_MAX_DATA;
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -12LL;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_send(&b, sock_id, 0ULL, data + sent, chunk)) {
            (void)ixos_slab_free(slab); return -22LL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(rq, rs, slab, &r, &aid);
        if (rc != 0LL) return rc;
        if (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_SENT) {
            uint64_t w = r.written;
            (void)ixos_drop_arena(aid);
            if (w == 0ULL) return -5LL;
            sent += w;
            continue;
        }
        int64_t st = r.status;
        (void)ixos_drop_arena(aid);
        if (st == -11LL) { ixos_yield(); continue; }
        return (st < 0LL) ? st : -5LL;
    }
    return (sent == len) ? 0LL : -110LL;
}

static int64_t net_rpc_recv_exact(uint64_t rq, uint64_t rs, uint64_t sock_id,
                                  uint8_t *dst, uint64_t want, int allow_eof_zero) {
    uint64_t got = 0ULL;
    for (uint64_t it = 0ULL; got < want && it < S2_MAX_POLL_ITERS; it++) {
        uint64_t ask = want - got;
        if (ask > IXOS_NET_MAX_DATA) ask = IXOS_NET_MAX_DATA;
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -12LL;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_recv(&b, sock_id, ask, 0ULL)) {
            (void)ixos_slab_free(slab); return -22LL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(rq, rs, slab, &r, &aid);
        if (rc != 0LL) return rc;
        if (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_BYTES) {
            uint64_t n = r.data.len;
            if (n > want - got) n = want - got;
            if (n > 0ULL) { ixos_ixcc_bytes_copy_out(&r.data, dst + got, n); got += n; }
            uint64_t eof = r.eof;
            (void)ixos_drop_arena(aid);
            if (eof != 0ULL) {
                if (got == 0ULL && allow_eof_zero) return 1LL;
                if (got < want) return -104LL;
            }
            continue;
        }
        int64_t st = r.status;
        (void)ixos_drop_arena(aid);
        if (st == -11LL) { ixos_yield(); continue; }
        return (st < 0LL) ? st : -5LL;
    }
    return (got == want) ? 0LL : -110LL;
}

static int64_t net_rpc_udp_bind(uint64_t rq, uint64_t rs, uint64_t ip4, uint64_t port,
                                struct ixos_net_resp_view *out, uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_udp_bind(&b, ip4, port)) {
        (void)ixos_slab_free(slab); return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

static int64_t net_rpc_udp_sendto(uint64_t rq, uint64_t rs, uint64_t sock_id,
                                  uint64_t ip4, uint64_t port, const void *data, uint64_t len,
                                  struct ixos_net_resp_view *out, uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_udp_sendto(&b, sock_id, ip4, port, data, len)) {
        (void)ixos_slab_free(slab); return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

static int64_t net_rpc_udp6_bind(uint64_t rq, uint64_t rs, const uint64_t ip6[4], uint64_t port,
                                 struct ixos_net_resp_view *out, uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_udp6_bind(&b, ip6, port)) {
        (void)ixos_slab_free(slab); return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

static int64_t net_rpc_udp6_sendto(uint64_t rq, uint64_t rs, uint64_t sock_id,
                                   const uint64_t ip6[4], uint64_t port,
                                   const void *data, uint64_t len,
                                   struct ixos_net_resp_view *out, uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_udp6_sendto(&b, sock_id, ip6, port, data, len)) {
        (void)ixos_slab_free(slab); return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

static int64_t net_rpc_udp6_recvfrom_wait(uint64_t rq, uint64_t rs, uint64_t sock_id,
                                          uint8_t *dst, uint64_t max_len,
                                          uint64_t *out_len, uint64_t out_ip6[4],
                                          uint64_t *out_port) {
    for (uint64_t it = 0ULL; it < S2_MAX_POLL_ITERS; it++) {
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -12LL;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_udp6_recvfrom(&b, sock_id, max_len)) {
            (void)ixos_slab_free(slab); return -22LL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(rq, rs, slab, &r, &aid);
        if (rc != 0LL) return rc;
        if (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_DATAGRAM6) {
            uint64_t n = r.data.len;
            if (n > max_len) n = max_len;
            if (n > 0ULL) ixos_ixcc_bytes_copy_out(&r.data, dst, n);
            *out_len = n;
            for (int i = 0; i < 4; i++) out_ip6[i] = r.ip6[i];
            *out_port = r.port;
            (void)ixos_drop_arena(aid);
            return 0LL;
        }
        int64_t st = r.status;
        (void)ixos_drop_arena(aid);
        if (st == -11LL) { ixos_yield(); continue; }
        return (st < 0LL) ? st : -5LL;
    }
    return -110LL;
}

static int64_t net_rpc_close(uint64_t rq, uint64_t rs, uint64_t sock_id) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_close(&b, sock_id)) { (void)ixos_slab_free(slab); return -22LL; }
    ixos_ixcc_builder_commit(&b);
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    int64_t rc = ixos_net_call_slab(rq, rs, slab, &r, &aid);
    if (rc != 0LL) return rc;
    int64_t ret = r.status;
    (void)ixos_drop_arena(aid);
    return ret;
}

static int64_t net_rpc_mint_cap(uint64_t rq, uint64_t rs, uint64_t mask,
                                uint64_t pmin, uint64_t pmax, uint64_t msocks,
                                struct ixos_net_resp_view *out, uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_mint_cap(&b, mask, pmin, pmax, msocks)) {
        (void)ixos_slab_free(slab); return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

static int64_t net_rpc_quit(uint64_t rq, uint64_t rs, uint64_t code) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_quit(&b, code)) { (void)ixos_slab_free(slab); return -22LL; }
    ixos_ixcc_builder_commit(&b);
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    int64_t rc = ixos_net_call_slab(rq, rs, slab, &r, &aid);
    if (rc != 0LL) return rc;
    int64_t ret = r.status;
    (void)ixos_drop_arena(aid);
    return ret;
}

/* ==================== 1. Suite 1 IPv6 Multi-Chunk Worker SIP ==================== */

uint64_t stage2_s1_worker_main(void *region_base, uint64_t sub_req_cid, uint64_t sub_resp_cid,
                               uint64_t port6, uint64_t done_cid) {
    (void)region_base;
    uint8_t *buf = (uint8_t *)ixos_slab_alloc(4);
    if (!buf) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 10ULL, 0ULL, NAT_WORD_TYPE);
        return 10ULL;
    }
    for (uint64_t i = 0ULL; i < S2_STREAM_BYTES; i++) buf[i] = s2_pattern_byte(i);

    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    if (net_rpc_tcp6_connect(sub_req_cid, sub_resp_cid, IPV6_LOOPBACK, port6, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET6) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)ixos_slab_free(buf);
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 11ULL, 0ULL, NAT_WORD_TYPE);
        return 11ULL;
    }
    uint64_t sock = r.sock_id;
    (void)ixos_drop_arena(aid);

    /* Send 10,000B in 3 exact chunks: 4093 + 4093 + 1814! */
    if (net_rpc_send_all(sub_req_cid, sub_resp_cid, sock, buf, 4093ULL) != 0LL ||
        net_rpc_send_all(sub_req_cid, sub_resp_cid, sock, buf + 4093ULL, 4093ULL) != 0LL ||
        net_rpc_send_all(sub_req_cid, sub_resp_cid, sock, buf + 8186ULL, 1814ULL) != 0LL) {
        (void)net_rpc_close(sub_req_cid, sub_resp_cid, sock);
        (void)ixos_slab_free(buf);
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 12ULL, 0ULL, NAT_WORD_TYPE);
        return 12ULL;
    }

    /* Receive server confirmation "V6-10K-OK" (9 bytes). */
    uint8_t ack[16];
    if (net_rpc_recv_exact(sub_req_cid, sub_resp_cid, sock, ack, 9ULL, 0) != 0LL ||
        !s2_memeq(ack, "V6-10K-OK", 9ULL)) {
        (void)net_rpc_close(sub_req_cid, sub_resp_cid, sock);
        (void)ixos_slab_free(buf);
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 13ULL, 0ULL, NAT_WORD_TYPE);
        return 13ULL;
    }

    (void)net_rpc_close(sub_req_cid, sub_resp_cid, sock);
    (void)ixos_slab_free(buf);
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 1ULL, 0ULL, NAT_WORD_TYPE);
    return 0ULL;
}

/* ==================== 2. Suite 2 Mock RFC 1035 DNS Server SIP ==================== */

static void dns_srv_put_be16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)((v >> 8) & 0xFFU);
    p[1] = (uint8_t)(v & 0xFFU);
}

static void dns_srv_put_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)((v >> 24) & 0xFFU);
    p[1] = (uint8_t)((v >> 16) & 0xFFU);
    p[2] = (uint8_t)((v >> 8) & 0xFFU);
    p[3] = (uint8_t)(v & 0xFFU);
}

static uint64_t dns_srv_extract_qname(const uint8_t *pkt, uint64_t len,
                                      char *out, uint64_t cap, uint64_t *qend_out) {
    uint64_t pos = 12ULL, opos = 0ULL;
    while (pos < len) {
        uint8_t ll = pkt[pos++];
        if (ll == 0U) {
            if (opos < cap) out[opos] = '\0';
            *qend_out = pos;
            return opos;
        }
        if (ll > 63U || pos + ll > len) return 0ULL;
        if (opos > 0ULL && opos + 1ULL < cap) out[opos++] = '.';
        for (uint8_t k = 0U; k < ll; k++) {
            if (opos + 1ULL < cap) out[opos++] = (char)pkt[pos + k];
        }
        pos += ll;
    }
    return 0ULL;
}

static int dns_srv_cstr_eq(const char *a, const char *b) {
    uint64_t i = 0ULL;
    for (;;) {
        if (a[i] != b[i]) return 0;
        if (a[i] == '\0') return 1;
        i++;
    }
}

uint64_t stage2_mock_dns_server_main(void *region_base, uint64_t srv_req_cid,
                                     uint64_t srv_resp_cid, uint64_t port_out_cid,
                                     uint64_t done_cid) {
    (void)region_base;
    uint8_t *scratch = (uint8_t *)ixos_slab_alloc(4);
    if (!scratch) {
        (void)ixos_ipc_send(port_out_cid, IXOS_MSG_INLINE_WORD, 0ULL, 0ULL, NAT_WORD_TYPE);
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 20ULL, 0ULL, NAT_WORD_TYPE);
        return 20ULL;
    }
    uint8_t *rx   = scratch;
    uint8_t *tx   = scratch + 1024;
    char    *name = (char *)(scratch + 2048);

    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    if (net_rpc_udp_bind(srv_req_cid, srv_resp_cid, IXOS_NET_IPV4_LOOPBACK, 0ULL,
                         &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET || r.port == 0ULL) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)ixos_slab_free(scratch);
        (void)ixos_ipc_send(port_out_cid, IXOS_MSG_INLINE_WORD, 0ULL, 0ULL, NAT_WORD_TYPE);
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 21ULL, 0ULL, NAT_WORD_TYPE);
        return 21ULL;
    }
    uint64_t usock = r.sock_id;
    uint64_t uport = r.port;
    (void)ixos_drop_arena(aid);

    (void)ixos_ipc_send(port_out_cid, IXOS_MSG_INLINE_WORD, uport, 0ULL, NAT_WORD_TYPE);

    for (uint64_t it = 0ULL; it < S2_MAX_POLL_ITERS * 4ULL; it++) {
        void *slab = ixos_slab_alloc(4);
        if (!slab) break;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_udp_recvfrom(&b, usock, 512ULL)) {
            (void)ixos_slab_free(slab);
            break;
        }
        ixos_ixcc_builder_commit(&b);
        aid = 0ULL;
        if (ixos_net_call_slab(srv_req_cid, srv_resp_cid, slab, &r, &aid) != 0LL) break;
        if (r.status == -11LL) {
            (void)ixos_drop_arena(aid);
            ixos_yield();
            continue;
        }
        if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_DATAGRAM) {
            (void)ixos_drop_arena(aid);
            break;
        }
        uint64_t src_ip   = r.ip4;
        uint64_t src_port = r.port;
        uint64_t rlen     = r.data.len;
        if (rlen > 512ULL) rlen = 512ULL;
        if (rlen > 0ULL) ixos_ixcc_bytes_copy_out(&r.data, rx, rlen);
        (void)ixos_drop_arena(aid);

        if (rlen == 4ULL && s2_memeq(rx, "STOP", 4ULL)) {
            break;
        }
        if (rlen < 16ULL) continue;

        uint64_t qend = 0ULL;
        uint64_t nlen = dns_srv_extract_qname(rx, rlen, name, 256ULL, &qend);
        if (nlen == 0ULL || qend + 4ULL > rlen) continue;

        uint16_t qtype = (uint16_t)(((uint16_t)rx[qend] << 8) | (uint16_t)rx[qend + 1]);
        uint64_t tx_len = 0ULL;

        if (dns_srv_cstr_eq(name, "evil-loop.local")) {
            /* Adversarial RFC 1035 self-loop compression pointer [0xC0, 0x0C] at offset 12! */
            tx[0] = rx[0]; tx[1] = rx[1];
            dns_srv_put_be16(tx + 2, 0x8180U);
            dns_srv_put_be16(tx + 4, 1U);
            dns_srv_put_be16(tx + 6, 1U);
            dns_srv_put_be16(tx + 8, 0U);
            dns_srv_put_be16(tx + 10, 0U);
            tx[12] = 0xC0U; tx[13] = 0x0CU; /* Self-pointer to offset 12! */
            dns_srv_put_be16(tx + 14, 1U);
            dns_srv_put_be16(tx + 16, 1U);
            tx_len = 18ULL;
        } else if (dns_srv_cstr_eq(name, "ixos.local") && qtype == 1U) {
            /* Valid A response: 127.0.0.42 (0x7F00002A), TTL = 60, using valid backward pointer 0xC00C. */
            uint64_t qsec = (qend + 4ULL) - 12ULL;
            tx[0] = rx[0]; tx[1] = rx[1];
            dns_srv_put_be16(tx + 2, 0x8180U);
            dns_srv_put_be16(tx + 4, 1U);
            dns_srv_put_be16(tx + 6, 1U);
            dns_srv_put_be16(tx + 8, 0U);
            dns_srv_put_be16(tx + 10, 0U);
            s2_copy(tx + 12, rx + 12, qsec);
            uint64_t p = 12ULL + qsec;
            tx[p++] = 0xC0U; tx[p++] = 0x0CU; /* Valid backward compression pointer to QNAME */
            dns_srv_put_be16(tx + p, 1U);  p += 2ULL; /* TYPE = A */
            dns_srv_put_be16(tx + p, 1U);  p += 2ULL; /* CLASS = IN */
            dns_srv_put_be32(tx + p, 60U); p += 4ULL; /* TTL = 60 */
            dns_srv_put_be16(tx + p, 4U);  p += 2ULL; /* RDLENGTH = 4 */
            tx[p++] = 127U; tx[p++] = 0U; tx[p++] = 0U; tx[p++] = 42U;
            tx_len = p;
        } else if (dns_srv_cstr_eq(name, "v6.ixos.local") && qtype == 28U) {
            /* Valid AAAA response: ::1, TTL = 60. */
            uint64_t qsec = (qend + 4ULL) - 12ULL;
            tx[0] = rx[0]; tx[1] = rx[1];
            dns_srv_put_be16(tx + 2, 0x8180U);
            dns_srv_put_be16(tx + 4, 1U);
            dns_srv_put_be16(tx + 6, 1U);
            dns_srv_put_be16(tx + 8, 0U);
            dns_srv_put_be16(tx + 10, 0U);
            s2_copy(tx + 12, rx + 12, qsec);
            uint64_t p = 12ULL + qsec;
            tx[p++] = 0xC0U; tx[p++] = 0x0CU;
            dns_srv_put_be16(tx + p, 28U); p += 2ULL; /* TYPE = AAAA */
            dns_srv_put_be16(tx + p, 1U);  p += 2ULL; /* CLASS = IN */
            dns_srv_put_be32(tx + p, 60U); p += 4ULL; /* TTL = 60 */
            dns_srv_put_be16(tx + p, 16U); p += 2ULL; /* RDLENGTH = 16 */
            for (int i = 0; i < 15; i++) tx[p++] = 0U;
            tx[p++] = 1U;
            tx_len = p;
        } else {
            /* NXDOMAIN (RCODE = 3). */
            tx[0] = rx[0]; tx[1] = rx[1];
            dns_srv_put_be16(tx + 2, 0x8183U);
            dns_srv_put_be16(tx + 4, 0U);
            dns_srv_put_be16(tx + 6, 0U);
            dns_srv_put_be16(tx + 8, 0U);
            dns_srv_put_be16(tx + 10, 0U);
            tx_len = 12ULL;
        }

        aid = 0ULL;
        if (net_rpc_udp_sendto(srv_req_cid, srv_resp_cid, usock, src_ip, src_port,
                               tx, tx_len, &r, &aid) == 0LL) {
            (void)ixos_drop_arena(aid);
        }
    }

    (void)net_rpc_close(srv_req_cid, srv_resp_cid, usock);
    (void)ixos_slab_free(scratch);
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 1ULL, 0ULL, NAT_WORD_TYPE);
    return 0ULL;
}

/* ==================== 3. Suite 2 Zero-NetCap DNS Client SIP ==================== */

struct dns_cli_resp {
    uint64_t tag;
    uint64_t ip4;
    uint64_t ip6[4];
    uint64_t ttl;
    uint64_t from_cache;
    uint64_t hits, misses, entries, rejected_loops;
    uint64_t code_or_err;
    uint64_t raw_ptr;
};

static int64_t dns_cli_call(uint64_t rq, uint64_t rs, uint64_t op, const char *name,
                            uint64_t word_arg, struct dns_cli_resp *out) {
    s2_zero(out, sizeof(*out));
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    int ok = 0;
    if (op == IXOS_DNS_RESOLVE_REQ_RESOLVE_A || op == IXOS_DNS_RESOLVE_REQ_RESOLVE_AAAA) {
        uint64_t *r = ixos_ixcc_alloc_ctor(&b, (uint16_t)op, 1);
        uint64_t  s = ixos_ixcc_alloc_cstr(&b, name);
        if (r && s) { r[1] = s; ok = 1; }
    } else {
        uint64_t *r = ixos_ixcc_alloc_ctor(&b, (uint16_t)op, 1);
        if (r) { r[1] = ixos_ixcc_tag_u64(word_arg); ok = 1; }
    }
    if (!ok) { (void)ixos_slab_free(slab); return -22LL; }
    ixos_ixcc_builder_commit(&b);

    int64_t rc = ixos_ipc_send(rq, IXOS_MSG_OWNED, (uint64_t)(uintptr_t)slab,
                               IXOS_IXCC_ROOT_OFFSET, IXOS_DNS_RESOLVE_REQ_TYPE);
    if (rc != 0LL) { (void)ixos_slab_free(slab); return rc; }

    struct ixos_msg m;
    m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
    rc = ixos_ipc_recv(rs, 4ULL, &m);
    if (rc != 0LL) return rc;
    if (m.kind != IXOS_MSG_FROZEN || m.value == 0ULL) {
        if (m.kind == IXOS_MSG_OWNED && m.value) {
            (void)ixos_slab_free((void *)(uintptr_t)(m.value & ~0xFFFFULL));
        }
        return -5LL;
    }

    const uint64_t *c = (const uint64_t *)(uintptr_t)m.value;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    out->tag     = tag;
    out->raw_ptr = m.value;

    int dec = 0;
    if (tag == IXOS_DNS_RESOLVE_RESP_OK_A && scan == 3ULL) {
        out->ip4        = ixos_ixcc_untag_u64(c[1]);
        out->ttl        = ixos_ixcc_untag_u64(c[2]);
        out->from_cache = ixos_ixcc_untag_u64(c[3]);
        dec = 1;
    } else if (tag == IXOS_DNS_RESOLVE_RESP_OK_AAAA && scan == 6ULL) {
        for (int i = 0; i < 4; i++) out->ip6[i] = ixos_ixcc_untag_u64(c[1 + i]);
        out->ttl        = ixos_ixcc_untag_u64(c[5]);
        out->from_cache = ixos_ixcc_untag_u64(c[6]);
        dec = 1;
    } else if (tag == IXOS_DNS_RESOLVE_RESP_OK_STATS && scan == 4ULL) {
        out->hits           = ixos_ixcc_untag_u64(c[1]);
        out->misses         = ixos_ixcc_untag_u64(c[2]);
        out->entries        = ixos_ixcc_untag_u64(c[3]);
        out->rejected_loops = ixos_ixcc_untag_u64(c[4]);
        dec = 1;
    } else if ((tag == IXOS_DNS_RESOLVE_RESP_OK_UNIT || tag == IXOS_DNS_RESOLVE_RESP_ERR) &&
               scan == 1ULL) {
        out->code_or_err = ixos_ixcc_untag_u64(c[1]);
        dec = 1;
    }

    (void)ixos_drop_arena(m.handle);
    return dec ? 0LL : -5LL;
}

uint64_t stage2_dns_client_main(void *region_base, uint64_t dns_req_cid,
                                uint64_t dns_resp_cid, uint64_t done_cid) {
    (void)region_base;
    struct dns_cli_resp r;

    /* Query 1: ixos.local (A) -> miss (fromCache = 0), ip4 = 127.0.0.42. */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_A,
                     "ixos.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_A ||
        r.ip4 != ixos_net_ipv4(127, 0, 0, 42) || r.ttl != 60ULL || r.from_cache != 0ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 31ULL, 0ULL, NAT_WORD_TYPE);
        return 31ULL;
    }
    uint64_t slab1 = r.raw_ptr & ~0xFFFFULL;

    /* Query 2: ixos.local (A) -> PF_R zero-copy cache hit (fromCache = 1), SAME PF_R slab! */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_A,
                     "ixos.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_A ||
        r.ip4 != ixos_net_ipv4(127, 0, 0, 42) || r.ttl != 60ULL || r.from_cache != 1ULL ||
        (r.raw_ptr & ~0xFFFFULL) != slab1) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 32ULL, 0ULL, NAT_WORD_TYPE);
        return 32ULL;
    }
    uint64_t hit_ptr = r.raw_ptr;

    /* Query 2b: second hit -> exact same physical cell pointer too! */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_A,
                     "ixos.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_A || r.from_cache != 1ULL ||
        r.raw_ptr != hit_ptr) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 33ULL, 0ULL, NAT_WORD_TYPE);
        return 33ULL;
    }

    /* Query 3: v6.ixos.local (AAAA) -> miss (fromCache = 0), ip6 = ::1. */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_AAAA,
                     "v6.ixos.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_AAAA ||
        !ixos_net_is_ipv6_loopback(r.ip6) || r.ttl != 60ULL || r.from_cache != 0ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 34ULL, 0ULL, NAT_WORD_TYPE);
        return 34ULL;
    }

    /* Query 4: evil-loop.local (A) -> compression loop MUST fail closed with ERR(22)! */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_A,
                     "evil-loop.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_ERR || r.code_or_err != 22ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 35ULL, 0ULL, NAT_WORD_TYPE);
        return 35ULL;
    }

    /* Query 5: STATS -> hits=2, misses=3, entries=2, rejectedLoops=1. */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_STATS,
                     0, 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_STATS ||
        r.hits != 2ULL || r.misses != 3ULL || r.entries != 2ULL || r.rejected_loops != 1ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 36ULL, 0ULL, NAT_WORD_TYPE);
        return 36ULL;
    }

    /* Query 6: FLUSH & Query 7: QUIT(0). */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_FLUSH,
                     0, 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_UNIT) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 37ULL, 0ULL, NAT_WORD_TYPE);
        return 37ULL;
    }
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_QUIT,
                     0, 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_UNIT) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 38ULL, 0ULL, NAT_WORD_TYPE);
        return 38ULL;
    }

    s2_log("STAGE2A_DNS_RESOLVER_OK\n");
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 1ULL, 0ULL, NAT_WORD_TYPE);
    return 0ULL;
}

/* ==================== 4. Suite 3 Encrypted Tunnel & Remote Code Server SIP ==================== */

struct enc_srv_state {
    uint8_t frame_buf[4200];
    uint8_t pt_buf[4100];
    uint8_t reply_buf[4100];
    uint8_t saved_frame0[4200];
    uint64_t saved_frame0_len;
};

static int64_t enc_srv_send_frame(struct enc_srv_state *st, uint64_t rq, uint64_t rs,
                                  uint64_t sock_id, uint64_t seq,
                                  const uint8_t *pt, uint64_t pt_len, int tamper_tag) {
    s2_put_le64(st->frame_buf + 0, seq);
    s2_put_le32(st->frame_buf + 8, (uint32_t)pt_len);
    s2_aead_seal(SRV_SESSION_KEY_S2C, seq, st->frame_buf, S2_HDR_LEN,
                 pt, pt_len, st->frame_buf + S2_HDR_LEN,
                 st->frame_buf + S2_HDR_LEN + pt_len);
    if (tamper_tag) {
        st->frame_buf[S2_HDR_LEN + pt_len] ^= 0x01U;
    }
    uint64_t flen = S2_HDR_LEN + pt_len + S2_TAG_LEN;
    if (!tamper_tag && seq == 0ULL && st->saved_frame0_len == 0ULL) {
        s2_copy(st->saved_frame0, st->frame_buf, flen);
        st->saved_frame0_len = flen;
    }
    return net_rpc_send_all(rq, rs, sock_id, st->frame_buf, flen);
}

static int64_t enc_srv_recv_frame(struct enc_srv_state *st, uint64_t rq, uint64_t rs,
                                  uint64_t sock_id, uint64_t expected_seq,
                                  uint8_t *pt_out, uint64_t *out_len) {
    *out_len = 0ULL;
    int64_t rc = net_rpc_recv_exact(rq, rs, sock_id, st->frame_buf, S2_HDR_LEN, 1);
    if (rc != 0LL) return rc;
    uint64_t seq    = s2_le64(st->frame_buf + 0);
    uint64_t ct_len = (uint64_t)s2_le32(st->frame_buf + 8);
    if (ct_len > IXOS_NET_MAX_DATA) return -22LL;
    rc = net_rpc_recv_exact(rq, rs, sock_id, st->frame_buf + S2_HDR_LEN,
                            ct_len + S2_TAG_LEN, 0);
    if (rc != 0LL) return rc;
    if (seq != expected_seq) return -1LL;
    if (!s2_aead_open(SRV_SESSION_KEY_C2S, seq, st->frame_buf, S2_HDR_LEN,
                      st->frame_buf + S2_HDR_LEN, ct_len,
                      st->frame_buf + S2_HDR_LEN + ct_len, pt_out)) {
        return -13LL;
    }
    *out_len = ct_len;
    return 0LL;
}

static int enc_srv_handshake(struct enc_srv_state *st, uint64_t rq, uint64_t rs, uint64_t conn) {
    uint64_t hlen = 0ULL;
    if (enc_srv_recv_frame(st, rq, rs, conn, S2_HS_C2S_SEQ, st->pt_buf, &hlen) != 0LL) return 0;
    const char *pfx = "IXOS-NOISE-HELLO:";
    uint64_t plen = ixos_fs_cstrlen(pfx);
    if (hlen < plen || !s2_memeq(st->pt_buf, pfx, plen)) return 0;
    const char *ack = "IXOS-NOISE-ACK";
    if (enc_srv_send_frame(st, rq, rs, conn, S2_HS_S2C_SEQ,
                           (const uint8_t *)ack, ixos_fs_cstrlen(ack), 0) != 0LL) {
        return 0;
    }
    return 1;
}

static void enc_srv_handle_conn(struct enc_srv_state *st, uint64_t rq, uint64_t rs, uint64_t conn) {
    if (!enc_srv_handshake(st, rq, rs, conn)) return;

    uint64_t rx_seq = 0ULL;
    uint64_t tx_seq = 0ULL;
    for (;;) {
        uint64_t plen = 0ULL;
        int64_t rc = enc_srv_recv_frame(st, rq, rs, conn, rx_seq, st->pt_buf, &plen);
        if (rc != 0LL) break; /* EOF (1) or error */
        rx_seq++;

        if (plen == 11ULL && s2_memeq(st->pt_buf, "SEND_TAMPER", 11ULL)) {
            const char *bad = "SHOULD-NEVER-OPEN";
            /* Deliberately flip a Poly1305 tag bit and do NOT advance tx_seq! */
            if (enc_srv_send_frame(st, rq, rs, conn, tx_seq,
                                   (const uint8_t *)bad, ixos_fs_cstrlen(bad), 1) != 0LL) {
                break;
            }
        } else if (plen == 11ULL && s2_memeq(st->pt_buf, "SEND_REPLAY", 11ULL)) {
            /* Deliberately replay saved raw wire frame from seq=0 without advancing tx_seq! */
            if (st->saved_frame0_len == 0ULL ||
                net_rpc_send_all(rq, rs, conn, st->saved_frame0, st->saved_frame0_len) != 0LL) {
                break;
            }
        } else if (plen > 11ULL && s2_memeq(st->pt_buf, "GET_MODULE:", 11ULL)) {
            /* Stream real `.ixsip` from `--store-dir` over AEAD frames! */
            char fname[128];
            uint64_t fl = plen - 11ULL;
            if (fl >= sizeof(fname)) fl = sizeof(fname) - 1ULL;
            s2_copy(fname, st->pt_buf + 11, fl);
            fname[fl] = '\0';

            uint8_t *mod_slab = (uint8_t *)ixos_slab_alloc(4);
            if (!mod_slab) break;
            int64_t fsz = ixos_io(IXOS_IO_READ_STORE, (uint64_t)(uintptr_t)fname,
                                  mod_slab, IXOS_IXCC_SLAB_BYTES);
            uint64_t total = (fsz > 0LL) ? (uint64_t)fsz : 0ULL;

            uint8_t meta[8];
            s2_put_le64(meta, total);
            if (enc_srv_send_frame(st, rq, rs, conn, tx_seq++, meta, 8ULL, 0) == 0LL &&
                total > 0ULL) {
                uint64_t off = 0ULL;
                while (off < total) {
                    uint64_t chunk = total - off;
                    if (chunk > 3840ULL) chunk = 3840ULL;
                    if (enc_srv_send_frame(st, rq, rs, conn, tx_seq++,
                                           mod_slab + off, chunk, 0) != 0LL) {
                        break;
                    }
                    off += chunk;
                }
            }
            (void)ixos_slab_free(mod_slab);
            break;
        } else {
            const char *pfx = "ENC-ECHO:";
            uint64_t pfx_len = ixos_fs_cstrlen(pfx);
            if (pfx_len + plen > IXOS_NET_MAX_DATA) plen = IXOS_NET_MAX_DATA - pfx_len;
            s2_copy(st->reply_buf, pfx, pfx_len);
            if (plen > 0ULL) s2_copy(st->reply_buf + pfx_len, st->pt_buf, plen);
            if (enc_srv_send_frame(st, rq, rs, conn, tx_seq++,
                                   st->reply_buf, pfx_len + plen, 0) != 0LL) {
                break;
            }
        }
    }
}

uint64_t stage2_enc_server_main(void *region_base, uint64_t srv_req_cid,
                                uint64_t srv_resp_cid, uint64_t port_out_cid,
                                uint64_t done_cid) {
    (void)region_base;
    struct enc_srv_state *st = (struct enc_srv_state *)ixos_slab_alloc(4);
    if (!st) {
        (void)ixos_ipc_send(port_out_cid, IXOS_MSG_INLINE_WORD, 0ULL, 0ULL, NAT_WORD_TYPE);
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 40ULL, 0ULL, NAT_WORD_TYPE);
        return 40ULL;
    }
    s2_zero(st, sizeof(*st));

    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    if (net_rpc_tcp_listen(srv_req_cid, srv_resp_cid, IXOS_NET_IPV4_LOOPBACK, 0ULL, 8ULL,
                           &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET || r.port == 0ULL) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)ixos_slab_free(st);
        (void)ixos_ipc_send(port_out_cid, IXOS_MSG_INLINE_WORD, 0ULL, 0ULL, NAT_WORD_TYPE);
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 41ULL, 0ULL, NAT_WORD_TYPE);
        return 41ULL;
    }
    uint64_t listen_id = r.sock_id;
    uint64_t port      = r.port;
    (void)ixos_drop_arena(aid);

    (void)ixos_ipc_send(port_out_cid, IXOS_MSG_INLINE_WORD, port, 0ULL, NAT_WORD_TYPE);

    /* Serve 3 encrypted connections: (1) Echo+Tamper+Replay, (2) Bad-hash fetch, (3) Valid fetch. */
    for (int c = 0; c < 3; c++) {
        uint64_t conn_id = 0ULL;
        if (net_rpc_tcp_accept_wait(srv_req_cid, srv_resp_cid, listen_id, &conn_id) != 0LL) {
            break;
        }
        enc_srv_handle_conn(st, srv_req_cid, srv_resp_cid, conn_id);
        (void)net_rpc_close(srv_req_cid, srv_resp_cid, conn_id);
    }

    (void)net_rpc_close(srv_req_cid, srv_resp_cid, listen_id);
    (void)ixos_slab_free(st);
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 1ULL, 0ULL, NAT_WORD_TYPE);
    return 0ULL;
}

/* ==================== 5. Suite 3 Zero-NetCap, Zero-Key TLS Client SIP ==================== */

struct tls_cli_resp {
    uint64_t tag;
    uint64_t v0, v1, v2, v3, v4;
    uint64_t data_len;
};

static int64_t tls_cli_call_slab(uint64_t rq, uint64_t rs, void *req_slab,
                                 struct tls_cli_resp *out, uint8_t *data_dst, uint64_t data_cap) {
    s2_zero(out, sizeof(*out));
    int64_t rc = ixos_ipc_send(rq, IXOS_MSG_OWNED, (uint64_t)(uintptr_t)req_slab,
                               IXOS_IXCC_ROOT_OFFSET, IXOS_TLS_PROXY_REQ_TYPE);
    if (rc != 0LL) { (void)ixos_slab_free(req_slab); return rc; }

    struct ixos_msg m;
    m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
    rc = ixos_ipc_recv(rs, 4ULL, &m);
    if (rc != 0LL) return rc;
    if (m.kind != IXOS_MSG_FROZEN || m.value == 0ULL) {
        if (m.kind == IXOS_MSG_OWNED && m.value) {
            (void)ixos_slab_free((void *)(uintptr_t)(m.value & ~0xFFFFULL));
        }
        return -5LL;
    }

    const uint64_t *c = (const uint64_t *)(uintptr_t)m.value;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    out->tag = tag;

    int dec = 0;
    if ((tag == IXOS_TLS_PROXY_RESP_OK_CONN || tag == IXOS_TLS_PROXY_RESP_OK_SENT ||
         tag == IXOS_TLS_PROXY_RESP_OK_UNIT || tag == IXOS_TLS_PROXY_RESP_ERR) && scan == 1ULL) {
        out->v0 = ixos_ixcc_untag_u64(c[1]);
        dec = 1;
    } else if (tag == IXOS_TLS_PROXY_RESP_OK_BYTES && scan == 2ULL) {
        struct ixos_ixcc_bytes_ref br;
        if (ixos_ixcc_read_bytes_ref(c[2], &br)) {
            out->v0 = ixos_ixcc_untag_u64(c[1]);
            uint64_t n = br.len;
            if (n > data_cap) n = data_cap;
            if (n > 0ULL && data_dst) ixos_ixcc_bytes_copy_out(&br, data_dst, n);
            out->data_len = n;
            dec = 1;
        }
    } else if (tag == IXOS_TLS_PROXY_RESP_OK_MODULE && scan == 2ULL) {
        out->v0 = ixos_ixcc_untag_u64(c[1]);
        out->v1 = ixos_ixcc_untag_u64(c[2]);
        dec = 1;
    } else if (tag == IXOS_TLS_PROXY_RESP_OK_STATS && scan == 5ULL) {
        out->v0 = ixos_ixcc_untag_u64(c[1]);
        out->v1 = ixos_ixcc_untag_u64(c[2]);
        out->v2 = ixos_ixcc_untag_u64(c[3]);
        out->v3 = ixos_ixcc_untag_u64(c[4]);
        out->v4 = ixos_ixcc_untag_u64(c[5]);
        dec = 1;
    }

    (void)ixos_drop_arena(m.handle);
    return dec ? 0LL : -5LL;
}

static int64_t tls_rpc_connect(uint64_t rq, uint64_t rs, uint64_t ip4, uint64_t port,
                               const char *peer, struct tls_cli_resp *out) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_REQ_CONNECT, 3);
    uint64_t  s = ixos_ixcc_alloc_cstr(&b, peer);
    if (!r || !s) { (void)ixos_slab_free(slab); return -22LL; }
    r[1] = ixos_ixcc_tag_u64(ip4);
    r[2] = ixos_ixcc_tag_u64(port);
    r[3] = s;
    ixos_ixcc_builder_commit(&b);
    return tls_cli_call_slab(rq, rs, slab, out, 0, 0ULL);
}

static int64_t tls_rpc_send(uint64_t rq, uint64_t rs, uint64_t conn_id,
                            const char *msg, struct tls_cli_resp *out) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *r  = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_REQ_SEND, 2);
    uint64_t  bs = ixos_ixcc_alloc_bytes(&b, msg, ixos_fs_cstrlen(msg));
    if (!r || !bs) { (void)ixos_slab_free(slab); return -22LL; }
    r[1] = ixos_ixcc_tag_u64(conn_id);
    r[2] = bs;
    ixos_ixcc_builder_commit(&b);
    return tls_cli_call_slab(rq, rs, slab, out, 0, 0ULL);
}

static int64_t tls_rpc_recv(uint64_t rq, uint64_t rs, uint64_t conn_id, uint64_t max_len,
                            struct tls_cli_resp *out, uint8_t *dst, uint64_t cap) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_REQ_RECV, 2);
    if (!r) { (void)ixos_slab_free(slab); return -22LL; }
    r[1] = ixos_ixcc_tag_u64(conn_id);
    r[2] = ixos_ixcc_tag_u64(max_len);
    ixos_ixcc_builder_commit(&b);
    return tls_cli_call_slab(rq, rs, slab, out, dst, cap);
}

static int64_t tls_rpc_fetch_module(uint64_t rq, uint64_t rs, uint64_t ip4, uint64_t port,
                                    const char *path, const uint8_t hash32[32],
                                    struct tls_cli_resp *out) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *r  = ixos_ixcc_alloc_ctor(&b, IXOS_TLS_PROXY_REQ_FETCH_MODULE, 4);
    uint64_t  ps = ixos_ixcc_alloc_cstr(&b, path);
    uint64_t  hs = ixos_ixcc_alloc_bytes(&b, hash32, 32ULL);
    if (!r || !ps || !hs) { (void)ixos_slab_free(slab); return -22LL; }
    r[1] = ixos_ixcc_tag_u64(ip4);
    r[2] = ixos_ixcc_tag_u64(port);
    r[3] = ps;
    r[4] = hs;
    ixos_ixcc_builder_commit(&b);
    return tls_cli_call_slab(rq, rs, slab, out, 0, 0ULL);
}

static int64_t tls_rpc_u64(uint64_t rq, uint64_t rs, uint64_t op, uint64_t val,
                           struct tls_cli_resp *out) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, (uint16_t)op, 1);
    if (!r) { (void)ixos_slab_free(slab); return -22LL; }
    r[1] = ixos_ixcc_tag_u64(val);
    ixos_ixcc_builder_commit(&b);
    return tls_cli_call_slab(rq, rs, slab, out, 0, 0ULL);
}

uint64_t stage2_tls_client_main(void *region_base, uint64_t tls_req_cid, uint64_t tls_resp_cid,
                                uint64_t server_port, uint64_t account, uint64_t done_cid) {
    (void)region_base;
    (void)account;
    struct tls_cli_resp r;
    uint8_t buf[128];
    uint8_t good_hash[32] = {0}, bad_hash[32] = {0};

    /* 1. Read pinned 32-byte expected BLAKE3 digest `hello_remote.b3` from store.
     * Note: this unprivileged client holds ZERO NetCap, ZERO crypto keys, and ZERO SipCap! */
    if (ixos_io(IXOS_IO_READ_STORE, (uint64_t)(uintptr_t)"hello_remote.b3",
                good_hash, 32ULL) != 32LL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 51ULL, 0ULL, NAT_WORD_TYPE);
        return 51ULL;
    }
    s2_copy(bad_hash, good_hash, 32ULL);
    bad_hash[0] ^= 0xFFU;

    /* 2. Encrypted tunnel CONNECT + echo roundtrip. */
    if (tls_rpc_connect(tls_req_cid, tls_resp_cid, IXOS_NET_IPV4_LOOPBACK, server_port,
                        "ixos-enc-peer", &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_CONN) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 52ULL, 0ULL, NAT_WORD_TYPE);
        return 52ULL;
    }
    uint64_t cid = r.v0;

    if (tls_rpc_send(tls_req_cid, tls_resp_cid, cid, "secret-ixos-msg", &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_SENT || r.v0 != 15ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 53ULL, 0ULL, NAT_WORD_TYPE);
        return 53ULL;
    }
    const char *want_echo = "ENC-ECHO:secret-ixos-msg";
    uint64_t want_len = ixos_fs_cstrlen(want_echo);
    if (tls_rpc_recv(tls_req_cid, tls_resp_cid, cid, sizeof(buf), &r, buf, sizeof(buf)) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_BYTES || r.v0 != 0ULL ||
        r.data_len != want_len || !s2_memeq(buf, want_echo, want_len)) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 54ULL, 0ULL, NAT_WORD_TYPE);
        return 54ULL;
    }

    /* 3. Adversarial Tag-Tamper Attack -> MUST fail closed with ERR(13, EACCES)! */
    if (tls_rpc_send(tls_req_cid, tls_resp_cid, cid, "SEND_TAMPER", &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_SENT) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 55ULL, 0ULL, NAT_WORD_TYPE);
        return 55ULL;
    }
    if (tls_rpc_recv(tls_req_cid, tls_resp_cid, cid, sizeof(buf), &r, buf, sizeof(buf)) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_ERR || r.v0 != 13ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 56ULL, 0ULL, NAT_WORD_TYPE);
        return 56ULL;
    }

    /* 4. Adversarial Nonce-0 Replay Attack -> MUST fail closed with ERR(1, EPERM)! */
    if (tls_rpc_send(tls_req_cid, tls_resp_cid, cid, "SEND_REPLAY", &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_SENT) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 57ULL, 0ULL, NAT_WORD_TYPE);
        return 57ULL;
    }
    if (tls_rpc_recv(tls_req_cid, tls_resp_cid, cid, sizeof(buf), &r, buf, sizeof(buf)) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_ERR || r.v0 != 1ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 58ULL, 0ULL, NAT_WORD_TYPE);
        return 58ULL;
    }

    /* 5. Post-attack session integrity check & CLOSE. */
    if (tls_rpc_send(tls_req_cid, tls_resp_cid, cid, "post-attack-ok", &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_SENT) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 59ULL, 0ULL, NAT_WORD_TYPE);
        return 59ULL;
    }
    const char *want_post = "ENC-ECHO:post-attack-ok";
    uint64_t post_len = ixos_fs_cstrlen(want_post);
    if (tls_rpc_recv(tls_req_cid, tls_resp_cid, cid, sizeof(buf), &r, buf, sizeof(buf)) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_BYTES || r.data_len != post_len ||
        !s2_memeq(buf, want_post, post_len)) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 60ULL, 0ULL, NAT_WORD_TYPE);
        return 60ULL;
    }
    if (tls_rpc_u64(tls_req_cid, tls_resp_cid, IXOS_TLS_PROXY_REQ_CLOSE, cid, &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_UNIT) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 61ULL, 0ULL, NAT_WORD_TYPE);
        return 61ULL;
    }

    /* 6. Adversarial wrong-hash FETCH_MODULE -> MUST reject BEFORE touching Monitor! */
    if (tls_rpc_fetch_module(tls_req_cid, tls_resp_cid, IXOS_NET_IPV4_LOOPBACK, server_port,
                             "hello_remote.ixsip", bad_hash, &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_ERR || r.v0 != 13ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 62ULL, 0ULL, NAT_WORD_TYPE);
        return 62ULL;
    }

    /* 7. Valid BLAKE3 FETCH_MODULE -> decrypt, verify exact BLAKE3, admit via ixos_load_code! */
    if (tls_rpc_fetch_module(tls_req_cid, tls_resp_cid, IXOS_NET_IPV4_LOOPBACK, server_port,
                             "hello_remote.ixsip", good_hash, &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_MODULE || r.v1 == 0ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 64ULL, 0ULL, NAT_WORD_TYPE);
        return 64ULL;
    }

    /* 8. Verify proxy STATS & cleanly QUIT proxy! */
    if (tls_rpc_u64(tls_req_cid, tls_resp_cid, IXOS_TLS_PROXY_REQ_STATS, 0ULL, &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_STATS ||
        r.v0 != 0ULL || r.v1 != 6ULL || r.v2 < 6ULL || r.v3 != 1ULL || r.v4 != 1ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 69ULL, 0ULL, NAT_WORD_TYPE);
        return 69ULL;
    }
    if (tls_rpc_u64(tls_req_cid, tls_resp_cid, IXOS_TLS_PROXY_REQ_QUIT, 0ULL, &r) != 0LL ||
        r.tag != IXOS_TLS_PROXY_RESP_OK_UNIT) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 70ULL, 0ULL, NAT_WORD_TYPE);
        return 70ULL;
    }

    s2_log("STAGE2B_TLS_CLIENT_OK\n");
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 1ULL, 0ULL, NAT_WORD_TYPE);
    return 0ULL;
}

/* ==================== 6. Root Stage 2A + 2B Orchestrator SIP ==================== */

static int wait_word_ok(uint64_t cid, uint64_t expected) {
    struct ixos_msg m;
    m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
    if (ixos_ipc_recv(cid, 4ULL, &m) != 0LL) return 0;
    return (m.kind == IXOS_MSG_INLINE_WORD && m.value == expected) ? 1 : 0;
}

static uint64_t run_suite1(uint64_t net_req, uint64_t net_resp, uint64_t account) {
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;

    /* 1. GET_INFO -> verify IXOS_NET_CAP_LOOPBACK_DUAL (23 = IPv4 + IPv6 loopback). */
    if (net_rpc_get_info(net_req, net_resp, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_INFO ||
        r.backend_kind != IXOS_NET_BACKEND_LINUX_SOCK ||
        r.allow_mask != IXOS_NET_CAP_LOOPBACK_DUAL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 101ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 2. IPv6 ::1 TCP Echo + 10,000B multi-chunk stream (4093 + 4093 + 1814). */
    if (net_rpc_tcp6_listen(net_req, net_resp, IPV6_LOOPBACK, 0ULL, 8ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET6 ||
        !ixos_net_is_ipv6_loopback(r.ip6) || r.port == 0ULL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 102ULL;
    }
    uint64_t listen6 = r.sock_id;
    uint64_t port6   = r.port;
    (void)ixos_drop_arena(aid);

    if (net_rpc_mint_cap(net_req, net_resp,
                         IXOS_NET_CAP_TCP_CONNECT | IXOS_NET_CAP_IPV6,
                         port6, port6, 2ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        if (aid) (void)ixos_drop_arena(aid);
        return 103ULL;
    }
    uint64_t w_req = r.sub_req_cid, w_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    int64_t w_done = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1ULL);
    if (w_done < 0LL) return 104ULL;

    struct ixos_spawn_arg sa[4];
    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[0].arg0 = w_req; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    s2_copy_digest(sa[0].type_addr, IXOS_NET_REQ_TYPE);
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = w_resp; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    s2_copy_digest(sa[1].type_addr, IXOS_NET_RESP_TYPE);
    sa[2].kind = IXOS_SPAWN_ARG_WORD; sa[2].arg0 = port6; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    s2_copy_digest(sa[2].type_addr, NAT_WORD_TYPE);
    sa[3].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[3].arg0 = (uint64_t)w_done; sa[3].offset = 0ULL; sa[3].cls = 0ULL;
    s2_copy_digest(sa[3].type_addr, NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, S2_S1_WORKER_ADDR, sa, 4ULL) < 0LL) return 105ULL;

    uint64_t conn6 = 0ULL;
    if (net_rpc_tcp_accept_wait(net_req, net_resp, listen6, &conn6) != 0LL) return 106ULL;

    uint8_t *rx_buf = (uint8_t *)ixos_slab_alloc(4);
    if (!rx_buf) return 107ULL;
    if (net_rpc_recv_exact(net_req, net_resp, conn6, rx_buf, S2_STREAM_BYTES, 0) != 0LL) {
        (void)ixos_slab_free(rx_buf);
        return 108ULL;
    }
    uint64_t got_sum = 0ULL, want_sum = 0ULL;
    int match = 1;
    for (uint64_t i = 0ULL; i < S2_STREAM_BYTES; i++) {
        uint8_t w = s2_pattern_byte(i);
        if (rx_buf[i] != w) match = 0;
        got_sum  += (uint64_t)rx_buf[i];
        want_sum += (uint64_t)w;
    }
    (void)ixos_slab_free(rx_buf);
    if (!match || got_sum != want_sum) return 109ULL;

    if (net_rpc_send_all(net_req, net_resp, conn6, (const uint8_t *)"V6-10K-OK", 9ULL) != 0LL) {
        return 110ULL;
    }
    if (!wait_word_ok((uint64_t)w_done, 1ULL)) return 111ULL;
    (void)net_rpc_close(net_req, net_resp, conn6);
    (void)net_rpc_close(net_req, net_resp, listen6);

    /* 3. IPv6 ::1 UDP Ping/Pong. */
    if (net_rpc_udp6_bind(net_req, net_resp, IPV6_LOOPBACK, 0ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET6 || r.port == 0ULL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 112ULL;
    }
    uint64_t u6a = r.sock_id, p6a = r.port;
    (void)ixos_drop_arena(aid);

    if (net_rpc_udp6_bind(net_req, net_resp, IPV6_LOOPBACK, 0ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET6 || r.port == 0ULL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 113ULL;
    }
    uint64_t u6b = r.sock_id, p6b = r.port;
    (void)ixos_drop_arena(aid);

    const char *v6ping = "ixos-udp6-ping";
    const char *v6pong = "ixos-udp6-pong";
    uint64_t v6plen = ixos_fs_cstrlen(v6ping);
    if (net_rpc_udp6_sendto(net_req, net_resp, u6a, IPV6_LOOPBACK, p6b,
                            v6ping, v6plen, &r, &aid) != 0LL ||
        r.status != 0LL || r.written != v6plen) {
        if (aid) (void)ixos_drop_arena(aid);
        return 114ULL;
    }
    (void)ixos_drop_arena(aid);

    uint8_t dgram[64];
    uint64_t dlen = 0ULL, sip6[4] = {0, 0, 0, 0}, sport = 0ULL;
    if (net_rpc_udp6_recvfrom_wait(net_req, net_resp, u6b, dgram, sizeof(dgram),
                                   &dlen, sip6, &sport) != 0LL ||
        !ixos_net_is_ipv6_loopback(sip6) || sport != p6a ||
        dlen != v6plen || !s2_memeq(dgram, v6ping, v6plen)) {
        return 115ULL;
    }

    if (net_rpc_udp6_sendto(net_req, net_resp, u6b, IPV6_LOOPBACK, p6a,
                            v6pong, v6plen, &r, &aid) != 0LL ||
        r.status != 0LL || r.written != v6plen) {
        if (aid) (void)ixos_drop_arena(aid);
        return 116ULL;
    }
    (void)ixos_drop_arena(aid);

    if (net_rpc_udp6_recvfrom_wait(net_req, net_resp, u6a, dgram, sizeof(dgram),
                                   &dlen, sip6, &sport) != 0LL ||
        !ixos_net_is_ipv6_loopback(sip6) || sport != p6b ||
        dlen != v6plen || !s2_memeq(dgram, v6pong, v6plen)) {
        return 117ULL;
    }
    (void)net_rpc_close(net_req, net_resp, u6a);
    (void)net_rpc_close(net_req, net_resp, u6b);

    /* 4. Adversarial IPv6 confinement rejections: ::ffff:127.0.0.1, 2001:db8::1, & no-IPv6 subcap. */
    if (net_rpc_tcp6_connect(net_req, net_resp, IPV6_V4MAPPED, 80ULL, &r, &aid) != 0LL ||
        r.tag != IXOS_NET_RESP_ERR || r.status != -13LL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 118ULL;
    }
    (void)ixos_drop_arena(aid);

    if (net_rpc_tcp6_connect(net_req, net_resp, IPV6_EXTERNAL, 80ULL, &r, &aid) != 0LL ||
        r.tag != IXOS_NET_RESP_ERR || r.status != -13LL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 119ULL;
    }
    (void)ixos_drop_arena(aid);

    if (net_rpc_mint_cap(net_req, net_resp, IXOS_NET_CAP_LOOPBACK_ALL,
                         1ULL, 65535ULL, 2ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        if (aid) (void)ixos_drop_arena(aid);
        return 120ULL;
    }
    uint64_t v4_req = r.sub_req_cid, v4_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    if (net_rpc_tcp6_listen(v4_req, v4_resp, IPV6_LOOPBACK, 0ULL, 4ULL, &r, &aid) != 0LL ||
        r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 121ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 5. Per-NetCap Byte-Rate Window Quota (64B/sec): 40B succeeds, second 40B -> ERR(13)! */
    if (net_rpc_udp_bind(net_req, net_resp, IXOS_NET_IPV4_LOOPBACK, 0ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET) {
        if (aid) (void)ixos_drop_arena(aid);
        return 122ULL;
    }
    uint64_t rl_rx = r.sock_id, rl_port = r.port;
    (void)ixos_drop_arena(aid);

    if (net_rpc_mint_cap(net_req, net_resp, IXOS_NET_CAP_UDP,
                         1ULL, 65535ULL, (64ULL << 16) | 2ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        if (aid) (void)ixos_drop_arena(aid);
        return 123ULL;
    }
    uint64_t rl_req = r.sub_req_cid, rl_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    /* Rate-limit amplification attempt (128B > 64B) MUST fail closed with ERR(1)! */
    if (net_rpc_mint_cap(rl_req, rl_resp, IXOS_NET_CAP_UDP,
                         1ULL, 65535ULL, (128ULL << 16) | 1ULL, &r, &aid) != 0LL ||
        r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 124ULL;
    }
    (void)ixos_drop_arena(aid);

    if (net_rpc_udp_bind(rl_req, rl_resp, IXOS_NET_IPV4_LOOPBACK, 0ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET) {
        if (aid) (void)ixos_drop_arena(aid);
        return 125ULL;
    }
    uint64_t rl_tx = r.sock_id;
    (void)ixos_drop_arena(aid);

    uint8_t burst[40];
    for (int i = 0; i < 40; i++) burst[i] = (uint8_t)('A' + (i % 26));

    /* First 40B send within 64B quota -> OK_SENT(40). */
    if (net_rpc_udp_sendto(rl_req, rl_resp, rl_tx, IXOS_NET_IPV4_LOOPBACK, rl_port,
                           burst, 40ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.written != 40ULL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 126ULL;
    }
    (void)ixos_drop_arena(aid);

    /* Second 40B send (total 80B > 64B within 1s) -> MUST reject with ERR(13, EACCES)! */
    if (net_rpc_udp_sendto(rl_req, rl_resp, rl_tx, IXOS_NET_IPV4_LOOPBACK, rl_port,
                           burst, 40ULL, &r, &aid) != 0LL ||
        r.tag != IXOS_NET_RESP_ERR || r.status != -13LL) {
        if (aid) (void)ixos_drop_arena(aid);
        return 127ULL;
    }
    (void)ixos_drop_arena(aid);

    (void)net_rpc_close(rl_req, rl_resp, rl_tx);
    (void)net_rpc_close(net_req, net_resp, rl_rx);

    s2_log("STAGE2A_IPV6_DMA_QUOTA_OK\n");
    return 0ULL;
}

static uint64_t run_suite2(uint64_t net_req, uint64_t net_resp, uint64_t account) {
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;

    /* 1. Mint UDP-only NetCap for mock upstream DNS server SIP & spawn it. */
    if (net_rpc_mint_cap(net_req, net_resp, IXOS_NET_CAP_UDP,
                         1ULL, 65535ULL, 1ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        if (aid) (void)ixos_drop_arena(aid);
        return 201ULL;
    }
    uint64_t ms_req = r.sub_req_cid, ms_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    int64_t port_ch = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1ULL);
    int64_t srv_done = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1ULL);
    if (port_ch < 0LL || srv_done < 0LL) return 202ULL;

    struct ixos_spawn_arg sa[5];
    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[0].arg0 = ms_req; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    s2_copy_digest(sa[0].type_addr, IXOS_NET_REQ_TYPE);
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = ms_resp; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    s2_copy_digest(sa[1].type_addr, IXOS_NET_RESP_TYPE);
    sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = (uint64_t)port_ch; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    s2_copy_digest(sa[2].type_addr, NAT_WORD_TYPE);
    sa[3].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[3].arg0 = (uint64_t)srv_done; sa[3].offset = 0ULL; sa[3].cls = 0ULL;
    s2_copy_digest(sa[3].type_addr, NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, S2_MOCK_DNS_ADDR, sa, 4ULL) < 0LL) return 203ULL;

    struct ixos_msg pm;
    pm.kind = 0ULL; pm.value = 0ULL; pm.handle = 0ULL;
    if (ixos_ipc_recv((uint64_t)port_ch, 4ULL, &pm) != 0LL ||
        pm.kind != IXOS_MSG_INLINE_WORD || pm.value == 0ULL) {
        return 204ULL;
    }
    uint64_t upstream_port = pm.value;

    /* 2. Mint UDP-only NetCap for `dns_resolver_sip` & open typed `DnsResolve` channel pair. */
    if (net_rpc_mint_cap(net_req, net_resp, IXOS_NET_CAP_UDP,
                         1ULL, 65535ULL, 1ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        if (aid) (void)ixos_drop_arena(aid);
        return 205ULL;
    }
    uint64_t dr_net_req = r.sub_req_cid, dr_net_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    int64_t dns_req  = ixos_open_chan(IXOS_SELF_SIP, IXOS_DNS_RESOLVE_REQ_TYPE, 4ULL);
    int64_t dns_resp = ixos_open_chan(IXOS_SELF_SIP, IXOS_DNS_RESOLVE_RESP_TYPE, 4ULL);
    if (dns_req < 0LL || dns_resp < 0LL) return 206ULL;

    sa[0].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[0].arg0 = (uint64_t)dns_req; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    s2_copy_digest(sa[0].type_addr, IXOS_DNS_RESOLVE_REQ_TYPE);
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[1].arg0 = (uint64_t)dns_resp; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    s2_copy_digest(sa[1].type_addr, IXOS_DNS_RESOLVE_RESP_TYPE);
    sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = dr_net_req; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    s2_copy_digest(sa[2].type_addr, IXOS_NET_REQ_TYPE);
    sa[3].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[3].arg0 = dr_net_resp; sa[3].offset = 0ULL; sa[3].cls = 0ULL;
    s2_copy_digest(sa[3].type_addr, IXOS_NET_RESP_TYPE);
    sa[4].kind = IXOS_SPAWN_ARG_WORD; sa[4].arg0 = upstream_port; sa[4].offset = 0ULL; sa[4].cls = 0ULL;
    s2_copy_digest(sa[4].type_addr, NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, DNS_RESOLVER_ADDR, sa, 5ULL) < 0LL) return 207ULL;

    /* 3. Spawn ZERO-NetCap DNS client SIP holding ONLY `(dns_req, dns_resp)`! */
    int64_t cli_done = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1ULL);
    if (cli_done < 0LL) return 208ULL;

    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[0].arg0 = (uint64_t)dns_req; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    s2_copy_digest(sa[0].type_addr, IXOS_DNS_RESOLVE_REQ_TYPE);
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = (uint64_t)dns_resp; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    s2_copy_digest(sa[1].type_addr, IXOS_DNS_RESOLVE_RESP_TYPE);
    sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = (uint64_t)cli_done; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    s2_copy_digest(sa[2].type_addr, NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, S2_DNS_CLIENT_ADDR, sa, 3ULL) < 0LL) return 209ULL;

    if (!wait_word_ok((uint64_t)cli_done, 1ULL)) return 210ULL;

    /* 4. Stop mock DNS server cleanly via a 4-byte "STOP" loopback datagram. */
    if (net_rpc_udp_bind(net_req, net_resp, IXOS_NET_IPV4_LOOPBACK, 0ULL, &r, &aid) == 0LL &&
        r.status == 0LL) {
        uint64_t tmp_u = r.sock_id;
        (void)ixos_drop_arena(aid);
        aid = 0ULL;
        if (net_rpc_udp_sendto(net_req, net_resp, tmp_u, IXOS_NET_IPV4_LOOPBACK, upstream_port,
                               "STOP", 4ULL, &r, &aid) == 0LL) {
            (void)ixos_drop_arena(aid);
        }
        (void)net_rpc_close(net_req, net_resp, tmp_u);
    } else if (aid) {
        (void)ixos_drop_arena(aid);
    }

    if (!wait_word_ok((uint64_t)srv_done, 1ULL)) return 211ULL;
    return 0ULL;
}

uint64_t stage2_orchestrator_main(void *region_base, uint64_t net_req_cid,
                                  uint64_t net_resp_cid, uint64_t account) {
    (void)region_base;

    uint64_t rc = run_suite1(net_req_cid, net_resp_cid, account);
    if (rc != 0ULL) {
        (void)net_rpc_quit(net_req_cid, net_resp_cid, rc);
        return rc;
    }

    rc = run_suite2(net_req_cid, net_resp_cid, account);
    if (rc != 0ULL) {
        (void)net_rpc_quit(net_req_cid, net_resp_cid, rc);
        return rc;
    }

    if (net_rpc_quit(net_req_cid, net_resp_cid, 0ULL) != 0LL) return 400ULL;
    s2_log("STAGE2A_ORCHESTRATOR_OK\n");
    return 0ULL;
}

/* ==================== 7. Stage 2C Pure-Ix DNS Resolver Client & Orchestrator ==================== */

static void s2_u64_to_dec(uint64_t v, char *dst, uint64_t cap) {
    if (cap == 0ULL) return;
    if (v == 0ULL) {
        if (cap >= 2ULL) { dst[0] = '0'; dst[1] = '\0'; } else { dst[0] = '\0'; }
        return;
    }
    char rev[24];
    uint64_t n = 0ULL;
    while (v > 0ULL && n < 23ULL) {
        rev[n++] = (char)('0' + (v % 10ULL));
        v /= 10ULL;
    }
    uint64_t out = 0ULL;
    while (n > 0ULL && out + 1ULL < cap) {
        dst[out++] = rev[--n];
    }
    dst[out] = '\0';
}

static int64_t s2_freeze_stream_cfg_file(const char *path) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1 /* immortal PF_R */);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, 0U /* StreamConfig.file */, 1U);
    uint64_t  s = ixos_ixcc_alloc_cstr(&b, path);
    if (!r || !s) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    r[1] = s;
    ixos_ixcc_builder_commit(&b);
    int64_t aid = ixos_freeze_arena(slab, IXOS_STREAM_CONFIG_TYPE);
    if (aid < 0LL) (void)ixos_slab_free(slab);
    return aid;
}

/* Zero-NetCap client holding ONLY DnsCap to the 100% pure-Ix `ix_dns_resolver.ixsip`. */
uint64_t stage2c_dns_client_main(void *region_base, uint64_t dns_req_cid,
                                 uint64_t dns_resp_cid, uint64_t done_cid) {
    (void)region_base;
    struct dns_cli_resp r;

    /* 1. Cold A lookup: ixos.local -> 127.0.0.42, ttl=60, fromCache=0. */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_A,
                     "ixos.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_A ||
        r.ip4 != ixos_net_ipv4(127, 0, 0, 42) || r.ttl != 60ULL || r.from_cache != 0ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 301ULL, 0ULL, NAT_WORD_TYPE);
        return 301ULL;
    }

    /* 2. Warm A cache hit: ixos.local -> 127.0.0.42, ttl=60, fromCache=1. */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_A,
                     "ixos.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_A ||
        r.ip4 != ixos_net_ipv4(127, 0, 0, 42) || r.ttl != 60ULL || r.from_cache != 1ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 302ULL, 0ULL, NAT_WORD_TYPE);
        return 302ULL;
    }

    /* 3. Cold AAAA lookup: v6.ixos.local -> ::1, ttl=60, fromCache=0. */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_AAAA,
                     "v6.ixos.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_AAAA ||
        !ixos_net_is_ipv6_loopback(r.ip6) || r.ttl != 60ULL || r.from_cache != 0ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 303ULL, 0ULL, NAT_WORD_TYPE);
        return 303ULL;
    }

    /* 4. Warm AAAA cache hit: v6.ixos.local -> ::1, ttl=60, fromCache=1. */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_AAAA,
                     "v6.ixos.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_AAAA ||
        !ixos_net_is_ipv6_loopback(r.ip6) || r.ttl != 60ULL || r.from_cache != 1ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 304ULL, 0ULL, NAT_WORD_TYPE);
        return 304ULL;
    }

    /* 5. Adversarial RFC 1035 compression-loop packet -> fail-closed ERR(22)! */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_RESOLVE_A,
                     "evil-loop.local", 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_ERR || r.code_or_err != 22ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 305ULL, 0ULL, NAT_WORD_TYPE);
        return 305ULL;
    }

    /* 6. STATS -> hits=2, misses=3, entries=2, rejectedLoops=1. */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_STATS,
                     0, 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_STATS ||
        r.hits != 2ULL || r.misses != 3ULL || r.entries != 2ULL || r.rejected_loops != 1ULL) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 306ULL, 0ULL, NAT_WORD_TYPE);
        return 306ULL;
    }

    /* 7. FLUSH & QUIT(0) -> triggers pure-Ix `actor-log tag=760 v0=2 v1=3`. */
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_FLUSH,
                     0, 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_UNIT) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 307ULL, 0ULL, NAT_WORD_TYPE);
        return 307ULL;
    }
    if (dns_cli_call(dns_req_cid, dns_resp_cid, IXOS_DNS_RESOLVE_REQ_QUIT,
                     0, 0ULL, &r) != 0LL ||
        r.tag != IXOS_DNS_RESOLVE_RESP_OK_UNIT) {
        (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 308ULL, 0ULL, NAT_WORD_TYPE);
        return 308ULL;
    }

    s2_log("STAGE2C_PURE_DNS_CLIENT_OK\n");
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 1ULL, 0ULL, NAT_WORD_TYPE);
    return 0ULL;
}

/* Orchestrates Suite A against 100% pure-Ix `IxDnsServiceMod.ixDnsResolverStep` (`ix_dns_resolver.ixsip`). */
uint64_t stage2c_dns_orch_main(void *region_base, uint64_t net_req,
                               uint64_t net_resp, uint64_t account) {
    (void)region_base;
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;

    if (net_rpc_mint_cap(net_req, net_resp, IXOS_NET_CAP_UDP,
                         1ULL, 65535ULL, 1ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)net_rpc_quit(net_req, net_resp, 311ULL);
        return 311ULL;
    }
    uint64_t ms_req = r.sub_req_cid, ms_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    int64_t port_ch  = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1ULL);
    int64_t srv_done = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1ULL);
    if (port_ch < 0LL || srv_done < 0LL) {
        (void)net_rpc_quit(net_req, net_resp, 312ULL);
        return 312ULL;
    }

    struct ixos_spawn_arg sa[5];
    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[0].arg0 = ms_req; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    s2_copy_digest(sa[0].type_addr, IXOS_NET_REQ_TYPE);
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = ms_resp; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    s2_copy_digest(sa[1].type_addr, IXOS_NET_RESP_TYPE);
    sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = (uint64_t)port_ch; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    s2_copy_digest(sa[2].type_addr, NAT_WORD_TYPE);
    sa[3].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[3].arg0 = (uint64_t)srv_done; sa[3].offset = 0ULL; sa[3].cls = 0ULL;
    s2_copy_digest(sa[3].type_addr, NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, S2_MOCK_DNS_ADDR, sa, 4ULL) < 0LL) {
        (void)net_rpc_quit(net_req, net_resp, 313ULL);
        return 313ULL;
    }

    struct ixos_msg pm;
    pm.kind = 0ULL; pm.value = 0ULL; pm.handle = 0ULL;
    if (ixos_ipc_recv((uint64_t)port_ch, 4ULL, &pm) != 0LL ||
        pm.kind != IXOS_MSG_INLINE_WORD || pm.value == 0ULL) {
        (void)net_rpc_quit(net_req, net_resp, 314ULL);
        return 314ULL;
    }
    uint64_t upstream_port = pm.value;

    /* Mint UDP-only NetCap and freeze `StreamConfig.file "<upstream_port>"` for pure-Ix DNS resolver. */
    if (net_rpc_mint_cap(net_req, net_resp, IXOS_NET_CAP_UDP,
                         1ULL, 65535ULL, 2ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)net_rpc_quit(net_req, net_resp, 315ULL);
        return 315ULL;
    }
    uint64_t dr_net_req = r.sub_req_cid, dr_net_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    char port_str[24];
    s2_u64_to_dec(upstream_port, port_str, sizeof(port_str));
    int64_t cfg_aid = s2_freeze_stream_cfg_file(port_str);
    if (cfg_aid < 0LL) {
        (void)net_rpc_quit(net_req, net_resp, 316ULL);
        return 316ULL;
    }

    int64_t dns_req  = ixos_open_chan(IXOS_SELF_SIP, IXOS_DNS_RESOLVE_REQ_TYPE, 4ULL);
    int64_t dns_resp = ixos_open_chan(IXOS_SELF_SIP, IXOS_DNS_RESOLVE_RESP_TYPE, 4ULL);
    if (dns_req < 0LL || dns_resp < 0LL) {
        (void)ixos_drop_arena((uint64_t)cfg_aid);
        (void)net_rpc_quit(net_req, net_resp, 317ULL);
        return 317ULL;
    }

    sa[0].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[0].arg0 = (uint64_t)dns_req; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    s2_copy_digest(sa[0].type_addr, IXOS_DNS_RESOLVE_REQ_TYPE);
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[1].arg0 = (uint64_t)dns_resp; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    s2_copy_digest(sa[1].type_addr, IXOS_DNS_RESOLVE_RESP_TYPE);
    sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = dr_net_req; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    s2_copy_digest(sa[2].type_addr, IXOS_NET_REQ_TYPE);
    sa[3].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[3].arg0 = dr_net_resp; sa[3].offset = 0ULL; sa[3].cls = 0ULL;
    s2_copy_digest(sa[3].type_addr, IXOS_NET_RESP_TYPE);
    sa[4].kind = IXOS_SPAWN_ARG_FROZEN; sa[4].arg0 = (uint64_t)cfg_aid;
    sa[4].offset = IXOS_IXCC_ROOT_OFFSET; sa[4].cls = 0ULL;
    s2_copy_digest(sa[4].type_addr, IXOS_STREAM_CONFIG_TYPE);

    int64_t res_sid = ixos_spawn_typed(account, IX_DNS_RESOLVER_ADDR, sa, 5ULL);
    (void)ixos_drop_arena((uint64_t)cfg_aid);
    if (res_sid < 0LL) {
        (void)net_rpc_quit(net_req, net_resp, 318ULL);
        return 318ULL;
    }

    int64_t cli_done = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1ULL);
    if (cli_done < 0LL) {
        (void)net_rpc_quit(net_req, net_resp, 319ULL);
        return 319ULL;
    }

    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[0].arg0 = (uint64_t)dns_req; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    s2_copy_digest(sa[0].type_addr, IXOS_DNS_RESOLVE_REQ_TYPE);
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = (uint64_t)dns_resp; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    s2_copy_digest(sa[1].type_addr, IXOS_DNS_RESOLVE_RESP_TYPE);
    sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = (uint64_t)cli_done; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    s2_copy_digest(sa[2].type_addr, NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, S2C_DNS_CLIENT_ADDR, sa, 3ULL) < 0LL) {
        (void)net_rpc_quit(net_req, net_resp, 320ULL);
        return 320ULL;
    }

    if (!wait_word_ok((uint64_t)cli_done, 1ULL)) {
        (void)net_rpc_quit(net_req, net_resp, 321ULL);
        return 321ULL;
    }

    /* Stop mock upstream DNS server cleanly via "STOP" datagram. */
    if (net_rpc_udp_bind(net_req, net_resp, IXOS_NET_IPV4_LOOPBACK, 0ULL, &r, &aid) == 0LL &&
        r.status == 0LL) {
        uint64_t tmp_u = r.sock_id;
        (void)ixos_drop_arena(aid);
        aid = 0ULL;
        if (net_rpc_udp_sendto(net_req, net_resp, tmp_u, IXOS_NET_IPV4_LOOPBACK, upstream_port,
                               "STOP", 4ULL, &r, &aid) == 0LL) {
            (void)ixos_drop_arena(aid);
        }
        (void)net_rpc_close(net_req, net_resp, tmp_u);
    } else if (aid) {
        (void)ixos_drop_arena(aid);
    }

    if (!wait_word_ok((uint64_t)srv_done, 1ULL)) {
        (void)net_rpc_quit(net_req, net_resp, 322ULL);
        return 322ULL;
    }

    if (net_rpc_quit(net_req, net_resp, 0ULL) != 0LL) return 323ULL;
    s2_log("STAGE2C_DNS_ORCH_OK\n");
    return 0ULL;
}

/* ==================== 8. Hardening H.2 Idle-Socket Timeout Reaper Client ==================== */

static int64_t net_rpc_udp_recvfrom_once(uint64_t rq, uint64_t rs, uint64_t sock_id,
                                         uint64_t max_len, struct ixos_net_resp_view *out,
                                         uint64_t *aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_udp_recvfrom(&b, sock_id, max_len)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(rq, rs, slab, out, aid);
}

uint64_t stage2_idle_reap_client_main(void *region_base, uint64_t net_req_cid,
                                      uint64_t net_resp_cid, uint64_t account) {
    (void)region_base;
    (void)account;
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;

    /* 1. Monotonically tighten NetCap idle-socket timeout to 200 ms. */
    if (net_rpc_get_info_flags(net_req_cid, net_resp_cid,
                               IXOS_NET_INFO_SET_IDLE_MS_FLAG | 200ULL, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_INFO) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)net_rpc_quit(net_req_cid, net_resp_cid, 501ULL);
        return 501ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 2. Amplification attempt (5000 ms > 200 ms) MUST fail closed with -EPERM (-1). */
    aid = 0ULL;
    if (net_rpc_get_info_flags(net_req_cid, net_resp_cid,
                               IXOS_NET_INFO_SET_IDLE_MS_FLAG | 5000ULL, &r, &aid) != 0LL ||
        r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)net_rpc_quit(net_req_cid, net_resp_cid, 502ULL);
        return 502ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 3. Zero-ms invalid attempt MUST fail closed with -EPERM (-1). */
    aid = 0ULL;
    if (net_rpc_get_info_flags(net_req_cid, net_resp_cid,
                               IXOS_NET_INFO_SET_IDLE_MS_FLAG | 0ULL, &r, &aid) != 0LL ||
        r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)net_rpc_quit(net_req_cid, net_resp_cid, 503ULL);
        return 503ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 4. Bind an idle loopback UDP socket and confirm active_sockets == 1. */
    aid = 0ULL;
    if (net_rpc_udp_bind(net_req_cid, net_resp_cid, IXOS_NET_IPV4_LOOPBACK, 0ULL,
                         &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET || r.port == 0ULL) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)net_rpc_quit(net_req_cid, net_resp_cid, 504ULL);
        return 504ULL;
    }
    uint64_t idle_sock = r.sock_id;
    (void)ixos_drop_arena(aid);

    aid = 0ULL;
    if (net_rpc_get_info(net_req_cid, net_resp_cid, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_INFO || r.active_sockets != 1ULL) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)net_rpc_close(net_req_cid, net_resp_cid, idle_sock);
        (void)net_rpc_quit(net_req_cid, net_resp_cid, 505ULL);
        return 505ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 5. Wait ~300 ms (> 200 ms timeout) via monotonic IXOS_IO_CLOCK + ixos_yield loop. */
    int64_t t0_i = ixos_io(IXOS_IO_CLOCK, 0ULL, 0, 0ULL);
    uint64_t t0 = (t0_i > 0LL) ? (uint64_t)t0_i : 0ULL;
    uint64_t deadline = t0 + 300000000ULL;
    for (;;) {
        ixos_yield();
        int64_t now_i = ixos_io(IXOS_IO_CLOCK, 0ULL, 0, 0ULL);
        if (now_i > 0LL && (uint64_t)now_i >= deadline) break;
    }

    /* 6. Trigger `net_reap_idle_sockets` via harmless GET_INFO(0); active_sockets MUST be 0! */
    aid = 0ULL;
    if (net_rpc_get_info(net_req_cid, net_resp_cid, &r, &aid) != 0LL ||
        r.status != 0LL || r.tag != IXOS_NET_RESP_OK_INFO || r.active_sockets != 0ULL) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)net_rpc_quit(net_req_cid, net_resp_cid, 506ULL);
        return 506ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 7. Attempting udpRecvFrom on the reaped sock_id MUST return -EBADF (-9)! */
    aid = 0ULL;
    if (net_rpc_udp_recvfrom_once(net_req_cid, net_resp_cid, idle_sock, 64ULL,
                                  &r, &aid) != 0LL ||
        r.tag != IXOS_NET_RESP_ERR || r.status != -9LL) {
        if (aid) (void)ixos_drop_arena(aid);
        (void)net_rpc_quit(net_req_cid, net_resp_cid, 507ULL);
        return 507ULL;
    }
    (void)ixos_drop_arena(aid);

    if (net_rpc_quit(net_req_cid, net_resp_cid, 0ULL) != 0LL) return 508ULL;
    s2_log("STAGE2_IDLE_REAP_CLIENT_OK\n");
    return 0ULL;
}

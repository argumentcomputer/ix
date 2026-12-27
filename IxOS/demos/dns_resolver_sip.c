/*
 * Isolated Zero-Libc RFC 1035 DNS Resolver SIP (`dns_resolver_sip.c`)
 *
 * A capability-confined, zero-libc, zero-syscall x86-64 SIP holding ONLY an
 * attenuated UDP-only loopback `NetCap` `(net_req_cid, net_resp_cid)` (ZERO
 * `netHolder`, ZERO raw OS sockets, ZERO TCP!).
 *
 * Serves client SIPs on `(cli_req_cid, cli_resp_cid)` speaking the canonical native
 * `IxCC` heap ABI (`DnsResolveReq` / `DnsResolveResp`, matching `ixos_net_abi.h`
 * and `IxOS/NetResolver.lean`):
 *
 *   1. Bounded 16-entry `PF_R` DNS TTL Cache: each entry stores the ACTUAL frozen
 *      `PF_R` `DnsResolveResp` arena containing both the cache-hit cell (`fromCache = 1`
 *      at offset `640`) and the initial-miss cell (`fromCache = 0`), so cache hits
 *      transmit the exact same physical `PF_R` slab pointer zero-copy!
 *   2. Real RFC 1035 DNS wire query encoder (`A = 1`, `AAAA = 28`) and strict
 *      compression-loop-safe wire response parser enforcing backward-pointer
 *      monotonicity (`ptr < cur`, `ptr < min_jump_bound`, `ptr < pkt_len`),
 *      rejecting reserved label tag bits (`0x40`/`0x80`), 255-octet wire-length
 *      bounds, and exact `rdlength` (`4` for `A`, `16` for `AAAA`).
 *   3. Malicious/looping upstream responses increment `rejected_loops` and return
 *      `DnsResolveResp.err(22)` (EINVAL) without poisoning the cache.
 *   4. Clean teardown on `QUIT` or `-104` client EOF: drops all cached `PF_R`
 *      arenas, closes its UDP socket, frees its state slab, and exits `0`.
 */

#include "ixos_net_abi.h"

#define DNS_CACHE_CAP      16
#define DNS_MAX_POLL_ITERS 40000ULL
#define DNS_QTYPE_A        1U
#define DNS_QTYPE_AAAA     28U
#define DNS_CLASS_IN       1U

#define DNS_EPERM  1LL
#define DNS_ENOENT 2LL
#define DNS_EIO    5LL
#define DNS_ENOMEM 12LL
#define DNS_EINVAL 22LL

struct dns_cache_entry {
    uint64_t valid;
    uint64_t is_v6;
    uint64_t ip4;
    uint64_t ip6[4];
    uint64_t ttl;
    uint64_t expires_ns;
    uint64_t arena_id;
    char     name[256];
};

struct dns_resolver_state {
    uint64_t               net_req_cid;
    uint64_t               net_resp_cid;
    uint64_t               udp_sock;
    uint64_t               upstream_port;
    uint64_t               tx_id;
    uint64_t               hits;
    uint64_t               misses;
    uint64_t               rejected_loops;
    uint64_t               evict_cursor;
    struct dns_cache_entry cache[DNS_CACHE_CAP];
    uint8_t                query_buf[512];
    uint8_t                resp_buf[1024];
    char                   req_name[256];
};

static void dns_zero_mem(void *p, uint64_t n) {
    volatile uint8_t *d = (volatile uint8_t *)p;
    for (uint64_t i = 0ULL; i < n; i++) d[i] = 0U;
}

static uint8_t dns_tolower(uint8_t c) {
    if (c >= (uint8_t)'A' && c <= (uint8_t)'Z') return (uint8_t)(c + 32U);
    return c;
}

static int dns_name_eq(const char *a, const char *b) {
    uint64_t i = 0ULL;
    for (;;) {
        uint8_t ca = dns_tolower((uint8_t)a[i]);
        uint8_t cb = dns_tolower((uint8_t)b[i]);
        if (ca != cb) return 0;
        if (ca == 0U) return 1;
        i++;
    }
}

static uint64_t dns_now_ns(void) {
    int64_t t = ixos_io(IXOS_IO_CLOCK, 0ULL, 0, 0ULL);
    return (t > 0LL) ? (uint64_t)t : 0ULL;
}

static void dns_release_msg(const struct ixos_msg *m) {
    if (m->kind == IXOS_MSG_OWNED && m->value != 0ULL) {
        (void)ixos_slab_free((void *)(uintptr_t)(m->value & ~0xFFFFULL));
    } else if (m->kind == IXOS_MSG_FROZEN) {
        (void)ixos_drop_arena(m->handle);
    }
}

/* ==================== Native `IxCC` `DnsResolveReq` / `DnsResolveResp` ==================== */

struct dns_req_view {
    uint64_t op;
    uint64_t val;
};

static int dns_decode_req(uint64_t root_word, struct dns_req_view *out,
                          char *name_dst, uint64_t name_cap) {
    out->op  = 999ULL;
    out->val = 0ULL;
    if (name_cap > 0ULL) name_dst[0] = '\0';
    if (root_word == 0ULL || (root_word & 7ULL) != 0ULL) return 0;

    const uint64_t *c = (const uint64_t *)(uintptr_t)root_word;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    out->op = tag;

    if (tag == IXOS_DNS_RESOLVE_REQ_RESOLVE_A ||
        tag == IXOS_DNS_RESOLVE_REQ_RESOLVE_AAAA) {
        if (scan != 1ULL) return 0;
        return ixos_ixcc_read_cstr(c[1], name_dst, name_cap);
    } else if (tag == IXOS_DNS_RESOLVE_REQ_STATS ||
               tag == IXOS_DNS_RESOLVE_REQ_FLUSH ||
               tag == IXOS_DNS_RESOLVE_REQ_QUIT) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->val = ixos_ixcc_untag_u64(c[1]);
        return 1;
    }
    return 0;
}

static int64_t dns_send_frozen_slab(uint64_t resp_cid, void *slab) {
    int64_t aid = ixos_freeze_arena(slab, IXOS_DNS_RESOLVE_RESP_TYPE);
    if (aid < 0LL) {
        (void)ixos_slab_free(slab);
        return aid;
    }
    int64_t rc = ixos_ipc_send_blocking(resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
                                        IXOS_IXCC_ROOT_OFFSET, IXOS_DNS_RESOLVE_RESP_TYPE);
    (void)ixos_drop_arena((uint64_t)aid);
    return rc;
}

static void dns_send_err(uint64_t resp_cid, int64_t err_no) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_DNS_RESOLVE_RESP_ERR, 1);
    if (!r) {
        (void)ixos_slab_free(slab);
        return;
    }
    uint64_t code = (err_no < 0LL) ? (uint64_t)(-err_no) : (uint64_t)err_no;
    if (code == 0ULL) code = 1ULL;
    r[1] = ixos_ixcc_tag_u64(code);
    ixos_ixcc_builder_commit(&b);
    (void)dns_send_frozen_slab(resp_cid, slab);
}

static void dns_send_ok_unit(uint64_t resp_cid, uint64_t code) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_DNS_RESOLVE_RESP_OK_UNIT, 1);
    if (!r) {
        (void)ixos_slab_free(slab);
        return;
    }
    r[1] = ixos_ixcc_tag_u64(code);
    ixos_ixcc_builder_commit(&b);
    (void)dns_send_frozen_slab(resp_cid, slab);
}

static void dns_send_ok_stats(uint64_t resp_cid, uint64_t hits, uint64_t misses,
                              uint64_t entries, uint64_t rejected_loops) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *r = ixos_ixcc_alloc_ctor(&b, IXOS_DNS_RESOLVE_RESP_OK_STATS, 4);
    if (!r) {
        (void)ixos_slab_free(slab);
        return;
    }
    r[1] = ixos_ixcc_tag_u64(hits);
    r[2] = ixos_ixcc_tag_u64(misses);
    r[3] = ixos_ixcc_tag_u64(entries);
    r[4] = ixos_ixcc_tag_u64(rejected_loops);
    ixos_ixcc_builder_commit(&b);
    (void)dns_send_frozen_slab(resp_cid, slab);
}

/* ==================== Attenuated UDP-Only NetCap RPC Helpers ==================== */

static int64_t dns_net_udp_bind(struct dns_resolver_state *st, uint64_t *out_sock) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -DNS_ENOMEM;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_udp_bind(&b, IXOS_NET_IPV4_LOOPBACK, 0ULL)) {
        (void)ixos_slab_free(slab);
        return -DNS_EINVAL;
    }
    ixos_ixcc_builder_commit(&b);
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    int64_t rc = ixos_net_call_slab(st->net_req_cid, st->net_resp_cid, slab, &r, &aid);
    if (rc != 0LL) return rc;
    int64_t ret = (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_SOCKET) ? 0LL :
                  ((r.status < 0LL) ? r.status : -DNS_EIO);
    if (ret == 0LL) *out_sock = r.sock_id;
    (void)ixos_drop_arena(aid);
    return ret;
}

static int64_t dns_net_udp_sendto(struct dns_resolver_state *st,
                                  const uint8_t *data, uint64_t len) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -DNS_ENOMEM;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_udp_sendto(&b, st->udp_sock, IXOS_NET_IPV4_LOOPBACK,
                                        st->upstream_port, data, len)) {
        (void)ixos_slab_free(slab);
        return -DNS_EINVAL;
    }
    ixos_ixcc_builder_commit(&b);
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    int64_t rc = ixos_net_call_slab(st->net_req_cid, st->net_resp_cid, slab, &r, &aid);
    if (rc != 0LL) return rc;
    int64_t ret = (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_SENT && r.written == len) ? 0LL :
                  ((r.status < 0LL) ? r.status : -DNS_EIO);
    (void)ixos_drop_arena(aid);
    return ret;
}

static int64_t dns_net_udp_recvfrom_wait(struct dns_resolver_state *st,
                                         uint8_t *dst, uint64_t max_len,
                                         uint64_t *out_len) {
    for (uint64_t it = 0ULL; it < DNS_MAX_POLL_ITERS; it++) {
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -DNS_ENOMEM;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_udp_recvfrom(&b, st->udp_sock, max_len)) {
            (void)ixos_slab_free(slab);
            return -DNS_EINVAL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(st->net_req_cid, st->net_resp_cid, slab, &r, &aid);
        if (rc != 0LL) return rc;
        if (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_DATAGRAM) {
            uint64_t src_ip   = r.ip4;
            uint64_t src_port = r.port;
            uint64_t n        = r.data.len;
            if (n > max_len) n = max_len;
            if (n > 0ULL) ixos_ixcc_bytes_copy_out(&r.data, dst, n);
            (void)ixos_drop_arena(aid);
            if (src_ip == IXOS_NET_IPV4_LOOPBACK && src_port == st->upstream_port) {
                *out_len = n;
                return 0LL;
            }
            continue;
        }
        int64_t st_err = r.status;
        (void)ixos_drop_arena(aid);
        if (st_err == -11LL) {
            ixos_yield();
            continue;
        }
        return (st_err < 0LL) ? st_err : -DNS_EIO;
    }
    return -110LL; /* -ETIMEDOUT */
}

static void dns_net_close(struct dns_resolver_state *st, uint64_t sock_id) {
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

/* ==================== RFC 1035 DNS Wire Encoder & Loop-Safe Parser ==================== */

static uint16_t dns_be16(const uint8_t *p) {
    return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}

static uint32_t dns_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  | (uint32_t)p[3];
}

static void dns_put_be16(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)((v >> 8) & 0xFFU);
    p[1] = (uint8_t)(v & 0xFFU);
}

/* Encode an RFC 1035 standard query for `name` and `qtype` (`1` = A, `28` = AAAA). */
static uint64_t dns_encode_query(uint8_t *buf, uint64_t cap,
                                 uint16_t tx_id, const char *name, uint16_t qtype) {
    if (!name || name[0] == '\0' || cap < 20ULL) return 0ULL;

    dns_put_be16(buf + 0, tx_id);
    dns_put_be16(buf + 2, 0x0100U); /* QR=0, OPCODE=0, RD=1 */
    dns_put_be16(buf + 4, 1U);      /* QDCOUNT = 1 */
    dns_put_be16(buf + 6, 0U);      /* ANCOUNT = 0 */
    dns_put_be16(buf + 8, 0U);      /* NSCOUNT = 0 */
    dns_put_be16(buf + 10, 0U);     /* ARCOUNT = 0 */

    uint64_t pos = 12ULL;
    uint64_t wire_name_len = 0ULL;
    uint64_t i = 0ULL;
    while (name[i] != '\0') {
        uint64_t lstart = i;
        while (name[i] != '\0' && name[i] != '.') i++;
        uint64_t llen = i - lstart;
        if (llen == 0ULL || llen > 63ULL) return 0ULL;
        if (wire_name_len + 1ULL + llen + 1ULL > 255ULL) return 0ULL;
        if (pos + 1ULL + llen + 5ULL > cap) return 0ULL;
        buf[pos++] = (uint8_t)llen;
        for (uint64_t k = 0ULL; k < llen; k++) {
            buf[pos++] = (uint8_t)name[lstart + k];
        }
        wire_name_len += 1ULL + llen;
        if (name[i] == '.') i++;
    }
    if (wire_name_len == 0ULL) return 0ULL;
    buf[pos++] = 0U; /* root terminator */
    dns_put_be16(buf + pos, qtype);
    pos += 2ULL;
    dns_put_be16(buf + pos, DNS_CLASS_IN);
    pos += 2ULL;
    return pos;
}

/* Strict compression-loop-safe RFC 1035 domain name skipper matching `IxOS.NetDns.decodeDnsNameAt`.
 * Enforces:
 *   - strict backward pointer monotonicity (`ptr < cur`, `ptr < min_jump_bound`, `ptr < pkt_len`);
 *   - rejection of reserved label tags `0x40` and `0x80`;
 *   - RFC 1035 255-octet uncompressed wire-length bound;
 *   - explicit finite fuel (128 steps). */
static int dns_skip_name_safe(const uint8_t *pkt, uint64_t pkt_len, uint64_t off,
                              uint64_t *next_off_out, int *loop_detected) {
    uint64_t cur            = off;
    uint64_t min_jump_bound = pkt_len;
    uint64_t wire_len       = 0ULL;
    int      jumped         = 0;

    for (uint64_t fuel = 0ULL; fuel < 128ULL; fuel++) {
        if (cur >= pkt_len) return 0;
        uint8_t b   = pkt[cur];
        uint8_t tag = (uint8_t)(b & 0xC0U);
        if (tag == 0xC0U) {
            if (cur + 1ULL >= pkt_len) return 0;
            uint64_t ptr = (((uint64_t)(b & 0x3FU)) << 8) | (uint64_t)pkt[cur + 1ULL];
            if (ptr >= cur || ptr >= min_jump_bound || ptr >= pkt_len) {
                *loop_detected = 1;
                return 0;
            }
            if (!jumped) {
                *next_off_out = cur + 2ULL;
                jumped = 1;
            }
            min_jump_bound = cur;
            cur = ptr;
        } else if (tag != 0U) {
            /* Reserved label tag bits 0x40 / 0x80: reject fail-closed! */
            *loop_detected = 1;
            return 0;
        } else if (b == 0U) {
            wire_len += 1ULL;
            if (wire_len > 255ULL) return 0;
            if (!jumped) {
                *next_off_out = cur + 1ULL;
            }
            return 1;
        } else {
            uint64_t llen = (uint64_t)b;
            if (cur + 1ULL + llen > pkt_len) return 0;
            wire_len += 1ULL + llen;
            if (wire_len > 255ULL) return 0;
            cur += 1ULL + llen;
        }
    }
    *loop_detected = 1;
    return 0;
}

struct dns_answer_out {
    int      found;
    uint64_t ip4;
    uint64_t ip6[4];
    uint64_t ttl;
};

/* Parse an RFC 1035 response packet strictly; sets `*loop_detected = 1` on any compression
 * loop or reserved label tag. Fails closed on bad tx_id, non-zero rcode, invalid rdlength,
 * or truncated records. */
static int dns_parse_response(const uint8_t *pkt, uint64_t pkt_len,
                              uint16_t expected_tx_id, uint16_t want_qtype,
                              struct dns_answer_out *out, int *loop_detected) {
    out->found = 0;
    out->ip4   = 0ULL;
    for (int i = 0; i < 4; i++) out->ip6[i] = 0ULL;
    out->ttl   = 0ULL;
    *loop_detected = 0;

    if (pkt_len < 12ULL) return 0;
    uint16_t id      = dns_be16(pkt + 0);
    uint16_t flags   = dns_be16(pkt + 2);
    uint16_t qdcount = dns_be16(pkt + 4);
    uint16_t ancount = dns_be16(pkt + 6);
    if (id != expected_tx_id) return 0;
    if ((flags & 0x8000U) == 0U) return 0; /* Must be QR=1 response */
    if ((flags & 0x000FU) != 0U) return 0; /* Must be RCODE=0 NOERROR */

    uint64_t pos = 12ULL;
    for (uint16_t q = 0U; q < qdcount; q++) {
        uint64_t next_off = 0ULL;
        if (!dns_skip_name_safe(pkt, pkt_len, pos, &next_off, loop_detected)) {
            return 0;
        }
        if (next_off + 4ULL > pkt_len) return 0;
        pos = next_off + 4ULL;
    }

    for (uint16_t a = 0U; a < ancount; a++) {
        uint64_t next_off = 0ULL;
        if (!dns_skip_name_safe(pkt, pkt_len, pos, &next_off, loop_detected)) {
            return 0;
        }
        if (next_off + 10ULL > pkt_len) return 0;
        uint16_t rtype  = dns_be16(pkt + next_off + 0);
        uint16_t rclass = dns_be16(pkt + next_off + 2);
        uint32_t ttl    = dns_be32(pkt + next_off + 4);
        uint16_t rdlen  = dns_be16(pkt + next_off + 8);
        uint64_t rdata  = next_off + 10ULL;
        if (rdata + (uint64_t)rdlen > pkt_len) return 0;

        if (rclass == DNS_CLASS_IN && rtype == DNS_QTYPE_A) {
            if (rdlen != 4U) return 0; /* Strict RFC 1035 A-record rdlength validation */
            if (want_qtype == DNS_QTYPE_A && !out->found) {
                out->ip4   = (uint64_t)dns_be32(pkt + rdata);
                out->ttl   = (uint64_t)ttl;
                out->found = 1;
            }
        } else if (rclass == DNS_CLASS_IN && rtype == DNS_QTYPE_AAAA) {
            if (rdlen != 16U) return 0; /* Strict RFC 3596 AAAA-record rdlength validation */
            if (want_qtype == DNS_QTYPE_AAAA && !out->found) {
                out->ip6[0] = (uint64_t)dns_be32(pkt + rdata + 0);
                out->ip6[1] = (uint64_t)dns_be32(pkt + rdata + 4);
                out->ip6[2] = (uint64_t)dns_be32(pkt + rdata + 8);
                out->ip6[3] = (uint64_t)dns_be32(pkt + rdata + 12);
                out->ttl    = (uint64_t)ttl;
                out->found  = 1;
            }
        }
        pos = rdata + (uint64_t)rdlen;
    }

    return out->found ? 1 : 0;
}

/* ==================== Bounded `PF_R` DNS TTL Cache ==================== */

static void dns_cache_flush(struct dns_resolver_state *st) {
    for (int i = 0; i < DNS_CACHE_CAP; i++) {
        if (st->cache[i].valid) {
            (void)ixos_drop_arena(st->cache[i].arena_id);
            st->cache[i].valid    = 0ULL;
            st->cache[i].arena_id = 0ULL;
        }
    }
}

static uint64_t dns_cache_active_count(struct dns_resolver_state *st, uint64_t now_ns) {
    uint64_t cnt = 0ULL;
    for (int i = 0; i < DNS_CACHE_CAP; i++) {
        if (st->cache[i].valid) {
            if (now_ns >= st->cache[i].expires_ns) {
                (void)ixos_drop_arena(st->cache[i].arena_id);
                st->cache[i].valid    = 0ULL;
                st->cache[i].arena_id = 0ULL;
            } else {
                cnt++;
            }
        }
    }
    return cnt;
}

static int dns_cache_lookup(struct dns_resolver_state *st, const char *name,
                            uint64_t is_v6, uint64_t now_ns) {
    for (int i = 0; i < DNS_CACHE_CAP; i++) {
        if (!st->cache[i].valid) continue;
        if (now_ns >= st->cache[i].expires_ns) {
            (void)ixos_drop_arena(st->cache[i].arena_id);
            st->cache[i].valid    = 0ULL;
            st->cache[i].arena_id = 0ULL;
            continue;
        }
        if (st->cache[i].is_v6 == is_v6 && dns_name_eq(st->cache[i].name, name)) {
            return i;
        }
    }
    return -1;
}

/* Freeze ONE `PF_R` slab holding BOTH the cached hit cell (`fromCache = 1` at offset 640)
 * and the initial miss cell (`fromCache = 0` at `miss_off`), store the arena in the TTL
 * cache (when `ttl > 0`), and transmit the miss cell zero-copy to `cli_resp_cid`. */
static void dns_cache_insert_and_send(struct dns_resolver_state *st, uint64_t cli_resp_cid,
                                      const char *name, uint64_t is_v6,
                                      uint64_t ip4, const uint64_t ip6[4],
                                      uint64_t ttl, uint64_t now_ns) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) {
        dns_send_err(cli_resp_cid, -DNS_ENOMEM);
        return;
    }
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1 /* immortal PF_R */);

    uint64_t *hit_cell  = 0;
    uint64_t *miss_cell = 0;
    if (is_v6 == 0ULL) {
        hit_cell = ixos_ixcc_alloc_ctor(&b, IXOS_DNS_RESOLVE_RESP_OK_A, 3);
        if (hit_cell) {
            hit_cell[1] = ixos_ixcc_tag_u64(ip4);
            hit_cell[2] = ixos_ixcc_tag_u64(ttl);
            hit_cell[3] = ixos_ixcc_tag_u64(1ULL); /* fromCache = 1 */
        }
        miss_cell = ixos_ixcc_alloc_ctor(&b, IXOS_DNS_RESOLVE_RESP_OK_A, 3);
        if (miss_cell) {
            miss_cell[1] = ixos_ixcc_tag_u64(ip4);
            miss_cell[2] = ixos_ixcc_tag_u64(ttl);
            miss_cell[3] = ixos_ixcc_tag_u64(0ULL); /* fromCache = 0 */
        }
    } else {
        hit_cell = ixos_ixcc_alloc_ctor(&b, IXOS_DNS_RESOLVE_RESP_OK_AAAA, 6);
        if (hit_cell) {
            hit_cell[1] = ixos_ixcc_tag_u64(ip6[0]);
            hit_cell[2] = ixos_ixcc_tag_u64(ip6[1]);
            hit_cell[3] = ixos_ixcc_tag_u64(ip6[2]);
            hit_cell[4] = ixos_ixcc_tag_u64(ip6[3]);
            hit_cell[5] = ixos_ixcc_tag_u64(ttl);
            hit_cell[6] = ixos_ixcc_tag_u64(1ULL); /* fromCache = 1 */
        }
        miss_cell = ixos_ixcc_alloc_ctor(&b, IXOS_DNS_RESOLVE_RESP_OK_AAAA, 6);
        if (miss_cell) {
            miss_cell[1] = ixos_ixcc_tag_u64(ip6[0]);
            miss_cell[2] = ixos_ixcc_tag_u64(ip6[1]);
            miss_cell[3] = ixos_ixcc_tag_u64(ip6[2]);
            miss_cell[4] = ixos_ixcc_tag_u64(ip6[3]);
            miss_cell[5] = ixos_ixcc_tag_u64(ttl);
            miss_cell[6] = ixos_ixcc_tag_u64(0ULL); /* fromCache = 0 */
        }
    }
    if (!hit_cell || !miss_cell) {
        (void)ixos_slab_free(slab);
        dns_send_err(cli_resp_cid, -DNS_ENOMEM);
        return;
    }

    uint64_t miss_off = (uint64_t)(uintptr_t)miss_cell - (uint64_t)(uintptr_t)slab;
    ixos_ixcc_builder_commit(&b);

    int64_t aid = ixos_freeze_arena(slab, IXOS_DNS_RESOLVE_RESP_TYPE);
    if (aid < 0LL) {
        (void)ixos_slab_free(slab);
        dns_send_err(cli_resp_cid, aid);
        return;
    }

    if (ttl > 0ULL) {
        int slot = -1;
        for (int i = 0; i < DNS_CACHE_CAP; i++) {
            if (!st->cache[i].valid) {
                slot = i;
                break;
            }
        }
        if (slot < 0) {
            slot = (int)(st->evict_cursor % (uint64_t)DNS_CACHE_CAP);
            st->evict_cursor++;
            if (st->cache[slot].valid) {
                (void)ixos_drop_arena(st->cache[slot].arena_id);
                st->cache[slot].valid = 0ULL;
            }
        }
        uint64_t ttl_clamped = (ttl > 86400ULL) ? 86400ULL : ttl;
        st->cache[slot].valid      = 1ULL;
        st->cache[slot].is_v6      = is_v6;
        st->cache[slot].ip4        = ip4;
        for (int i = 0; i < 4; i++) st->cache[slot].ip6[i] = ip6[i];
        st->cache[slot].ttl        = ttl;
        st->cache[slot].expires_ns = now_ns + ttl_clamped * 1000000000ULL;
        st->cache[slot].arena_id   = (uint64_t)aid;
        ixos_fs_copy_cstr(st->cache[slot].name, sizeof(st->cache[slot].name), name);

        /* Send miss cell; cache retains our reference to `aid` until eviction/flush/quit. */
        (void)ixos_ipc_send_blocking(cli_resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
                                     miss_off, IXOS_DNS_RESOLVE_RESP_TYPE);
    } else {
        (void)ixos_ipc_send_blocking(cli_resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
                                     miss_off, IXOS_DNS_RESOLVE_RESP_TYPE);
        (void)ixos_drop_arena((uint64_t)aid);
    }
}

/* ==================== Entrypoint: `dns_resolver_main` ==================== */

void dns_resolver_main(void *region_base, uint64_t cli_req_cid, uint64_t cli_resp_cid,
                       uint64_t net_req_cid, uint64_t net_resp_cid, uint64_t upstream_port) {
    (void)region_base;

    struct dns_resolver_state *st = (struct dns_resolver_state *)ixos_slab_alloc(4);
    if (!st) ixos_exit(1ULL);
    dns_zero_mem(st, sizeof(*st));

    st->net_req_cid   = net_req_cid;
    st->net_resp_cid  = net_resp_cid;
    st->upstream_port = upstream_port;
    st->tx_id         = 0x1001ULL;

    if (dns_net_udp_bind(st, &st->udp_sock) != 0LL) {
        (void)ixos_slab_free(st);
        ixos_exit(2ULL);
    }

    int running = 1;
    while (running) {
        struct ixos_msg m;
        m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
        int64_t rrc = ixos_ipc_recv(cli_req_cid, 4ULL, &m);
        if (rrc != 0LL) break;

        if ((m.kind != IXOS_MSG_OWNED && m.kind != IXOS_MSG_FROZEN) || m.value == 0ULL) {
            dns_release_msg(&m);
            continue;
        }

        struct dns_req_view req;
        if (!dns_decode_req(m.value, &req, st->req_name, sizeof(st->req_name))) {
            dns_send_err(cli_resp_cid, -DNS_EINVAL);
            dns_release_msg(&m);
            continue;
        }

        if (req.op == IXOS_DNS_RESOLVE_REQ_RESOLVE_A ||
            req.op == IXOS_DNS_RESOLVE_REQ_RESOLVE_AAAA) {
            uint64_t is_v6 = (req.op == IXOS_DNS_RESOLVE_REQ_RESOLVE_AAAA) ? 1ULL : 0ULL;
            uint64_t now_ns = dns_now_ns();
            int cidx = dns_cache_lookup(st, st->req_name, is_v6, now_ns);
            if (cidx >= 0) {
                /* Zero-copy PF_R cache hit: send the exact cached frozen arena! */
                st->hits++;
                (void)ixos_ipc_send_blocking(cli_resp_cid, IXOS_MSG_FROZEN,
                                             st->cache[cidx].arena_id,
                                             IXOS_IXCC_ROOT_OFFSET,
                                             IXOS_DNS_RESOLVE_RESP_TYPE);
            } else {
                st->misses++;
                uint16_t tx_id = (uint16_t)(st->tx_id++ & 0xFFFFULL);
                uint16_t qtype = is_v6 ? DNS_QTYPE_AAAA : DNS_QTYPE_A;
                uint64_t qlen  = dns_encode_query(st->query_buf, sizeof(st->query_buf),
                                                  tx_id, st->req_name, qtype);
                if (qlen == 0ULL) {
                    dns_send_err(cli_resp_cid, -DNS_EINVAL);
                } else {
                    int64_t src = dns_net_udp_sendto(st, st->query_buf, qlen);
                    if (src != 0LL) {
                        dns_send_err(cli_resp_cid, src);
                    } else {
                        uint64_t rlen = 0ULL;
                        int64_t rcv = dns_net_udp_recvfrom_wait(st, st->resp_buf,
                                                                sizeof(st->resp_buf), &rlen);
                        if (rcv != 0LL) {
                            dns_send_err(cli_resp_cid, rcv);
                        } else {
                            struct dns_answer_out ans;
                            int loop_detected = 0;
                            if (!dns_parse_response(st->resp_buf, rlen, tx_id, qtype,
                                                    &ans, &loop_detected)) {
                                if (loop_detected) {
                                    st->rejected_loops++;
                                    dns_send_err(cli_resp_cid, -DNS_EINVAL);
                                } else {
                                    dns_send_err(cli_resp_cid, -DNS_ENOENT);
                                }
                            } else {
                                uint64_t ts = dns_now_ns();
                                dns_cache_insert_and_send(st, cli_resp_cid, st->req_name,
                                                          is_v6, ans.ip4, ans.ip6,
                                                          ans.ttl, ts);
                            }
                        }
                    }
                }
            }

        } else if (req.op == IXOS_DNS_RESOLVE_REQ_STATS) {
            uint64_t now_ns  = dns_now_ns();
            uint64_t entries = dns_cache_active_count(st, now_ns);
            dns_send_ok_stats(cli_resp_cid, st->hits, st->misses,
                              entries, st->rejected_loops);

        } else if (req.op == IXOS_DNS_RESOLVE_REQ_FLUSH) {
            dns_cache_flush(st);
            dns_send_ok_unit(cli_resp_cid, 0ULL);

        } else if (req.op == IXOS_DNS_RESOLVE_REQ_QUIT) {
            dns_send_ok_unit(cli_resp_cid, req.val);
            running = 0;

        } else {
            dns_send_err(cli_resp_cid, -DNS_EINVAL);
        }

        dns_release_msg(&m);
    }

    dns_cache_flush(st);
    dns_net_close(st, st->udp_sock);
    (void)ixos_slab_free(st);
    ixos_exit(0ULL);
}

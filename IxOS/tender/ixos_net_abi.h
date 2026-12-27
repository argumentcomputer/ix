#ifndef IXOS_NET_ABI_H
#define IXOS_NET_ABI_H

/*
 * Canonical Native-Ix (`IxCC`) Content-Addressed IxOS Networking Protocol (`ixos_net_abi.h`)
 *
 * Shared by ALL Net SIP implementations (Stage 1 Linux host-socket Net SIP, in-memory
 * loopback/mock Net SIP, or Stage 3 VirtIO-net Net SIP), C client SIPs, AND 100% pure Ix
 * SIPs compiled with `ix` -> `ixcc --ixos`.
 *
 * Wire format is the EXACT native `IxCC` counted-cell heap ABI (root cell at slab offset
 * `640`, all `UInt64 < 2^63` fields as odd immediates `(v << 1) | 1`, `ByteArray` fields as
 * pointers to `0x7F01` boxed byte arrays — decoders via `ixos_ixcc_read_bytes_ref` in
 * `ixos_fs_abi.h` also accept `0x7F02` packed byte arrays and the canonical Ix 0.6.0 empty
 * `ByteArray`/`String` immediate `1ULL` (`ctor0 0`); zero nullary constructors;
 * `rc = 0x80000000` on `PF_R` frozen slabs):
 *
 *   inductive NetReq where
 *     | getInfo     (dummy : UInt64)                                             -- tag 0
 *     | tcpListen   (ip4 port backlog : UInt64)                                  -- tag 1
 *     | tcpAccept   (listenId : UInt64)                                          -- tag 2
 *     | tcpConnect  (ip4 port : UInt64)                                          -- tag 3
 *     | send        (sockId flags : UInt64) (data : ByteArray)                   -- tag 4
 *     | recv        (sockId maxLen flags : UInt64)                               -- tag 5
 *     | udpBind     (ip4 port : UInt64)                                          -- tag 6
 *     | udpSendto   (sockId dstIp4 dstPort : UInt64) (data : ByteArray)          -- tag 7
 *     | udpRecvfrom (sockId maxLen : UInt64)                                     -- tag 8
 *     | close       (sockId : UInt64)                                            -- tag 9
 *     | mintCap     (allowMask portMin portMax maxSocks : UInt64)                -- tag 10
 *     | quit        (code : UInt64)                                              -- tag 11
 *     | tcp6Listen  (ip6a ip6b ip6c ip6d port backlog : UInt64)                  -- tag 12
 *     | tcp6Connect (ip6a ip6b ip6c ip6d port : UInt64)                          -- tag 13
 *     | udp6Bind    (ip6a ip6b ip6c ip6d port : UInt64)                          -- tag 14
 *     | udp6Sendto  (sockId dst6a dst6b dst6c dst6d dstPort : UInt64)
 *                   (data : ByteArray)                                           -- tag 15
 *     | udp6Recvfrom (sockId maxLen : UInt64)                                    -- tag 16
 *
 *   inductive NetResp where
 *     | okInfo      (backendKind allowMask portMin portMax maxSocks activeSocks : UInt64) -- tag 0
 *     | okSocket    (sockId boundIp4 boundPort : UInt64)                                  -- tag 1
 *     | okAccept    (connId peerIp4 peerPort : UInt64)                                    -- tag 2
 *     | okSent      (written : UInt64)                                                    -- tag 3
 *     | okBytes     (eof : UInt64) (data : ByteArray)                                     -- tag 4
 *     | okDatagram  (srcIp4 srcPort : UInt64) (data : ByteArray)                          -- tag 5
 *     | okSubcap    (subReqCid subRespCid : UInt64)                                       -- tag 6
 *     | okUnit      (code : UInt64)                                                       -- tag 7
 *     | err         (errno : UInt64)                                                      -- tag 8
 *     | okSocket6   (sockId bound6a bound6b bound6c bound6d boundPort : UInt64)           -- tag 9
 *     | okDatagram6 (src6a src6b src6c src6d srcPort : UInt64) (data : ByteArray)         -- tag 10
 *
 * All `ip4` values are 32-bit host-byte-order `UInt64`s (`(a << 24) | (b << 16) | (c << 8) | d`,
 * strictly `< 2^32 < 2^63`, always immediate-safe). Each IPv6 address is encoded as 4 × 32-bit
 * big-endian words (`ip6[0..3]`, each `< 2^32 < 2^63`, with `::1 = {0, 0, 0, 1}`).
 *
 * 100% freestanding zero-libc safe.
 */

#include <stdint.h>
#include "ixos_fs_abi.h"

/* Pinned REAL α-invariant 256-bit Ixon v5 hashes (must match `IxOS/IxOS/Net.lean` bit-for-bit):
 *   IxOS.Net.NetReq  = dc9234b9a1ab177a8c5a941a6f14646ac76fcb88dd9931b34fe2ad72a202285f
 *   IxOS.Net.NetResp = 224b5dd6a983ff28d37a814f41d728f7e93d0bf482a581d9c5c4b630175c6b60 */
static const uint64_t IXOS_NET_REQ_TYPE[4] = {
    0xdc9234b9a1ab177aULL, 0x8c5a941a6f14646aULL,
    0xc76fcb88dd9931b3ULL, 0x4fe2ad72a202285fULL
};

static const uint64_t IXOS_NET_RESP_TYPE[4] = {
    0x224b5dd6a983ff28ULL, 0xd37a814f41d728f7ULL,
    0xe93d0bf482a581d9ULL, 0xc5c4b630175c6b60ULL
};

/* Capability bitmask constants (monotonic subset = attenuation). */
#define IXOS_NET_CAP_TCP_CONNECT   (1ULL << 0)
#define IXOS_NET_CAP_TCP_LISTEN    (1ULL << 1)
#define IXOS_NET_CAP_UDP           (1ULL << 2)
#define IXOS_NET_CAP_EXTERNAL      (1ULL << 3)
#define IXOS_NET_CAP_IPV6          (1ULL << 4)
#define IXOS_NET_CAP_LOOPBACK_ALL  7ULL
#define IXOS_NET_CAP_ALL           15ULL
#define IXOS_NET_CAP_LOOPBACK_DUAL 23ULL /* IXOS_NET_CAP_LOOPBACK_ALL | IXOS_NET_CAP_IPV6 */
#define IXOS_NET_CAP_DUAL_ALL      31ULL /* IXOS_NET_CAP_ALL | IXOS_NET_CAP_IPV6 */

/* Backend kind constants. */
#define IXOS_NET_BACKEND_NONE       0ULL
#define IXOS_NET_BACKEND_LINUX_SOCK 1ULL
#define IXOS_NET_BACKEND_VIRTIO_NET 2ULL

/* Protocol payload limit & standard IPv4 host-byte-order addresses. */
#define IXOS_NET_MAX_DATA      4093ULL
#define IXOS_NET_IPV4_LOOPBACK 0x7F000001ULL
#define IXOS_NET_IPV4_ANY      0ULL

/* Strictly monotonic self-attenuation flag for `NetReq.getInfo(flags)`:
 * `flags = IXOS_NET_INFO_SET_IDLE_MS_FLAG | timeout_ms` (`1 <= timeout_ms <= 30000`)
 * tightens the caller's `NetCap` idle-socket timeout iff `timeout_ms * 1e6 <= current`. */
#define IXOS_NET_INFO_SET_IDLE_MS_FLAG 0x80000000ULL
#define IXOS_NET_INFO_IDLE_MS_MASK     0x7FFFFFFFULL
#define IXOS_NET_INFO_MAX_IDLE_MS      30000ULL

/* Native `NetReq` constructor tags (0..16). */
#define IXOS_NET_REQ_GET_INFO      0ULL
#define IXOS_NET_REQ_TCP_LISTEN    1ULL
#define IXOS_NET_REQ_TCP_ACCEPT    2ULL
#define IXOS_NET_REQ_TCP_CONNECT   3ULL
#define IXOS_NET_REQ_SEND          4ULL
#define IXOS_NET_REQ_RECV          5ULL
#define IXOS_NET_REQ_UDP_BIND      6ULL
#define IXOS_NET_REQ_UDP_SENDTO    7ULL
#define IXOS_NET_REQ_UDP_RECVFROM  8ULL
#define IXOS_NET_REQ_CLOSE         9ULL
#define IXOS_NET_REQ_MINT_CAP      10ULL
#define IXOS_NET_REQ_QUIT          11ULL
#define IXOS_NET_REQ_TCP6_LISTEN   12ULL
#define IXOS_NET_REQ_TCP6_CONNECT  13ULL
#define IXOS_NET_REQ_UDP6_BIND     14ULL
#define IXOS_NET_REQ_UDP6_SENDTO   15ULL
#define IXOS_NET_REQ_UDP6_RECVFROM 16ULL

/* Native `NetResp` constructor tags (0..10). */
#define IXOS_NET_RESP_OK_INFO      0ULL
#define IXOS_NET_RESP_OK_SOCKET    1ULL
#define IXOS_NET_RESP_OK_ACCEPT    2ULL
#define IXOS_NET_RESP_OK_SENT      3ULL
#define IXOS_NET_RESP_OK_BYTES     4ULL
#define IXOS_NET_RESP_OK_DATAGRAM  5ULL
#define IXOS_NET_RESP_OK_SUBCAP    6ULL
#define IXOS_NET_RESP_OK_UNIT      7ULL
#define IXOS_NET_RESP_ERR          8ULL
#define IXOS_NET_RESP_OK_SOCKET6   9ULL
#define IXOS_NET_RESP_OK_DATAGRAM6 10ULL

/* ==================== DNS Resolver & TLS Proxy Protocol Constants ==================== */

/* Pinned REAL α-invariant 256-bit Ixon v5 hashes for `DnsResolveReq` / `DnsResolveResp`:
 *   IxOS.NetResolver.DnsResolveReq  = 38ba00a191973e73890f4ba462669089db9b1b0548763d18152d2a138f9719b5
 *   IxOS.NetResolver.DnsResolveResp = 4aff945a2e910fd9e34f2af3390a44998c3dbb2eb0bcfb00d57846e40ef61e94 */
static const uint64_t IXOS_DNS_RESOLVE_REQ_TYPE[4] = {
    0x38ba00a191973e73ULL, 0x890f4ba462669089ULL,
    0xdb9b1b0548763d18ULL, 0x152d2a138f9719b5ULL
};

static const uint64_t IXOS_DNS_RESOLVE_RESP_TYPE[4] = {
    0x4aff945a2e910fd9ULL, 0xe34f2af3390a4499ULL,
    0x8c3dbb2eb0bcfb00ULL, 0xd57846e40ef61e94ULL
};

/* Native `DnsResolveReq` constructor tags (0..4). */
#define IXOS_DNS_RESOLVE_REQ_RESOLVE_A    0ULL
#define IXOS_DNS_RESOLVE_REQ_RESOLVE_AAAA 1ULL
#define IXOS_DNS_RESOLVE_REQ_STATS        2ULL
#define IXOS_DNS_RESOLVE_REQ_FLUSH        3ULL
#define IXOS_DNS_RESOLVE_REQ_QUIT         4ULL

/* Native `DnsResolveResp` constructor tags (0..4). */
#define IXOS_DNS_RESOLVE_RESP_OK_A        0ULL
#define IXOS_DNS_RESOLVE_RESP_OK_AAAA     1ULL
#define IXOS_DNS_RESOLVE_RESP_OK_STATS    2ULL
#define IXOS_DNS_RESOLVE_RESP_OK_UNIT     3ULL
#define IXOS_DNS_RESOLVE_RESP_ERR         4ULL

/* Pinned REAL α-invariant 256-bit Ixon v5 hashes for `TlsProxyReq` / `TlsProxyResp`:
 *   IxOS.NetCrypto.TlsProxyReq  = ef3cd0cc5f727f4d9d2c8d6d8d34211e8bd3a0eba58cdcf165ea94e02d042943
 *   IxOS.NetCrypto.TlsProxyResp = 9b49f946aeecea597f3a23835698d642ede6d8461fc144b5bfe4d6893f2e1072 */
static const uint64_t IXOS_TLS_PROXY_REQ_TYPE[4] = {
    0xef3cd0cc5f727f4dULL, 0x9d2c8d6d8d34211eULL,
    0x8bd3a0eba58cdcf1ULL, 0x65ea94e02d042943ULL
};

static const uint64_t IXOS_TLS_PROXY_RESP_TYPE[4] = {
    0x9b49f946aeecea59ULL, 0x7f3a23835698d642ULL,
    0xede6d8461fc144b5ULL, 0xbfe4d6893f2e1072ULL
};

/* Native `TlsProxyReq` constructor tags (0..6). */
#define IXOS_TLS_PROXY_REQ_CONNECT      0ULL
#define IXOS_TLS_PROXY_REQ_SEND         1ULL
#define IXOS_TLS_PROXY_REQ_RECV         2ULL
#define IXOS_TLS_PROXY_REQ_FETCH_MODULE 3ULL
#define IXOS_TLS_PROXY_REQ_CLOSE        4ULL
#define IXOS_TLS_PROXY_REQ_STATS        5ULL
#define IXOS_TLS_PROXY_REQ_QUIT         6ULL

/* Native `TlsProxyResp` constructor tags (0..6). */
#define IXOS_TLS_PROXY_RESP_OK_CONN     0ULL
#define IXOS_TLS_PROXY_RESP_OK_SENT     1ULL
#define IXOS_TLS_PROXY_RESP_OK_BYTES    2ULL
#define IXOS_TLS_PROXY_RESP_OK_MODULE   3ULL
#define IXOS_TLS_PROXY_RESP_OK_STATS    4ULL
#define IXOS_TLS_PROXY_RESP_OK_UNIT     5ULL
#define IXOS_TLS_PROXY_RESP_ERR         6ULL

/* Poll event bit constants for `IXOS_IO_NET_POLL`. */
#define IXOS_NET_POLL_IN  1ULL
#define IXOS_NET_POLL_OUT 2ULL
#define IXOS_NET_POLL_ERR 4ULL
#define IXOS_NET_POLL_HUP 8ULL

/* ==================== Stage 1 Hardware I/O Structs ==================== */

struct ixos_net_host_info {
    uint64_t backend_kind;
    uint64_t allow_mask;
    uint64_t port_min;
    uint64_t port_max;
    uint64_t max_sockets;
    uint64_t active_sockets;
};
_Static_assert(sizeof(struct ixos_net_host_info) == 48, "ixos_net_host_info must be 48 bytes");

struct ixos_net_addr_req {
    uint64_t ip4;      /* IPv4 in host byte order, e.g. 0x7F000001 = 127.0.0.1 */
    uint64_t port;
    uint64_t backlog;
};
_Static_assert(sizeof(struct ixos_net_addr_req) == 24, "ixos_net_addr_req must be 24 bytes");

struct ixos_net_bind_out {
    uint64_t sock_handle;
    uint64_t bound_ip4;
    uint64_t bound_port;
};
_Static_assert(sizeof(struct ixos_net_bind_out) == 24, "ixos_net_bind_out must be 24 bytes");

struct ixos_net_accept_out {
    uint64_t conn_handle;
    uint64_t peer_ip4;
    uint64_t peer_port;
};
_Static_assert(sizeof(struct ixos_net_accept_out) == 24, "ixos_net_accept_out must be 24 bytes");

struct ixos_net_dgram_req {
    uint64_t sock_handle;
    uint64_t ip4;
    uint64_t port;
};
_Static_assert(sizeof(struct ixos_net_dgram_req) == 24, "ixos_net_dgram_req must be 24 bytes");

struct ixos_net_poll_entry {
    uint64_t sock_handle;
    uint64_t events;
    uint64_t revents;
};
_Static_assert(sizeof(struct ixos_net_poll_entry) == 24, "ixos_net_poll_entry must be 24 bytes");

/* ==================== Stage 2A IPv6 Hardware I/O Structs ==================== */

struct ixos_net6_addr_req {
    uint64_t ip6[4]; /* 4 x 32-bit big-endian words; ::1 = {0, 0, 0, 1} */
    uint64_t port;
    uint64_t backlog;
};
_Static_assert(sizeof(struct ixos_net6_addr_req) == 48, "ixos_net6_addr_req must be 48 bytes");

struct ixos_net6_bind_out {
    uint64_t sock_handle;
    uint64_t bound_ip6[4];
    uint64_t bound_port;
};
_Static_assert(sizeof(struct ixos_net6_bind_out) == 48, "ixos_net6_bind_out must be 48 bytes");

struct ixos_net6_dgram_req {
    uint64_t sock_handle;
    uint64_t ip6[4];
    uint64_t port;
};
_Static_assert(sizeof(struct ixos_net6_dgram_req) == 48, "ixos_net6_dgram_req must be 48 bytes");

/* ==================== IPv4 & IPv6 Helpers ==================== */

static inline uint64_t ixos_net_ipv4(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    return ((uint64_t)a << 24) | ((uint64_t)b << 16) | ((uint64_t)c << 8) | (uint64_t)d;
}

static inline int ixos_net_is_loopback(uint64_t ip4) {
    return (((ip4 >> 24) & 0xFFULL) == 127ULL) ? 1 : 0;
}

static inline int ixos_net_is_ipv6_loopback(const uint64_t ip6[4]) {
    return (ip6 != 0 &&
            ip6[0] == 0ULL && ip6[1] == 0ULL &&
            ip6[2] == 0ULL && ip6[3] == 1ULL) ? 1 : 0;
}

static inline int ixos_net_is_ipv4_mapped(const uint64_t ip6[4]) {
    return (ip6 != 0 &&
            ip6[0] == 0ULL && ip6[1] == 0ULL &&
            ip6[2] == 0xFFFFULL) ? 1 : 0;
}

/* ==================== Native `IxCC` Decoders (`NetReq` / `NetResp`) ==================== */

struct ixos_net_req_view {
    uint64_t                   op;
    uint64_t                   sock_id;
    uint64_t                   ip4;
    uint64_t                   ip6[4];
    uint64_t                   port;
    uint64_t                   backlog;
    uint64_t                   flags;
    uint64_t                   max_len;
    uint64_t                   allow_mask;
    uint64_t                   port_min;
    uint64_t                   port_max;
    uint64_t                   max_sockets;
    struct ixos_ixcc_bytes_ref data;
};

static inline int ixos_net_decode_req(uint64_t root_word, struct ixos_net_req_view *out) {
    out->op = 999ULL;
    out->sock_id = 0; out->ip4 = 0;
    out->ip6[0] = 0; out->ip6[1] = 0; out->ip6[2] = 0; out->ip6[3] = 0;
    out->port = 0; out->backlog = 0;
    out->flags = 0; out->max_len = 0;
    out->allow_mask = 0; out->port_min = 0; out->port_max = 0; out->max_sockets = 0;
    out->data.len = 0; out->data.is_boxed = 0;
    out->data.boxed_words = 0; out->data.packed_data = 0;
    if (root_word == 0ULL || (root_word & 7ULL) != 0ULL) return 0;

    const uint64_t *c = (const uint64_t *)(uintptr_t)root_word;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    out->op = tag;

    if (tag == IXOS_NET_REQ_GET_INFO || tag == IXOS_NET_REQ_QUIT) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->flags = ixos_ixcc_untag_u64(c[1]);
        return 1;
    } else if (tag == IXOS_NET_REQ_TCP_LISTEN) {
        if (scan != 3ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL) {
            return 0;
        }
        out->ip4     = ixos_ixcc_untag_u64(c[1]);
        out->port    = ixos_ixcc_untag_u64(c[2]);
        out->backlog = ixos_ixcc_untag_u64(c[3]);
        return 1;
    } else if (tag == IXOS_NET_REQ_TCP_ACCEPT || tag == IXOS_NET_REQ_CLOSE) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->sock_id = ixos_ixcc_untag_u64(c[1]);
        return 1;
    } else if (tag == IXOS_NET_REQ_TCP_CONNECT || tag == IXOS_NET_REQ_UDP_BIND) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        out->ip4  = ixos_ixcc_untag_u64(c[1]);
        out->port = ixos_ixcc_untag_u64(c[2]);
        return 1;
    } else if (tag == IXOS_NET_REQ_SEND) {
        if (scan != 3ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        out->sock_id = ixos_ixcc_untag_u64(c[1]);
        out->flags   = ixos_ixcc_untag_u64(c[2]);
        return ixos_ixcc_read_bytes_ref(c[3], &out->data);
    } else if (tag == IXOS_NET_REQ_RECV) {
        if (scan != 3ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL) {
            return 0;
        }
        out->sock_id = ixos_ixcc_untag_u64(c[1]);
        out->max_len = ixos_ixcc_untag_u64(c[2]);
        out->flags   = ixos_ixcc_untag_u64(c[3]);
        return 1;
    } else if (tag == IXOS_NET_REQ_UDP_SENDTO) {
        if (scan != 4ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL) {
            return 0;
        }
        out->sock_id = ixos_ixcc_untag_u64(c[1]);
        out->ip4     = ixos_ixcc_untag_u64(c[2]);
        out->port    = ixos_ixcc_untag_u64(c[3]);
        return ixos_ixcc_read_bytes_ref(c[4], &out->data);
    } else if (tag == IXOS_NET_REQ_UDP_RECVFROM) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        out->sock_id = ixos_ixcc_untag_u64(c[1]);
        out->max_len = ixos_ixcc_untag_u64(c[2]);
        return 1;
    } else if (tag == IXOS_NET_REQ_MINT_CAP) {
        if (scan != 4ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL ||
            (c[3] & 1ULL) == 0ULL || (c[4] & 1ULL) == 0ULL) {
            return 0;
        }
        out->allow_mask  = ixos_ixcc_untag_u64(c[1]);
        out->port_min    = ixos_ixcc_untag_u64(c[2]);
        out->port_max    = ixos_ixcc_untag_u64(c[3]);
        out->max_sockets = ixos_ixcc_untag_u64(c[4]);
        return 1;
    } else if (tag == IXOS_NET_REQ_TCP6_LISTEN) {
        if (scan != 6ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL ||
            (c[4] & 1ULL) == 0ULL || (c[5] & 1ULL) == 0ULL || (c[6] & 1ULL) == 0ULL) {
            return 0;
        }
        out->ip6[0]  = ixos_ixcc_untag_u64(c[1]);
        out->ip6[1]  = ixos_ixcc_untag_u64(c[2]);
        out->ip6[2]  = ixos_ixcc_untag_u64(c[3]);
        out->ip6[3]  = ixos_ixcc_untag_u64(c[4]);
        out->port    = ixos_ixcc_untag_u64(c[5]);
        out->backlog = ixos_ixcc_untag_u64(c[6]);
        return 1;
    } else if (tag == IXOS_NET_REQ_TCP6_CONNECT || tag == IXOS_NET_REQ_UDP6_BIND) {
        if (scan != 5ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL ||
            (c[4] & 1ULL) == 0ULL || (c[5] & 1ULL) == 0ULL) {
            return 0;
        }
        out->ip6[0] = ixos_ixcc_untag_u64(c[1]);
        out->ip6[1] = ixos_ixcc_untag_u64(c[2]);
        out->ip6[2] = ixos_ixcc_untag_u64(c[3]);
        out->ip6[3] = ixos_ixcc_untag_u64(c[4]);
        out->port   = ixos_ixcc_untag_u64(c[5]);
        return 1;
    } else if (tag == IXOS_NET_REQ_UDP6_SENDTO) {
        if (scan != 7ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL ||
            (c[4] & 1ULL) == 0ULL || (c[5] & 1ULL) == 0ULL || (c[6] & 1ULL) == 0ULL) {
            return 0;
        }
        out->sock_id = ixos_ixcc_untag_u64(c[1]);
        out->ip6[0]  = ixos_ixcc_untag_u64(c[2]);
        out->ip6[1]  = ixos_ixcc_untag_u64(c[3]);
        out->ip6[2]  = ixos_ixcc_untag_u64(c[4]);
        out->ip6[3]  = ixos_ixcc_untag_u64(c[5]);
        out->port    = ixos_ixcc_untag_u64(c[6]);
        return ixos_ixcc_read_bytes_ref(c[7], &out->data);
    } else if (tag == IXOS_NET_REQ_UDP6_RECVFROM) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        out->sock_id = ixos_ixcc_untag_u64(c[1]);
        out->max_len = ixos_ixcc_untag_u64(c[2]);
        return 1;
    }
    return 0;
}

struct ixos_net_resp_view {
    uint64_t                   tag;
    int64_t                    status; /* 0 on ok*, -errno on err */
    uint64_t                   backend_kind;
    uint64_t                   allow_mask;
    uint64_t                   port_min;
    uint64_t                   port_max;
    uint64_t                   max_sockets;
    uint64_t                   active_sockets;
    uint64_t                   sock_id; /* sockId (OK_SOCKET/OK_SOCKET6) or connId (OK_ACCEPT) */
    uint64_t                   ip4;     /* boundIp4 / peerIp4 / srcIp4 */
    uint64_t                   ip6[4];  /* boundIp6 (OK_SOCKET6) / srcIp6 (OK_DATAGRAM6) */
    uint64_t                   port;    /* boundPort / peerPort / srcPort */
    uint64_t                   written; /* OK_SENT */
    uint64_t                   eof;     /* OK_BYTES */
    uint64_t                   code;    /* OK_UNIT */
    uint64_t                   sub_req_cid;
    uint64_t                   sub_resp_cid;
    struct ixos_ixcc_bytes_ref data;
    uint64_t                   raw_root;
};

static inline int ixos_net_decode_resp(uint64_t root_word, struct ixos_net_resp_view *out) {
    out->tag = 999ULL; out->status = -5;
    out->backend_kind = 0; out->allow_mask = 0;
    out->port_min = 0; out->port_max = 0;
    out->max_sockets = 0; out->active_sockets = 0;
    out->sock_id = 0; out->ip4 = 0;
    out->ip6[0] = 0; out->ip6[1] = 0; out->ip6[2] = 0; out->ip6[3] = 0;
    out->port = 0;
    out->written = 0; out->eof = 0; out->code = 0;
    out->sub_req_cid = 0; out->sub_resp_cid = 0;
    out->data.len = 0; out->data.is_boxed = 0;
    out->data.boxed_words = 0; out->data.packed_data = 0;
    out->raw_root = root_word;
    if (root_word == 0ULL || (root_word & 7ULL) != 0ULL) return 0;

    const uint64_t *c = (const uint64_t *)(uintptr_t)root_word;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    out->tag = tag;

    if (tag == IXOS_NET_RESP_OK_INFO) {
        if (scan != 6ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL ||
            (c[4] & 1ULL) == 0ULL || (c[5] & 1ULL) == 0ULL || (c[6] & 1ULL) == 0ULL) {
            return 0;
        }
        out->status         = 0;
        out->backend_kind   = ixos_ixcc_untag_u64(c[1]);
        out->allow_mask     = ixos_ixcc_untag_u64(c[2]);
        out->port_min       = ixos_ixcc_untag_u64(c[3]);
        out->port_max       = ixos_ixcc_untag_u64(c[4]);
        out->max_sockets    = ixos_ixcc_untag_u64(c[5]);
        out->active_sockets = ixos_ixcc_untag_u64(c[6]);
        return 1;
    } else if (tag == IXOS_NET_RESP_OK_SOCKET || tag == IXOS_NET_RESP_OK_ACCEPT) {
        if (scan != 3ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL) {
            return 0;
        }
        out->status  = 0;
        out->sock_id = ixos_ixcc_untag_u64(c[1]);
        out->ip4     = ixos_ixcc_untag_u64(c[2]);
        out->port    = ixos_ixcc_untag_u64(c[3]);
        return 1;
    } else if (tag == IXOS_NET_RESP_OK_SENT) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->status  = 0;
        out->written = ixos_ixcc_untag_u64(c[1]);
        return 1;
    } else if (tag == IXOS_NET_RESP_OK_BYTES) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL) return 0;
        if (!ixos_ixcc_read_bytes_ref(c[2], &out->data)) return 0;
        out->status = 0;
        out->eof    = ixos_ixcc_untag_u64(c[1]);
        return 1;
    } else if (tag == IXOS_NET_RESP_OK_DATAGRAM) {
        if (scan != 3ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        if (!ixos_ixcc_read_bytes_ref(c[3], &out->data)) return 0;
        out->status = 0;
        out->ip4    = ixos_ixcc_untag_u64(c[1]);
        out->port   = ixos_ixcc_untag_u64(c[2]);
        return 1;
    } else if (tag == IXOS_NET_RESP_OK_SUBCAP) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        out->status       = 0;
        out->sub_req_cid  = ixos_ixcc_untag_u64(c[1]);
        out->sub_resp_cid = ixos_ixcc_untag_u64(c[2]);
        return 1;
    } else if (tag == IXOS_NET_RESP_OK_UNIT) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->status = 0;
        out->code   = ixos_ixcc_untag_u64(c[1]);
        return 1;
    } else if (tag == IXOS_NET_RESP_ERR) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        uint64_t e = ixos_ixcc_untag_u64(c[1]);
        out->status = (e == 0ULL) ? -1 : -(int64_t)e;
        return 1;
    } else if (tag == IXOS_NET_RESP_OK_SOCKET6) {
        if (scan != 6ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL ||
            (c[4] & 1ULL) == 0ULL || (c[5] & 1ULL) == 0ULL || (c[6] & 1ULL) == 0ULL) {
            return 0;
        }
        out->status  = 0;
        out->sock_id = ixos_ixcc_untag_u64(c[1]);
        out->ip6[0]  = ixos_ixcc_untag_u64(c[2]);
        out->ip6[1]  = ixos_ixcc_untag_u64(c[3]);
        out->ip6[2]  = ixos_ixcc_untag_u64(c[4]);
        out->ip6[3]  = ixos_ixcc_untag_u64(c[5]);
        out->port    = ixos_ixcc_untag_u64(c[6]);
        return 1;
    } else if (tag == IXOS_NET_RESP_OK_DATAGRAM6) {
        if (scan != 6ULL ||
            (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL ||
            (c[4] & 1ULL) == 0ULL || (c[5] & 1ULL) == 0ULL) {
            return 0;
        }
        if (!ixos_ixcc_read_bytes_ref(c[6], &out->data)) return 0;
        out->status = 0;
        out->ip6[0] = ixos_ixcc_untag_u64(c[1]);
        out->ip6[1] = ixos_ixcc_untag_u64(c[2]);
        out->ip6[2] = ixos_ixcc_untag_u64(c[3]);
        out->ip6[3] = ixos_ixcc_untag_u64(c[4]);
        out->port   = ixos_ixcc_untag_u64(c[5]);
        return 1;
    }
    return 0;
}

/* ==================== Native `IxCC` Slab Encoders (`NetReq`) ==================== */

static inline int ixos_net_encode_req_get_info(struct ixos_ixcc_builder *b, uint64_t dummy) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_GET_INFO, 1);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(dummy);
    return 1;
}

static inline int ixos_net_encode_req_tcp_listen(struct ixos_ixcc_builder *b,
                                                 uint64_t ip4, uint64_t port, uint64_t backlog) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_TCP_LISTEN, 3);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(ip4);
    r[2] = ixos_ixcc_tag_u64(port);
    r[3] = ixos_ixcc_tag_u64(backlog);
    return 1;
}

static inline int ixos_net_encode_req_tcp_accept(struct ixos_ixcc_builder *b, uint64_t listen_id) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_TCP_ACCEPT, 1);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(listen_id);
    return 1;
}

static inline int ixos_net_encode_req_tcp_connect(struct ixos_ixcc_builder *b,
                                                  uint64_t ip4, uint64_t port) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_TCP_CONNECT, 2);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(ip4);
    r[2] = ixos_ixcc_tag_u64(port);
    return 1;
}

static inline int ixos_net_encode_req_send(struct ixos_ixcc_builder *b,
                                           uint64_t sock_id, uint64_t flags,
                                           const void *data, uint64_t len) {
    if (len > IXOS_NET_MAX_DATA || (len > 0ULL && !data)) return 0;
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_SEND, 3);
    uint64_t  bs = ixos_ixcc_alloc_bytes(b, data, len);
    if (!r || !bs) return 0;
    r[1] = ixos_ixcc_tag_u64(sock_id);
    r[2] = ixos_ixcc_tag_u64(flags);
    r[3] = bs;
    return 1;
}

static inline int ixos_net_encode_req_recv(struct ixos_ixcc_builder *b,
                                           uint64_t sock_id, uint64_t max_len, uint64_t flags) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_RECV, 3);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(sock_id);
    r[2] = ixos_ixcc_tag_u64(max_len);
    r[3] = ixos_ixcc_tag_u64(flags);
    return 1;
}

static inline int ixos_net_encode_req_udp_bind(struct ixos_ixcc_builder *b,
                                               uint64_t ip4, uint64_t port) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_UDP_BIND, 2);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(ip4);
    r[2] = ixos_ixcc_tag_u64(port);
    return 1;
}

static inline int ixos_net_encode_req_udp_sendto(struct ixos_ixcc_builder *b,
                                                 uint64_t sock_id, uint64_t dst_ip4,
                                                 uint64_t dst_port,
                                                 const void *data, uint64_t len) {
    if (len > IXOS_NET_MAX_DATA || (len > 0ULL && !data)) return 0;
    uint64_t *r  = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_UDP_SENDTO, 4);
    uint64_t  bs = ixos_ixcc_alloc_bytes(b, data, len);
    if (!r || !bs) return 0;
    r[1] = ixos_ixcc_tag_u64(sock_id);
    r[2] = ixos_ixcc_tag_u64(dst_ip4);
    r[3] = ixos_ixcc_tag_u64(dst_port);
    r[4] = bs;
    return 1;
}

static inline int ixos_net_encode_req_udp_recvfrom(struct ixos_ixcc_builder *b,
                                                   uint64_t sock_id, uint64_t max_len) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_UDP_RECVFROM, 2);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(sock_id);
    r[2] = ixos_ixcc_tag_u64(max_len);
    return 1;
}

static inline int ixos_net_encode_req_close(struct ixos_ixcc_builder *b, uint64_t sock_id) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_CLOSE, 1);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(sock_id);
    return 1;
}

static inline int ixos_net_encode_req_mint_cap(struct ixos_ixcc_builder *b,
                                               uint64_t allow_mask, uint64_t port_min,
                                               uint64_t port_max, uint64_t max_sockets) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_MINT_CAP, 4);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(allow_mask);
    r[2] = ixos_ixcc_tag_u64(port_min);
    r[3] = ixos_ixcc_tag_u64(port_max);
    r[4] = ixos_ixcc_tag_u64(max_sockets);
    return 1;
}

static inline int ixos_net_encode_req_quit(struct ixos_ixcc_builder *b, uint64_t code) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_QUIT, 1);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(code);
    return 1;
}

static inline int ixos_net_encode_req_tcp6_listen(struct ixos_ixcc_builder *b,
                                                  const uint64_t ip6[4],
                                                  uint64_t port, uint64_t backlog) {
    if (!ip6) return 0;
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_TCP6_LISTEN, 6);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(ip6[0]);
    r[2] = ixos_ixcc_tag_u64(ip6[1]);
    r[3] = ixos_ixcc_tag_u64(ip6[2]);
    r[4] = ixos_ixcc_tag_u64(ip6[3]);
    r[5] = ixos_ixcc_tag_u64(port);
    r[6] = ixos_ixcc_tag_u64(backlog);
    return 1;
}

static inline int ixos_net_encode_req_tcp6_connect(struct ixos_ixcc_builder *b,
                                                   const uint64_t ip6[4], uint64_t port) {
    if (!ip6) return 0;
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_TCP6_CONNECT, 5);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(ip6[0]);
    r[2] = ixos_ixcc_tag_u64(ip6[1]);
    r[3] = ixos_ixcc_tag_u64(ip6[2]);
    r[4] = ixos_ixcc_tag_u64(ip6[3]);
    r[5] = ixos_ixcc_tag_u64(port);
    return 1;
}

static inline int ixos_net_encode_req_udp6_bind(struct ixos_ixcc_builder *b,
                                                const uint64_t ip6[4], uint64_t port) {
    if (!ip6) return 0;
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_UDP6_BIND, 5);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(ip6[0]);
    r[2] = ixos_ixcc_tag_u64(ip6[1]);
    r[3] = ixos_ixcc_tag_u64(ip6[2]);
    r[4] = ixos_ixcc_tag_u64(ip6[3]);
    r[5] = ixos_ixcc_tag_u64(port);
    return 1;
}

static inline int ixos_net_encode_req_udp6_sendto(struct ixos_ixcc_builder *b,
                                                  uint64_t sock_id,
                                                  const uint64_t dst_ip6[4],
                                                  uint64_t dst_port,
                                                  const void *data, uint64_t len) {
    if (!dst_ip6 || len > IXOS_NET_MAX_DATA || (len > 0ULL && !data)) return 0;
    uint64_t *r  = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_UDP6_SENDTO, 7);
    uint64_t  bs = ixos_ixcc_alloc_bytes(b, data, len);
    if (!r || !bs) return 0;
    r[1] = ixos_ixcc_tag_u64(sock_id);
    r[2] = ixos_ixcc_tag_u64(dst_ip6[0]);
    r[3] = ixos_ixcc_tag_u64(dst_ip6[1]);
    r[4] = ixos_ixcc_tag_u64(dst_ip6[2]);
    r[5] = ixos_ixcc_tag_u64(dst_ip6[3]);
    r[6] = ixos_ixcc_tag_u64(dst_port);
    r[7] = bs;
    return 1;
}

static inline int ixos_net_encode_req_udp6_recvfrom(struct ixos_ixcc_builder *b,
                                                    uint64_t sock_id, uint64_t max_len) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_REQ_UDP6_RECVFROM, 2);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(sock_id);
    r[2] = ixos_ixcc_tag_u64(max_len);
    return 1;
}

/* ==================== Native `IxCC` Slab Encoders (`NetResp`) ==================== */

static inline int ixos_net_encode_resp_ok_info(struct ixos_ixcc_builder *b,
                                               uint64_t backend_kind, uint64_t allow_mask,
                                               uint64_t port_min, uint64_t port_max,
                                               uint64_t max_sockets, uint64_t active_sockets) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_INFO, 6);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(backend_kind);
    r[2] = ixos_ixcc_tag_u64(allow_mask);
    r[3] = ixos_ixcc_tag_u64(port_min);
    r[4] = ixos_ixcc_tag_u64(port_max);
    r[5] = ixos_ixcc_tag_u64(max_sockets);
    r[6] = ixos_ixcc_tag_u64(active_sockets);
    return 1;
}

static inline int ixos_net_encode_resp_ok_socket(struct ixos_ixcc_builder *b,
                                                 uint64_t sock_id, uint64_t bound_ip4,
                                                 uint64_t bound_port) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_SOCKET, 3);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(sock_id);
    r[2] = ixos_ixcc_tag_u64(bound_ip4);
    r[3] = ixos_ixcc_tag_u64(bound_port);
    return 1;
}

static inline int ixos_net_encode_resp_ok_accept(struct ixos_ixcc_builder *b,
                                                 uint64_t conn_id, uint64_t peer_ip4,
                                                 uint64_t peer_port) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_ACCEPT, 3);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(conn_id);
    r[2] = ixos_ixcc_tag_u64(peer_ip4);
    r[3] = ixos_ixcc_tag_u64(peer_port);
    return 1;
}

static inline int ixos_net_encode_resp_ok_sent(struct ixos_ixcc_builder *b, uint64_t written) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_SENT, 1);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(written);
    return 1;
}

static inline int ixos_net_encode_resp_ok_bytes(struct ixos_ixcc_builder *b,
                                                uint64_t eof,
                                                const void *data, uint64_t len) {
    if (len > IXOS_NET_MAX_DATA || (len > 0ULL && !data)) return 0;
    uint64_t *r  = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_BYTES, 2);
    uint64_t  bs = ixos_ixcc_alloc_bytes(b, data, len);
    if (!r || !bs) return 0;
    r[1] = ixos_ixcc_tag_u64(eof);
    r[2] = bs;
    return 1;
}

static inline int ixos_net_encode_resp_ok_datagram(struct ixos_ixcc_builder *b,
                                                   uint64_t src_ip4, uint64_t src_port,
                                                   const void *data, uint64_t len) {
    if (len > IXOS_NET_MAX_DATA || (len > 0ULL && !data)) return 0;
    uint64_t *r  = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_DATAGRAM, 3);
    uint64_t  bs = ixos_ixcc_alloc_bytes(b, data, len);
    if (!r || !bs) return 0;
    r[1] = ixos_ixcc_tag_u64(src_ip4);
    r[2] = ixos_ixcc_tag_u64(src_port);
    r[3] = bs;
    return 1;
}

static inline int ixos_net_encode_resp_ok_subcap(struct ixos_ixcc_builder *b,
                                                 uint64_t sub_req_cid, uint64_t sub_resp_cid) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_SUBCAP, 2);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(sub_req_cid);
    r[2] = ixos_ixcc_tag_u64(sub_resp_cid);
    return 1;
}

static inline int ixos_net_encode_resp_ok_unit(struct ixos_ixcc_builder *b, uint64_t code) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_UNIT, 1);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(code);
    return 1;
}

static inline int ixos_net_encode_resp_err(struct ixos_ixcc_builder *b, int64_t err_no) {
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_ERR, 1);
    if (!r) return 0;
    uint64_t code = (err_no < 0) ? (uint64_t)(-err_no) : (uint64_t)err_no;
    if (code == 0ULL) code = 1ULL;
    r[1] = ixos_ixcc_tag_u64(code);
    return 1;
}

static inline int ixos_net_encode_resp_ok_socket6(struct ixos_ixcc_builder *b,
                                                  uint64_t sock_id,
                                                  const uint64_t bound_ip6[4],
                                                  uint64_t bound_port) {
    if (!bound_ip6) return 0;
    uint64_t *r = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_SOCKET6, 6);
    if (!r) return 0;
    r[1] = ixos_ixcc_tag_u64(sock_id);
    r[2] = ixos_ixcc_tag_u64(bound_ip6[0]);
    r[3] = ixos_ixcc_tag_u64(bound_ip6[1]);
    r[4] = ixos_ixcc_tag_u64(bound_ip6[2]);
    r[5] = ixos_ixcc_tag_u64(bound_ip6[3]);
    r[6] = ixos_ixcc_tag_u64(bound_port);
    return 1;
}

static inline int ixos_net_encode_resp_ok_datagram6(struct ixos_ixcc_builder *b,
                                                    const uint64_t src_ip6[4],
                                                    uint64_t src_port,
                                                    const void *data, uint64_t len) {
    if (!src_ip6 || len > IXOS_NET_MAX_DATA || (len > 0ULL && !data)) return 0;
    uint64_t *r  = ixos_ixcc_alloc_ctor(b, IXOS_NET_RESP_OK_DATAGRAM6, 6);
    uint64_t  bs = ixos_ixcc_alloc_bytes(b, data, len);
    if (!r || !bs) return 0;
    r[1] = ixos_ixcc_tag_u64(src_ip6[0]);
    r[2] = ixos_ixcc_tag_u64(src_ip6[1]);
    r[3] = ixos_ixcc_tag_u64(src_ip6[2]);
    r[4] = ixos_ixcc_tag_u64(src_ip6[3]);
    r[5] = ixos_ixcc_tag_u64(src_port);
    r[6] = bs;
    return 1;
}

/* ==================== Client RPC Helper (Native `IxCC` ABI) ==================== */

/* Send an encoded mutable OWNED `NetReq` slab and receive + decode the `PF_R` `NetResp` slab.
 * Caller owns `*out_aid` on return `0` and must call `ixos_drop_arena(*out_aid)` when done. */
static inline int64_t ixos_net_call_slab(uint64_t req_cid, uint64_t resp_cid,
                                         void *req_slab,
                                         struct ixos_net_resp_view *out_resp,
                                         uint64_t *out_aid) {
    int64_t rc = ixos_ipc_send(req_cid, IXOS_MSG_OWNED,
                               (uint64_t)(uintptr_t)req_slab, IXOS_IXCC_ROOT_OFFSET,
                               IXOS_NET_REQ_TYPE);
    if (rc != 0) {
        (void)ixos_slab_free(req_slab);
        return rc;
    }
    struct ixos_msg m;
    m.kind = 0; m.value = 0; m.handle = 0;
    rc = ixos_ipc_recv(resp_cid, 4, &m);
    if (rc != 0) return rc;
    if (m.kind != IXOS_MSG_FROZEN || m.value == 0ULL) {
        if (m.kind == IXOS_MSG_OWNED && m.value != 0ULL) {
            (void)ixos_slab_free((void *)(uintptr_t)(m.value & ~0xFFFFULL));
        }
        return -5;
    }
    if (!ixos_net_decode_resp(m.value, out_resp)) {
        (void)ixos_drop_arena(m.handle);
        return -5;
    }
    *out_aid = m.handle;
    return 0;
}

#endif /* IXOS_NET_ABI_H */

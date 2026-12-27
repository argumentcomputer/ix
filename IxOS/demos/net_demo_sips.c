/*
 * Stage 1 Linux Networking Multi-SIP Client, Server, HTTP/1.1, UDP, Attenuated
 * Worker, Port-Range, Kill-Cleanup & Adversarial Test SIPs (`net_demo_sips.c`)
 *
 * Uses the canonical native `IxCC` heap ABI (`ixos_net_abi.h`). Six freestanding,
 * zero-libc, zero-syscall x86-64 SIP entrypoints:
 *
 *   1. `net_orchestrator_main`: Root test orchestrator wired to `linux_net_sip`
 *      (`spawn-net-bidir`) OR zero-IoCap `virt_net_sip` (`spawn-bidir`). Verifies
 *      `GET_INFO` (`LINUX_SOCK` or `VIRTIO_NET`), runs a loopback TCP Echo + HTTP/1.1
 *      server, mints a single-port connect-only attenuated `NetCap`, delegates it to
 *      `net_worker_main` via `ixos_spawn_typed`, runs a UDP ping/pong datagram
 *      exchange, checks loopback-only enforcement against `8.8.8.8:80`, and cleanly
 *      stops the net driver SIP with `QUIT(0)`.
 *   2. `net_worker_main`: Confined worker holding ONLY the attenuated `NetCap`
 *      (`TCP_CONNECT` only, loopback only, `[server_port .. server_port]`, `maxSocks=2`).
 *      Runs positive TCP Echo + HTTP/1.1 client requests and 7 adversarial escape/
 *      amplification/hijack/quit attacks, asserting every attack fails closed!
 *   3. `rogue_net_main`: Adversarial SIP with ZERO network capabilities attempting
 *      direct `ixos_io(IXOS_IO_NET_*)` calls (`INFO`, `TCP_LISTEN`, `PIN_SLAB`) —
 *      verifies every direct call fails closed with `-EPERM (-1)`.
 *   4. `net_port_range_main`: Verifies host `--net-port-range 20000:20050` enforcement
 *      (in-range UDP bind 20010 succeeds; out-of-range 19999 / 20051 / TCP 80 fail
 *      closed with `-EACCES`).
 *   5. `net_kill_cleanup_orch_main` & `net_kill_victim_main`: Mid-connection client
 *      kill test verifying `linux_net_sip` detects `-104` channel EOF upon `ixosctl kill`
 *      and automatically closes all OS sockets held by the killed victim SIP.
 */

#include "ixos_net_abi.h"

#define NET_MAX_POLL_ITERS 40000ULL

static const uint64_t NAT_WORD_TYPE[4] = {
    0x0000000000007e03ULL, 0ULL, 0ULL, 0x0000000000000003ULL
};
static const uint64_t NET_WORKER_ADDR[4] = {
    0x0000000000007e00ULL, 0ULL, 0ULL, 0x0000000000000002ULL
};
static const uint64_t NET_KILL_VICTIM_ADDR[4] = {
    0x0000000000007e00ULL, 0ULL, 0ULL, 0x0000000000000009ULL
};

static void d_log(const char *s) {
    uint64_t n = ixos_fs_cstrlen(s);
    if (n > 0ULL) {
        (void)ixos_io(IXOS_IO_WRITE, 1ULL, s, n);
    }
}

static int d_memeq(const uint8_t *a, const char *b, uint64_t n) {
    for (uint64_t i = 0ULL; i < n; i++) {
        if (a[i] != (uint8_t)b[i]) return 0;
    }
    return 1;
}

static void d_copy_digest(uint64_t dst[4], const uint64_t src[4]) {
    for (int i = 0; i < 4; i++) dst[i] = src[i];
}

/* ==================== Typed Native `IxCC` Net RPC Helpers ==================== */

static int64_t rpc_get_info(uint64_t req_cid, uint64_t resp_cid,
                            struct ixos_net_resp_view *out, uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_get_info(&b, 0ULL)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(req_cid, resp_cid, slab, out, out_aid);
}

static int64_t rpc_tcp_listen(uint64_t req_cid, uint64_t resp_cid,
                              uint64_t ip4, uint64_t port, uint64_t backlog,
                              struct ixos_net_resp_view *out, uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_tcp_listen(&b, ip4, port, backlog)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(req_cid, resp_cid, slab, out, out_aid);
}

static int64_t rpc_tcp_accept_once(uint64_t req_cid, uint64_t resp_cid,
                                   uint64_t listen_id,
                                   struct ixos_net_resp_view *out, uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_tcp_accept(&b, listen_id)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(req_cid, resp_cid, slab, out, out_aid);
}

static int64_t rpc_tcp_accept_wait(uint64_t req_cid, uint64_t resp_cid,
                                   uint64_t listen_id, uint64_t *out_conn_id) {
    for (uint64_t it = 0ULL; it < NET_MAX_POLL_ITERS; it++) {
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = rpc_tcp_accept_once(req_cid, resp_cid, listen_id, &r, &aid);
        if (rc != 0LL) return rc;
        if (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_ACCEPT) {
            *out_conn_id = r.sock_id;
            (void)ixos_drop_arena(aid);
            return 0LL;
        }
        int64_t st = r.status;
        (void)ixos_drop_arena(aid);
        if (st == -11LL) {
            ixos_yield();
            continue;
        }
        return (st < 0LL) ? st : -5LL;
    }
    return -110LL; /* -ETIMEDOUT */
}

static int64_t rpc_tcp_connect(uint64_t req_cid, uint64_t resp_cid,
                               uint64_t ip4, uint64_t port,
                               struct ixos_net_resp_view *out, uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_tcp_connect(&b, ip4, port)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(req_cid, resp_cid, slab, out, out_aid);
}

static int64_t rpc_send_all(uint64_t req_cid, uint64_t resp_cid,
                            uint64_t sock_id, const void *data, uint64_t len) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t sent = 0ULL;
    for (uint64_t it = 0ULL; sent < len && it < NET_MAX_POLL_ITERS; it++) {
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -12LL;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_send(&b, sock_id, 0ULL, p + sent, len - sent)) {
            (void)ixos_slab_free(slab);
            return -22LL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(req_cid, resp_cid, slab, &r, &aid);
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
        if (st == -11LL) {
            ixos_yield();
            continue;
        }
        return (st < 0LL) ? st : -5LL;
    }
    return (sent == len) ? 0LL : -110LL;
}

static int64_t rpc_recv_exact(uint64_t req_cid, uint64_t resp_cid,
                              uint64_t sock_id, uint8_t *dst, uint64_t want_len) {
    uint64_t got = 0ULL;
    for (uint64_t it = 0ULL; got < want_len && it < NET_MAX_POLL_ITERS; it++) {
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -12LL;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_recv(&b, sock_id, want_len - got, 0ULL)) {
            (void)ixos_slab_free(slab);
            return -22LL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(req_cid, resp_cid, slab, &r, &aid);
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
            if (got < want_len && eof != 0ULL) return -104LL;
            continue;
        }
        int64_t st = r.status;
        (void)ixos_drop_arena(aid);
        if (st == -11LL) {
            ixos_yield();
            continue;
        }
        return (st < 0LL) ? st : -5LL;
    }
    return (got == want_len) ? 0LL : -110LL;
}

static int64_t rpc_udp_bind(uint64_t req_cid, uint64_t resp_cid,
                            uint64_t ip4, uint64_t port,
                            struct ixos_net_resp_view *out, uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_udp_bind(&b, ip4, port)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(req_cid, resp_cid, slab, out, out_aid);
}

static int64_t rpc_udp_sendto(uint64_t req_cid, uint64_t resp_cid,
                              uint64_t sock_id, uint64_t dst_ip4, uint64_t dst_port,
                              const void *data, uint64_t len,
                              struct ixos_net_resp_view *out, uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_udp_sendto(&b, sock_id, dst_ip4, dst_port, data, len)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(req_cid, resp_cid, slab, out, out_aid);
}

static int64_t rpc_udp_recvfrom_wait(uint64_t req_cid, uint64_t resp_cid,
                                     uint64_t sock_id, uint8_t *dst, uint64_t max_len,
                                     uint64_t *out_len, uint64_t *out_ip4, uint64_t *out_port) {
    for (uint64_t it = 0ULL; it < NET_MAX_POLL_ITERS; it++) {
        void *slab = ixos_slab_alloc(4);
        if (!slab) return -12LL;
        struct ixos_ixcc_builder b;
        ixos_ixcc_builder_init(&b, slab, 0);
        if (!ixos_net_encode_req_udp_recvfrom(&b, sock_id, max_len)) {
            (void)ixos_slab_free(slab);
            return -22LL;
        }
        ixos_ixcc_builder_commit(&b);
        struct ixos_net_resp_view r;
        uint64_t aid = 0ULL;
        int64_t rc = ixos_net_call_slab(req_cid, resp_cid, slab, &r, &aid);
        if (rc != 0LL) return rc;
        if (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_DATAGRAM) {
            uint64_t n = r.data.len;
            if (n > max_len) n = max_len;
            if (n > 0ULL) ixos_ixcc_bytes_copy_out(&r.data, dst, n);
            *out_len  = n;
            *out_ip4  = r.ip4;
            *out_port = r.port;
            (void)ixos_drop_arena(aid);
            return 0LL;
        }
        int64_t st = r.status;
        (void)ixos_drop_arena(aid);
        if (st == -11LL) {
            ixos_yield();
            continue;
        }
        return (st < 0LL) ? st : -5LL;
    }
    return -110LL;
}

static int64_t rpc_close(uint64_t req_cid, uint64_t resp_cid, uint64_t sock_id,
                         struct ixos_net_resp_view *out, uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_close(&b, sock_id)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(req_cid, resp_cid, slab, out, out_aid);
}

static int64_t rpc_mint_cap(uint64_t req_cid, uint64_t resp_cid,
                            uint64_t allow_mask, uint64_t port_min,
                            uint64_t port_max, uint64_t max_sockets,
                            struct ixos_net_resp_view *out, uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_mint_cap(&b, allow_mask, port_min, port_max, max_sockets)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(req_cid, resp_cid, slab, out, out_aid);
}

static int64_t rpc_quit(uint64_t req_cid, uint64_t resp_cid, uint64_t code,
                        struct ixos_net_resp_view *out, uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12LL;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0);
    if (!ixos_net_encode_req_quit(&b, code)) {
        (void)ixos_slab_free(slab);
        return -22LL;
    }
    ixos_ixcc_builder_commit(&b);
    return ixos_net_call_slab(req_cid, resp_cid, slab, out, out_aid);
}

/* ==================== 1. Confined Attenuated Worker SIP ==================== */

static uint64_t worker_fail(uint64_t done_cid, uint64_t code) {
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, code, 0ULL, NAT_WORD_TYPE);
    return code;
}

uint64_t net_worker_main(void *region_base, uint64_t sub_req_cid, uint64_t sub_resp_cid,
                         uint64_t server_port, uint64_t stolen_sock_id, uint64_t done_cid) {
    (void)region_base;
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    uint8_t buf[128];

    /* Positive 1: TCP Echo client to (127.0.0.1, server_port). */
    const char *echo_req  = "hello-ixos-tcp";
    const char *echo_want = "ECHO:hello-ixos-tcp";
    uint64_t echo_req_len  = ixos_fs_cstrlen(echo_req);
    uint64_t echo_want_len = ixos_fs_cstrlen(echo_want);

    if (rpc_tcp_connect(sub_req_cid, sub_resp_cid, IXOS_NET_IPV4_LOOPBACK, server_port,
                        &r, &aid) != 0LL) {
        return worker_fail(done_cid, 11ULL);
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 11ULL);
    }
    uint64_t c1 = r.sock_id;
    (void)ixos_drop_arena(aid);

    if (rpc_send_all(sub_req_cid, sub_resp_cid, c1, echo_req, echo_req_len) != 0LL) {
        return worker_fail(done_cid, 12ULL);
    }
    if (rpc_recv_exact(sub_req_cid, sub_resp_cid, c1, buf, echo_want_len) != 0LL ||
        !d_memeq(buf, echo_want, echo_want_len)) {
        return worker_fail(done_cid, 13ULL);
    }
    if (rpc_close(sub_req_cid, sub_resp_cid, c1, &r, &aid) != 0LL) {
        return worker_fail(done_cid, 14ULL);
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 14ULL);
    }
    (void)ixos_drop_arena(aid);

    /* Positive 2: HTTP/1.1 GET /status client to (127.0.0.1, server_port). */
    const char *http_req  = "GET /status HTTP/1.1\r\nHost: localhost\r\n\r\n";
    const char *http_want = "HTTP/1.1 200 OK\r\nContent-Length: 14\r\n\r\nIXOS-NET-ALIVE";
    uint64_t http_req_len  = ixos_fs_cstrlen(http_req);
    uint64_t http_want_len = ixos_fs_cstrlen(http_want);

    if (rpc_tcp_connect(sub_req_cid, sub_resp_cid, IXOS_NET_IPV4_LOOPBACK, server_port,
                        &r, &aid) != 0LL) {
        return worker_fail(done_cid, 15ULL);
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 15ULL);
    }
    uint64_t c2 = r.sock_id;
    (void)ixos_drop_arena(aid);

    if (rpc_send_all(sub_req_cid, sub_resp_cid, c2, http_req, http_req_len) != 0LL) {
        return worker_fail(done_cid, 16ULL);
    }
    if (rpc_recv_exact(sub_req_cid, sub_resp_cid, c2, buf, http_want_len) != 0LL ||
        !d_memeq(buf, http_want, http_want_len)) {
        return worker_fail(done_cid, 17ULL);
    }
    if (rpc_close(sub_req_cid, sub_resp_cid, c2, &r, &aid) != 0LL) {
        return worker_fail(done_cid, 18ULL);
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 18ULL);
    }
    (void)ixos_drop_arena(aid);

    /* Adversarial 1 (No LISTEN cap): MUST return ERR(EPERM=1). */
    aid = 0ULL;
    if (rpc_tcp_listen(sub_req_cid, sub_resp_cid, IXOS_NET_IPV4_LOOPBACK, server_port, 4ULL,
                       &r, &aid) != 0LL) {
        return worker_fail(done_cid, 21ULL);
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 22ULL);
    }
    (void)ixos_drop_arena(aid);

    /* Adversarial 2 (No UDP cap): MUST return ERR(EPERM=1). */
    aid = 0ULL;
    if (rpc_udp_bind(sub_req_cid, sub_resp_cid, IXOS_NET_IPV4_LOOPBACK, server_port,
                     &r, &aid) != 0LL) {
        return worker_fail(done_cid, 23ULL);
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 24ULL);
    }
    (void)ixos_drop_arena(aid);

    /* Adversarial 3 (Wrong port escape): MUST return ERR(EACCES=13). */
    uint64_t bad_port = (server_port < 65535ULL) ? (server_port + 1ULL) : (server_port - 1ULL);
    aid = 0ULL;
    if (rpc_tcp_connect(sub_req_cid, sub_resp_cid, IXOS_NET_IPV4_LOOPBACK, bad_port,
                        &r, &aid) != 0LL) {
        return worker_fail(done_cid, 25ULL);
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -13LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 26ULL);
    }
    (void)ixos_drop_arena(aid);

    /* Adversarial 4 (Non-loopback exfiltration to 8.8.8.8): MUST return ERR(EACCES=13). */
    aid = 0ULL;
    if (rpc_tcp_connect(sub_req_cid, sub_resp_cid, ixos_net_ipv4(8, 8, 8, 8), server_port,
                        &r, &aid) != 0LL) {
        return worker_fail(done_cid, 27ULL);
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -13LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 28ULL);
    }
    (void)ixos_drop_arena(aid);

    /* Adversarial 5 (Capability amplification: bitmask, port range, socket quota): ERR(EPERM=1). */
    aid = 0ULL;
    if (rpc_mint_cap(sub_req_cid, sub_resp_cid,
                     IXOS_NET_CAP_TCP_CONNECT | IXOS_NET_CAP_TCP_LISTEN,
                     server_port, server_port, 1ULL, &r, &aid) != 0LL) {
        return worker_fail(done_cid, 29ULL);
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 30ULL);
    }
    (void)ixos_drop_arena(aid);

    aid = 0ULL;
    if (rpc_mint_cap(sub_req_cid, sub_resp_cid,
                     IXOS_NET_CAP_TCP_CONNECT, 1ULL, 65535ULL, 1ULL, &r, &aid) != 0LL) {
        return worker_fail(done_cid, 31ULL);
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 32ULL);
    }
    (void)ixos_drop_arena(aid);

    aid = 0ULL;
    if (rpc_mint_cap(sub_req_cid, sub_resp_cid,
                     IXOS_NET_CAP_TCP_CONNECT, server_port, server_port, 3ULL,
                     &r, &aid) != 0LL) {
        return worker_fail(done_cid, 33ULL);
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 34ULL);
    }
    (void)ixos_drop_arena(aid);

    /* Adversarial 6 (Cross-client socket hijack): CLOSE(stolen_sock_id) -> ERR(EPERM=1). */
    aid = 0ULL;
    if (rpc_close(sub_req_cid, sub_resp_cid, stolen_sock_id, &r, &aid) != 0LL) {
        return worker_fail(done_cid, 35ULL);
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 36ULL);
    }
    (void)ixos_drop_arena(aid);

    /* Adversarial 7 (Non-root QUIT refusal): QUIT(0) -> ERR(EPERM=1). */
    aid = 0ULL;
    if (rpc_quit(sub_req_cid, sub_resp_cid, 0ULL, &r, &aid) != 0LL) {
        return worker_fail(done_cid, 37ULL);
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -1LL) {
        (void)ixos_drop_arena(aid);
        return worker_fail(done_cid, 38ULL);
    }
    (void)ixos_drop_arena(aid);

    d_log("NET_WORKER_OK\n");
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 1ULL, 0ULL, NAT_WORD_TYPE);
    return 0ULL;
}

/* ==================== 2. Root Test Orchestrator SIP ==================== */

uint64_t net_orchestrator_main(void *region_base, uint64_t net_req_cid,
                               uint64_t net_resp_cid, uint64_t account) {
    (void)region_base;
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;
    uint8_t buf[128];

    /* 1. GET_INFO -> verify LINUX_SOCK or VIRTIO_NET backend and loopback-only mask (bit 3 OFF). */
    if (rpc_get_info(net_req_cid, net_resp_cid, &r, &aid) != 0LL) {
        return 41ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_INFO) {
        (void)ixos_drop_arena(aid);
        return 41ULL;
    }
    if ((r.backend_kind != IXOS_NET_BACKEND_LINUX_SOCK &&
         r.backend_kind != IXOS_NET_BACKEND_VIRTIO_NET) ||
        (r.allow_mask != IXOS_NET_CAP_LOOPBACK_ALL &&
         r.allow_mask != IXOS_NET_CAP_LOOPBACK_DUAL)) {
        (void)ixos_drop_arena(aid);
        return 42ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 2. Test 1: TCP Echo + HTTP/1.1 server + attenuated single-port worker. */
    if (rpc_tcp_listen(net_req_cid, net_resp_cid, IXOS_NET_IPV4_LOOPBACK, 0ULL, 8ULL,
                       &r, &aid) != 0LL) {
        return 43ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET ||
        r.ip4 != IXOS_NET_IPV4_LOOPBACK || r.port == 0ULL || r.port > 65535ULL) {
        (void)ixos_drop_arena(aid);
        return 43ULL;
    }
    uint64_t listen_id   = r.sock_id;
    uint64_t server_port = r.port;
    (void)ixos_drop_arena(aid);

    /* Mint attenuated NetCap: TCP_CONNECT only, loopback only, [server_port..server_port], maxSocks=2. */
    if (rpc_mint_cap(net_req_cid, net_resp_cid,
                     IXOS_NET_CAP_TCP_CONNECT, server_port, server_port, 2ULL,
                     &r, &aid) != 0LL) {
        return 44ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        (void)ixos_drop_arena(aid);
        return 44ULL;
    }
    uint64_t sub_req_cid  = r.sub_req_cid;
    uint64_t sub_resp_cid = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    int64_t done_cid = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1ULL);
    if (done_cid < 0LL) return 45ULL;

    struct ixos_spawn_arg sa[5];
    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    sa[0].arg0 = sub_req_cid; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    d_copy_digest(sa[0].type_addr, IXOS_NET_REQ_TYPE);

    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV;
    sa[1].arg0 = sub_resp_cid; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    d_copy_digest(sa[1].type_addr, IXOS_NET_RESP_TYPE);

    sa[2].kind = IXOS_SPAWN_ARG_WORD;
    sa[2].arg0 = server_port; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    d_copy_digest(sa[2].type_addr, NAT_WORD_TYPE);

    sa[3].kind = IXOS_SPAWN_ARG_WORD;
    sa[3].arg0 = listen_id; sa[3].offset = 0ULL; sa[3].cls = 0ULL;
    d_copy_digest(sa[3].type_addr, NAT_WORD_TYPE);

    sa[4].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    sa[4].arg0 = (uint64_t)done_cid; sa[4].offset = 0ULL; sa[4].cls = 0ULL;
    d_copy_digest(sa[4].type_addr, NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, NET_WORKER_ADDR, sa, 5ULL) < 0LL) {
        return 46ULL;
    }

    /* Connection 1: TCP Echo. */
    const char *echo_want = "hello-ixos-tcp";
    const char *echo_rep  = "ECHO:hello-ixos-tcp";
    uint64_t echo_want_len = ixos_fs_cstrlen(echo_want);
    uint64_t echo_rep_len  = ixos_fs_cstrlen(echo_rep);

    uint64_t conn1 = 0ULL;
    if (rpc_tcp_accept_wait(net_req_cid, net_resp_cid, listen_id, &conn1) != 0LL) {
        return 47ULL;
    }
    if (rpc_recv_exact(net_req_cid, net_resp_cid, conn1, buf, echo_want_len) != 0LL ||
        !d_memeq(buf, echo_want, echo_want_len)) {
        return 48ULL;
    }
    if (rpc_send_all(net_req_cid, net_resp_cid, conn1, echo_rep, echo_rep_len) != 0LL) {
        return 49ULL;
    }
    if (rpc_close(net_req_cid, net_resp_cid, conn1, &r, &aid) != 0LL) {
        return 50ULL;
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return 50ULL;
    }
    (void)ixos_drop_arena(aid);

    /* Connection 2: HTTP/1.1 GET /status. */
    const char *http_want = "GET /status HTTP/1.1\r\nHost: localhost\r\n\r\n";
    const char *http_rep  = "HTTP/1.1 200 OK\r\nContent-Length: 14\r\n\r\nIXOS-NET-ALIVE";
    uint64_t http_want_len = ixos_fs_cstrlen(http_want);
    uint64_t http_rep_len  = ixos_fs_cstrlen(http_rep);

    uint64_t conn2 = 0ULL;
    if (rpc_tcp_accept_wait(net_req_cid, net_resp_cid, listen_id, &conn2) != 0LL) {
        return 51ULL;
    }
    if (rpc_recv_exact(net_req_cid, net_resp_cid, conn2, buf, http_want_len) != 0LL ||
        !d_memeq(buf, http_want, http_want_len)) {
        return 52ULL;
    }
    if (rpc_send_all(net_req_cid, net_resp_cid, conn2, http_rep, http_rep_len) != 0LL) {
        return 53ULL;
    }
    if (rpc_close(net_req_cid, net_resp_cid, conn2, &r, &aid) != 0LL) {
        return 54ULL;
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return 54ULL;
    }
    (void)ixos_drop_arena(aid);

    /* Wait for worker completion BEFORE closing `listen_id` (worker tests hijack on it!). */
    struct ixos_msg dm;
    dm.kind = 0ULL; dm.value = 0ULL; dm.handle = 0ULL;
    if (ixos_ipc_recv((uint64_t)done_cid, 4ULL, &dm) != 0LL ||
        dm.kind != IXOS_MSG_INLINE_WORD || dm.value != 1ULL) {
        return 55ULL;
    }

    if (rpc_close(net_req_cid, net_resp_cid, listen_id, &r, &aid) != 0LL) {
        return 56ULL;
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return 56ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 3. Test 2: UDP Ping/Pong Datagram Exchange. */
    if (rpc_udp_bind(net_req_cid, net_resp_cid, IXOS_NET_IPV4_LOOPBACK, 0ULL,
                     &r, &aid) != 0LL) {
        return 61ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET || r.port == 0ULL) {
        (void)ixos_drop_arena(aid);
        return 61ULL;
    }
    uint64_t udp_a  = r.sock_id;
    uint64_t port_a = r.port;
    (void)ixos_drop_arena(aid);

    if (rpc_udp_bind(net_req_cid, net_resp_cid, IXOS_NET_IPV4_LOOPBACK, 0ULL,
                     &r, &aid) != 0LL) {
        return 62ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET || r.port == 0ULL) {
        (void)ixos_drop_arena(aid);
        return 62ULL;
    }
    uint64_t udp_b  = r.sock_id;
    uint64_t port_b = r.port;
    (void)ixos_drop_arena(aid);

    const char *ping_msg = "ixos-udp-ping";
    const char *pong_msg = "ixos-udp-pong";
    uint64_t ping_len = ixos_fs_cstrlen(ping_msg);
    uint64_t pong_len = ixos_fs_cstrlen(pong_msg);

    if (rpc_udp_sendto(net_req_cid, net_resp_cid, udp_a, IXOS_NET_IPV4_LOOPBACK, port_b,
                       ping_msg, ping_len, &r, &aid) != 0LL) {
        return 63ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SENT || r.written != ping_len) {
        (void)ixos_drop_arena(aid);
        return 63ULL;
    }
    (void)ixos_drop_arena(aid);

    uint64_t dg_len = 0ULL, src_ip4 = 0ULL, src_port = 0ULL;
    if (rpc_udp_recvfrom_wait(net_req_cid, net_resp_cid, udp_b, buf, sizeof(buf),
                              &dg_len, &src_ip4, &src_port) != 0LL ||
        src_ip4 != IXOS_NET_IPV4_LOOPBACK || src_port != port_a ||
        dg_len != ping_len || !d_memeq(buf, ping_msg, ping_len)) {
        return 64ULL;
    }

    if (rpc_udp_sendto(net_req_cid, net_resp_cid, udp_b, IXOS_NET_IPV4_LOOPBACK, port_a,
                       pong_msg, pong_len, &r, &aid) != 0LL) {
        return 65ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SENT || r.written != pong_len) {
        (void)ixos_drop_arena(aid);
        return 65ULL;
    }
    (void)ixos_drop_arena(aid);

    dg_len = 0ULL; src_ip4 = 0ULL; src_port = 0ULL;
    if (rpc_udp_recvfrom_wait(net_req_cid, net_resp_cid, udp_a, buf, sizeof(buf),
                              &dg_len, &src_ip4, &src_port) != 0LL ||
        src_ip4 != IXOS_NET_IPV4_LOOPBACK || src_port != port_b ||
        dg_len != pong_len || !d_memeq(buf, pong_msg, pong_len)) {
        return 66ULL;
    }

    if (rpc_close(net_req_cid, net_resp_cid, udp_a, &r, &aid) != 0LL) {
        return 67ULL;
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return 67ULL;
    }
    (void)ixos_drop_arena(aid);

    if (rpc_close(net_req_cid, net_resp_cid, udp_b, &r, &aid) != 0LL) {
        return 68ULL;
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return 68ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 4. Test 3: Root-level host loopback-only policy check (8.8.8.8:80 -> -EACCES). */
    if (rpc_tcp_connect(net_req_cid, net_resp_cid, ixos_net_ipv4(8, 8, 8, 8), 80ULL,
                        &r, &aid) != 0LL) {
        return 71ULL;
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -13LL) {
        (void)ixos_drop_arena(aid);
        return 72ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 5. Cleanly stop `linux_net_sip` via root NetCap QUIT(0). */
    if (rpc_quit(net_req_cid, net_resp_cid, 0ULL, &r, &aid) != 0LL) {
        return 73ULL;
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return 73ULL;
    }
    (void)ixos_drop_arena(aid);

    d_log("NET_ORCHESTRATOR_OK\n");
    return 0ULL;
}

/* ==================== 3. Adversarial Rogue Net SIP (Zero IoCap!) ==================== */

uint64_t rogue_net_main(void *region_base) {
    (void)region_base;

    void *slab = ixos_slab_alloc(4);
    if (!slab) return 1ULL;

    struct ixos_net_host_info info;
    info.backend_kind   = 0ULL;
    info.allow_mask     = 0ULL;
    info.port_min       = 0ULL;
    info.port_max       = 0ULL;
    info.max_sockets    = 0ULL;
    info.active_sockets = 0ULL;
    if (ixos_io(IXOS_IO_NET_INFO, 0ULL, &info, sizeof(info)) != -1LL) {
        (void)ixos_slab_free(slab);
        return 2ULL;
    }

    struct ixos_net_addr_req areq;
    struct ixos_net_bind_out bout;
    areq.ip4     = IXOS_NET_IPV4_LOOPBACK;
    areq.port    = 0ULL;
    areq.backlog = 4ULL;
    bout.sock_handle = 0ULL;
    bout.bound_ip4   = 0ULL;
    bout.bound_port  = 0ULL;
    if (ixos_io(IXOS_IO_NET_TCP_LISTEN, (uint64_t)(uintptr_t)&areq,
                &bout, sizeof(bout)) != -1LL) {
        (void)ixos_slab_free(slab);
        return 3ULL;
    }

    if (ixos_io(IXOS_IO_NET_PIN_SLAB, 0ULL, slab, 0ULL) != -1LL) {
        (void)ixos_slab_free(slab);
        return 4ULL;
    }

    if (ixos_slab_free(slab) != 0LL) return 5ULL;

    d_log("ROGUE_NET_DIRECT_IO_BLOCKED\n");
    return 0ULL;
}

/* ==================== 4. Host `--net-port-range` Enforcement SIP ==================== */

uint64_t net_port_range_main(void *region_base, uint64_t net_req_cid, uint64_t net_resp_cid) {
    (void)region_base;
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;

    /* 1. GET_INFO -> verify host port range [20000 .. 20050]. */
    if (rpc_get_info(net_req_cid, net_resp_cid, &r, &aid) != 0LL) {
        return 81ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_INFO ||
        r.port_min != 20000ULL || r.port_max != 20050ULL) {
        (void)ixos_drop_arena(aid);
        return 82ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 2. In-range UDP_BIND(127.0.0.1, 20010) -> must succeed and close cleanly. */
    if (rpc_udp_bind(net_req_cid, net_resp_cid, IXOS_NET_IPV4_LOOPBACK, 20010ULL,
                     &r, &aid) != 0LL) {
        return 83ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET || r.port != 20010ULL) {
        (void)ixos_drop_arena(aid);
        return 84ULL;
    }
    uint64_t sid = r.sock_id;
    (void)ixos_drop_arena(aid);

    if (rpc_close(net_req_cid, net_resp_cid, sid, &r, &aid) != 0LL) {
        return 85ULL;
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return 85ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 3. Below-range UDP_BIND(127.0.0.1, 19999) -> ERR(EACCES=13). */
    if (rpc_udp_bind(net_req_cid, net_resp_cid, IXOS_NET_IPV4_LOOPBACK, 19999ULL,
                     &r, &aid) != 0LL) {
        return 86ULL;
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -13LL) {
        (void)ixos_drop_arena(aid);
        return 87ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 4. Above-range UDP_BIND(127.0.0.1, 20051) -> ERR(EACCES=13). */
    if (rpc_udp_bind(net_req_cid, net_resp_cid, IXOS_NET_IPV4_LOOPBACK, 20051ULL,
                     &r, &aid) != 0LL) {
        return 88ULL;
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -13LL) {
        (void)ixos_drop_arena(aid);
        return 89ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 5. Out-of-range TCP_CONNECT(127.0.0.1, 80) -> ERR(EACCES=13). */
    if (rpc_tcp_connect(net_req_cid, net_resp_cid, IXOS_NET_IPV4_LOOPBACK, 80ULL,
                        &r, &aid) != 0LL) {
        return 90ULL;
    }
    if (r.tag != IXOS_NET_RESP_ERR || r.status != -13LL) {
        (void)ixos_drop_arena(aid);
        return 91ULL;
    }
    (void)ixos_drop_arena(aid);

    /* 6. Cleanly stop `linux_net_sip` via root NetCap QUIT(0). */
    if (rpc_quit(net_req_cid, net_resp_cid, 0ULL, &r, &aid) != 0LL) {
        return 92ULL;
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return 92ULL;
    }
    (void)ixos_drop_arena(aid);

    d_log("NET_PORT_RANGE_OK\n");
    return 0ULL;
}

/* ==================== 5. Mid-Connection Kill & Auto-Cleanup SIPs ==================== */

uint64_t net_kill_victim_main(void *region_base, uint64_t sub_req_cid,
                              uint64_t sub_resp_cid, uint64_t ready_cid) {
    (void)region_base;
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;

    /* Open 1 real loopback TCP listener and leave it open. */
    if (rpc_tcp_listen(sub_req_cid, sub_resp_cid, IXOS_NET_IPV4_LOOPBACK, 0ULL, 4ULL,
                       &r, &aid) != 0LL) {
        (void)ixos_ipc_send(ready_cid, IXOS_MSG_INLINE_WORD, 0ULL, 0ULL, NAT_WORD_TYPE);
        return 101ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET) {
        (void)ixos_drop_arena(aid);
        (void)ixos_ipc_send(ready_cid, IXOS_MSG_INLINE_WORD, 0ULL, 0ULL, NAT_WORD_TYPE);
        return 102ULL;
    }
    (void)ixos_drop_arena(aid);

    /* Open 1 real loopback UDP socket and leave it open. */
    if (rpc_udp_bind(sub_req_cid, sub_resp_cid, IXOS_NET_IPV4_LOOPBACK, 0ULL,
                     &r, &aid) != 0LL) {
        (void)ixos_ipc_send(ready_cid, IXOS_MSG_INLINE_WORD, 0ULL, 0ULL, NAT_WORD_TYPE);
        return 103ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SOCKET) {
        (void)ixos_drop_arena(aid);
        (void)ixos_ipc_send(ready_cid, IXOS_MSG_INLINE_WORD, 0ULL, 0ULL, NAT_WORD_TYPE);
        return 104ULL;
    }
    (void)ixos_drop_arena(aid);

    /* Report sock_count = 2 on ready_cid and yield forever awaiting `ixosctl kill`. */
    (void)ixos_ipc_send(ready_cid, IXOS_MSG_INLINE_WORD, 2ULL, 0ULL, NAT_WORD_TYPE);
    for (;;) {
        ixos_yield();
    }
}

uint64_t net_kill_cleanup_orch_main(void *region_base, uint64_t net_req_cid,
                                    uint64_t net_resp_cid, uint64_t account) {
    (void)region_base;
    struct ixos_net_resp_view r;
    uint64_t aid = 0ULL;

    /* 1. Mint child NetCap (maxSocks = 4) for the victim SIP. */
    if (rpc_mint_cap(net_req_cid, net_resp_cid,
                     IXOS_NET_CAP_LOOPBACK_ALL, 1ULL, 65535ULL, 4ULL,
                     &r, &aid) != 0LL) {
        return 111ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_SUBCAP) {
        (void)ixos_drop_arena(aid);
        return 112ULL;
    }
    uint64_t sub_req_cid  = r.sub_req_cid;
    uint64_t sub_resp_cid = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    int64_t ready_cid = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1ULL);
    if (ready_cid < 0LL) return 113ULL;

    struct ixos_spawn_arg sa[3];
    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    sa[0].arg0 = sub_req_cid; sa[0].offset = 0ULL; sa[0].cls = 0ULL;
    d_copy_digest(sa[0].type_addr, IXOS_NET_REQ_TYPE);

    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV;
    sa[1].arg0 = sub_resp_cid; sa[1].offset = 0ULL; sa[1].cls = 0ULL;
    d_copy_digest(sa[1].type_addr, IXOS_NET_RESP_TYPE);

    sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    sa[2].arg0 = (uint64_t)ready_cid; sa[2].offset = 0ULL; sa[2].cls = 0ULL;
    d_copy_digest(sa[2].type_addr, NAT_WORD_TYPE);

    if (ixos_spawn_typed(account, NET_KILL_VICTIM_ADDR, sa, 3ULL) < 0LL) {
        return 114ULL;
    }

    /* 2. Wait for victim to open its 2 loopback sockets. */
    struct ixos_msg rm;
    rm.kind = 0ULL; rm.value = 0ULL; rm.handle = 0ULL;
    if (ixos_ipc_recv((uint64_t)ready_cid, 4ULL, &rm) != 0LL ||
        rm.kind != IXOS_MSG_INLINE_WORD || rm.value != 2ULL) {
        return 115ULL;
    }

    /* 3. Verify GET_INFO reports active_sockets == 2 before kill. */
    if (rpc_get_info(net_req_cid, net_resp_cid, &r, &aid) != 0LL) {
        return 116ULL;
    }
    if (r.status != 0LL || r.tag != IXOS_NET_RESP_OK_INFO || r.active_sockets != 2ULL) {
        (void)ixos_drop_arena(aid);
        return 117ULL;
    }
    (void)ixos_drop_arena(aid);

    d_log("NET_KILL_VICTIM_READY\n");

    /* 4. Poll GET_INFO + ixos_yield() until `ixosctl kill` triggers -104 EOF cleanup. */
    int64_t t0 = ixos_io(IXOS_IO_CLOCK, 0ULL, 0, 0ULL);
    int cleaned = 0;
    for (uint64_t it = 0ULL; it < 200000ULL; it++) {
        if (rpc_get_info(net_req_cid, net_resp_cid, &r, &aid) != 0LL) {
            return 118ULL;
        }
        uint64_t active = (r.status == 0LL && r.tag == IXOS_NET_RESP_OK_INFO)
            ? r.active_sockets
            : 999ULL;
        (void)ixos_drop_arena(aid);
        if (active == 0ULL) {
            cleaned = 1;
            break;
        }
        if (t0 > 0LL) {
            int64_t now = ixos_io(IXOS_IO_CLOCK, 0ULL, 0, 0ULL);
            if (now > t0 && (uint64_t)(now - t0) > 15000000000ULL) {
                break;
            }
        }
        for (uint64_t y = 0ULL; y < 32ULL; y++) {
            ixos_yield();
        }
    }
    if (!cleaned) {
        return 119ULL;
    }

    d_log("NET_KILL_AUTO_CLEANUP_OK\n");

    /* 5. Cleanly stop `linux_net_sip` via root NetCap QUIT(0). */
    if (rpc_quit(net_req_cid, net_resp_cid, 0ULL, &r, &aid) != 0LL) {
        return 120ULL;
    }
    if (r.status != 0LL) {
        (void)ixos_drop_arena(aid);
        return 120ULL;
    }
    (void)ixos_drop_arena(aid);

    return 0ULL;
}

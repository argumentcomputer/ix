/*
 * Stage 1 Linux Host-Network Driver SIP (`linux_net_sip.c`)
 *
 * An isolated, zero-libc, zero-syscall x86-64 SIP holding the Monitor's unique
 * `netHolder` `IoCap` (`--net-loopback` / `--net-allow-all`). Speaks the canonical
 * native `IxCC` heap ABI (`NetReq` / `NetResp` at slab offset `640`, pinned by
 * 256-bit protocol `typeAddr` hashes in `ixos_net_abi.h`), so BOTH pure Ix SIPs
 * (`ixcc --ixos`) and C SIPs communicate over TCP/UDP through capability-confined
 * channels:
 *
 *   1. Multi-client multiplexing via round-robin `ixos_ipc_recv_any` (starvation-free
 *      even when one client polls non-blocking `TCP_ACCEPT`/`RECV` while a peer sends
 *      `TCP_CONNECT`/`SEND`; automatically closes all host sockets owned by a client
 *      whose request channel closes with EOF `-104`);
 *   2. Per-`NetCap` policy enforcement (capability bitmask, loopback vs external,
 *      port range `[port_min .. port_max]`, socket quota, strict per-client socket
 *      ownership, and monotonic non-amplifying `MINT_CAP` via `ixos_open_chan_peer`);
 *   3. Monitor-enforced DMA slab pinning (`IXOS_IO_NET_PIN_SLAB` / `IXOS_IO_NET_UNPIN_SLAB`)
 *      on a dedicated TX DMA slab during `SEND`.
 *
 * Also exports `hold_net_main`, a minimal holder entrypoint used to verify Monitor
 * uniqueness of `netHolder` and revocation on `ixosctl kill`.
 */

#include "ixos_net_abi.h"

#define MAX_NET_CAPS  32
#define MAX_NET_SOCKS 64

#define NET_SOCK_TCP_LISTEN 1ULL
#define NET_SOCK_TCP_CONN   2ULL
#define NET_SOCK_UDP        3ULL

#define NET_EPERM  1LL
#define NET_EBADF  9LL
#define NET_ENOMEM 12LL
#define NET_EACCES 13LL
#define NET_EINVAL 22LL
#define NET_EMFILE 24LL
#define NET_ENOSYS 38LL

struct net_cap_slot {
    uint64_t active;
    uint64_t is_root;
    uint64_t req_cid;
    uint64_t resp_cid;
    uint64_t allow_mask;
    uint64_t port_min;
    uint64_t port_max;
    uint64_t max_sockets;
    uint64_t active_sockets;
};

struct net_sock_rec {
    uint64_t active;
    uint64_t sock_id;       /* Monotonic unique non-zero client-visible socket ID */
    uint64_t owner_cap_idx; /* Owning slot in `caps[0..MAX_NET_CAPS-1]` */
    uint64_t host_handle;   /* Host handle returned by `tender.c` */
    uint64_t kind;          /* 1=tcp_listen, 2=tcp_conn, 3=udp */
};

struct net_driver_state {
    struct ixos_net_host_info host_info;
    struct net_cap_slot       caps[MAX_NET_CAPS];
    struct net_sock_rec       socks[MAX_NET_SOCKS];
    uint8_t                  *dma_slab;
    uint64_t                  dma_pin_logged;
    uint64_t                  next_sock_id;
    uint64_t                  rr_cursor;
    uint8_t                   io_buf[4096];
};

static void net_log_cstr(const char *s) {
    uint64_t len = ixos_fs_cstrlen(s);
    if (len > 0ULL) {
        (void)ixos_io(IXOS_IO_WRITE, 1ULL, s, len);
    }
}

static void net_release_msg(const struct ixos_msg *m) {
    if (m->kind == IXOS_MSG_OWNED && m->value != 0ULL) {
        (void)ixos_slab_free((void *)(uintptr_t)(m->value & ~0xFFFFULL));
    } else if (m->kind == IXOS_MSG_FROZEN) {
        (void)ixos_drop_arena(m->handle);
    }
}

static int64_t net_send_frozen_slab(uint64_t resp_cid, void *slab) {
    int64_t aid = ixos_freeze_arena(slab, IXOS_NET_RESP_TYPE);
    if (aid < 0) {
        (void)ixos_slab_free(slab);
        return aid;
    }
    int64_t rc = ixos_ipc_send_blocking(resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
                                        IXOS_IXCC_ROOT_OFFSET, IXOS_NET_RESP_TYPE);
    (void)ixos_drop_arena((uint64_t)aid);
    return rc;
}

static void net_send_err(uint64_t resp_cid, int64_t err_no) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1 /* immortal PF_R */);
    if (!ixos_net_encode_resp_err(&b, err_no)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)net_send_frozen_slab(resp_cid, slab);
}

static void net_send_ok_info(uint64_t resp_cid, uint64_t backend_kind,
                             const struct net_cap_slot *cap,
                             uint64_t active_sockets) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_info(&b, backend_kind, cap->allow_mask,
                                      cap->port_min, cap->port_max,
                                      cap->max_sockets, active_sockets)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)net_send_frozen_slab(resp_cid, slab);
}

static void net_send_ok_socket(uint64_t resp_cid, uint64_t sock_id,
                               uint64_t bound_ip4, uint64_t bound_port) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_socket(&b, sock_id, bound_ip4, bound_port)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)net_send_frozen_slab(resp_cid, slab);
}

static void net_send_ok_accept(uint64_t resp_cid, uint64_t conn_id,
                               uint64_t peer_ip4, uint64_t peer_port) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_accept(&b, conn_id, peer_ip4, peer_port)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)net_send_frozen_slab(resp_cid, slab);
}

static void net_send_ok_sent(uint64_t resp_cid, uint64_t written) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_sent(&b, written)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)net_send_frozen_slab(resp_cid, slab);
}

static void net_send_ok_bytes(uint64_t resp_cid, uint64_t eof,
                              const void *data, uint64_t len) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) {
        net_send_err(resp_cid, -NET_ENOMEM);
        return;
    }
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_bytes(&b, eof, data, len)) {
        (void)ixos_slab_free(slab);
        net_send_err(resp_cid, -NET_ENOMEM);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)net_send_frozen_slab(resp_cid, slab);
}

static void net_send_ok_datagram(uint64_t resp_cid, uint64_t src_ip4,
                                 uint64_t src_port, const void *data, uint64_t len) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) {
        net_send_err(resp_cid, -NET_ENOMEM);
        return;
    }
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_datagram(&b, src_ip4, src_port, data, len)) {
        (void)ixos_slab_free(slab);
        net_send_err(resp_cid, -NET_ENOMEM);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)net_send_frozen_slab(resp_cid, slab);
}

static void net_send_ok_subcap(uint64_t resp_cid, uint64_t sub_req, uint64_t sub_resp) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_subcap(&b, sub_req, sub_resp)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)net_send_frozen_slab(resp_cid, slab);
}

static void net_send_ok_unit(uint64_t resp_cid, uint64_t code) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_unit(&b, code)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)net_send_frozen_slab(resp_cid, slab);
}

static int net_find_cap_by_req(const struct net_driver_state *st, uint64_t req_cid) {
    for (int i = 0; i < MAX_NET_CAPS; i++) {
        if (st->caps[i].active && st->caps[i].req_cid == req_cid) return i;
    }
    return -1;
}

static int net_alloc_cap_slot(const struct net_driver_state *st) {
    for (int i = 0; i < MAX_NET_CAPS; i++) {
        if (!st->caps[i].active) return i;
    }
    return -1;
}

static int net_find_sock_slot(const struct net_driver_state *st, uint64_t sock_id) {
    if (sock_id == 0ULL) return -1;
    for (int i = 0; i < MAX_NET_SOCKS; i++) {
        if (st->socks[i].active && st->socks[i].sock_id == sock_id) return i;
    }
    return -1;
}

static int net_alloc_sock_slot(const struct net_driver_state *st) {
    for (int i = 0; i < MAX_NET_SOCKS; i++) {
        if (!st->socks[i].active) return i;
    }
    return -1;
}

static void net_close_cap_sockets(struct net_driver_state *st, int cap_idx) {
    for (int i = 0; i < MAX_NET_SOCKS; i++) {
        if (st->socks[i].active && st->socks[i].owner_cap_idx == (uint64_t)cap_idx) {
            (void)ixos_io(IXOS_IO_NET_CLOSE, st->socks[i].host_handle, 0, 0ULL);
            st->socks[i].active        = 0ULL;
            st->socks[i].sock_id       = 0ULL;
            st->socks[i].owner_cap_idx = 0ULL;
            st->socks[i].host_handle   = 0ULL;
            st->socks[i].kind          = 0ULL;
        }
    }
    st->caps[cap_idx].active_sockets = 0ULL;
}

static void net_close_all_sockets(struct net_driver_state *st) {
    for (int i = 0; i < MAX_NET_SOCKS; i++) {
        if (st->socks[i].active) {
            (void)ixos_io(IXOS_IO_NET_CLOSE, st->socks[i].host_handle, 0, 0ULL);
            st->socks[i].active = 0ULL;
        }
    }
    for (int c = 0; c < MAX_NET_CAPS; c++) {
        st->caps[c].active_sockets = 0ULL;
    }
}

/* Enforce per-NetCap IP/port policy matching `IxOS.Net.NetPolicy` and `tender.c`. */
static int64_t net_cap_check_addr(const struct net_cap_slot *cap,
                                  uint64_t ip4, uint64_t port, int allow_zero_port) {
    if (ip4 > 0xFFFFFFFFULL) return -NET_EINVAL;
    if ((cap->allow_mask & IXOS_NET_CAP_EXTERNAL) == 0ULL && !ixos_net_is_loopback(ip4)) {
        return -NET_EACCES;
    }
    if (port > 65535ULL) return -NET_EACCES;
    if (port == 0ULL) {
        return allow_zero_port ? 0LL : -NET_EACCES;
    }
    if (port < cap->port_min || port > cap->port_max) {
        return -NET_EACCES;
    }
    return 0LL;
}

/* Look up an active socket owned by `cap_idx`; fails closed with -EBADF or -EPERM. */
static int net_lookup_owned_sock(const struct net_driver_state *st,
                                 int cap_idx, uint64_t sock_id, int64_t *err_out) {
    int sidx = net_find_sock_slot(st, sock_id);
    if (sidx < 0) {
        *err_out = -NET_EBADF;
        return -1;
    }
    if (st->socks[sidx].owner_cap_idx != (uint64_t)cap_idx) {
        *err_out = -NET_EPERM;
        return -1;
    }
    *err_out = 0LL;
    return sidx;
}

static void net_init_state(struct net_driver_state *st, uint8_t *dma_slab) {
    st->host_info.backend_kind   = 0ULL;
    st->host_info.allow_mask     = 0ULL;
    st->host_info.port_min       = 0ULL;
    st->host_info.port_max       = 0ULL;
    st->host_info.max_sockets    = 0ULL;
    st->host_info.active_sockets = 0ULL;
    for (int i = 0; i < MAX_NET_CAPS; i++) {
        st->caps[i].active         = 0ULL;
        st->caps[i].is_root        = 0ULL;
        st->caps[i].req_cid        = 0ULL;
        st->caps[i].resp_cid       = 0ULL;
        st->caps[i].allow_mask     = 0ULL;
        st->caps[i].port_min       = 0ULL;
        st->caps[i].port_max       = 0ULL;
        st->caps[i].max_sockets    = 0ULL;
        st->caps[i].active_sockets = 0ULL;
    }
    for (int i = 0; i < MAX_NET_SOCKS; i++) {
        st->socks[i].active        = 0ULL;
        st->socks[i].sock_id       = 0ULL;
        st->socks[i].owner_cap_idx = 0ULL;
        st->socks[i].host_handle   = 0ULL;
        st->socks[i].kind          = 0ULL;
    }
    st->dma_slab       = dma_slab;
    st->dma_pin_logged = 0ULL;
    st->next_sock_id   = 1ULL;
    st->rr_cursor      = 0ULL;
}

/* Minimal holder entrypoint for testing Monitor unique `netHolder` + kill revocation. */
void hold_net_main(void *region_base) {
    (void)region_base;
    for (;;) {
        ixos_yield();
    }
}

void linux_net_main(void *region_base, uint64_t root_req_cid, uint64_t root_resp_cid) {
    (void)region_base;

    struct net_driver_state *st = (struct net_driver_state *)ixos_slab_alloc(4);
    if (!st) ixos_exit(1ULL);

    uint8_t *dma_slab = (uint8_t *)ixos_slab_alloc(4);
    if (!dma_slab) {
        (void)ixos_slab_free(st);
        ixos_exit(2ULL);
    }

    net_init_state(st, dma_slab);

    if (ixos_io(IXOS_IO_NET_INFO, 0ULL, &st->host_info, sizeof(st->host_info)) != 0) {
        (void)ixos_slab_free(dma_slab);
        (void)ixos_slab_free(st);
        ixos_exit(3ULL);
    }

    uint64_t root_max_socks = st->host_info.max_sockets;
    if (root_max_socks > 32ULL) root_max_socks = 32ULL;

    st->caps[0].active         = 1ULL;
    st->caps[0].is_root        = 1ULL;
    st->caps[0].req_cid        = root_req_cid;
    st->caps[0].resp_cid       = root_resp_cid;
    st->caps[0].allow_mask     = st->host_info.allow_mask;
    st->caps[0].port_min       = st->host_info.port_min;
    st->caps[0].port_max       = st->host_info.port_max;
    st->caps[0].max_sockets    = root_max_socks;
    st->caps[0].active_sockets = 0ULL;

    int running = 1;
    while (running) {
        uint64_t watch[MAX_NET_CAPS];
        uint64_t nwatch = 0ULL;
        uint64_t start = st->rr_cursor % (uint64_t)MAX_NET_CAPS;
        for (uint64_t k = 0ULL; k < (uint64_t)MAX_NET_CAPS; k++) {
            uint64_t idx = (start + k) % (uint64_t)MAX_NET_CAPS;
            if (st->caps[idx].active) {
                watch[nwatch++] = st->caps[idx].req_cid;
            }
        }
        st->rr_cursor++;
        if (nwatch == 0ULL) break;

        uint64_t ready_cid = 0ULL;
        struct ixos_msg m;
        m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
        int64_t rrc = ixos_ipc_recv_any(watch, nwatch, 4ULL, &ready_cid, &m);
        if (rrc == -104LL) {
            int idx = net_find_cap_by_req(st, ready_cid);
            if (idx >= 0) {
                net_close_cap_sockets(st, idx);
                uint64_t was_root = st->caps[idx].is_root;
                st->caps[idx].active = 0ULL;
                if (was_root != 0ULL) {
                    running = 0;
                }
            }
            continue;
        }
        if (rrc != 0LL) break;

        int cap_idx = net_find_cap_by_req(st, ready_cid);
        if (cap_idx < 0 ||
            (m.kind != IXOS_MSG_OWNED && m.kind != IXOS_MSG_FROZEN) ||
            m.value == 0ULL) {
            net_release_msg(&m);
            continue;
        }
        struct net_cap_slot *cap = &st->caps[cap_idx];

        struct ixos_net_req_view req;
        if (!ixos_net_decode_req(m.value, &req)) {
            net_send_err(cap->resp_cid, -NET_EINVAL);
            net_release_msg(&m);
            continue;
        }

        if (req.op == IXOS_NET_REQ_GET_INFO) {
            uint64_t active = cap->active_sockets;
            if (cap->is_root != 0ULL) {
                struct ixos_net_host_info live_info;
                live_info.backend_kind   = 0ULL;
                live_info.allow_mask     = 0ULL;
                live_info.port_min       = 0ULL;
                live_info.port_max       = 0ULL;
                live_info.max_sockets    = 0ULL;
                live_info.active_sockets = 0ULL;
                if (ixos_io(IXOS_IO_NET_INFO, 0ULL, &live_info, sizeof(live_info)) == 0LL) {
                    active = live_info.active_sockets;
                }
            }
            net_send_ok_info(cap->resp_cid, st->host_info.backend_kind, cap, active);

        } else if (req.op == IXOS_NET_REQ_TCP_LISTEN) {
            if ((cap->allow_mask & IXOS_NET_CAP_TCP_LISTEN) == 0ULL) {
                net_send_err(cap->resp_cid, -NET_EPERM);
            } else {
                int64_t arc = net_cap_check_addr(cap, req.ip4, req.port, 1);
                if (arc < 0LL) {
                    net_send_err(cap->resp_cid, arc);
                } else if (cap->active_sockets >= cap->max_sockets) {
                    net_send_err(cap->resp_cid, -NET_EMFILE);
                } else {
                    int sidx = net_alloc_sock_slot(st);
                    if (sidx < 0) {
                        net_send_err(cap->resp_cid, -NET_EMFILE);
                    } else {
                        struct ixos_net_addr_req areq;
                        struct ixos_net_bind_out bout;
                        areq.ip4     = req.ip4;
                        areq.port    = req.port;
                        areq.backlog = req.backlog;
                        bout.sock_handle = 0ULL;
                        bout.bound_ip4   = 0ULL;
                        bout.bound_port  = 0ULL;
                        int64_t rc = ixos_io(IXOS_IO_NET_TCP_LISTEN,
                                             (uint64_t)(uintptr_t)&areq,
                                             &bout, sizeof(bout));
                        if (rc < 0LL) {
                            net_send_err(cap->resp_cid, rc);
                        } else if (bout.bound_port < cap->port_min ||
                                   bout.bound_port > cap->port_max) {
                            (void)ixos_io(IXOS_IO_NET_CLOSE, bout.sock_handle, 0, 0ULL);
                            net_send_err(cap->resp_cid, -NET_EACCES);
                        } else {
                            uint64_t sid = st->next_sock_id++;
                            st->socks[sidx].active        = 1ULL;
                            st->socks[sidx].sock_id       = sid;
                            st->socks[sidx].owner_cap_idx = (uint64_t)cap_idx;
                            st->socks[sidx].host_handle   = bout.sock_handle;
                            st->socks[sidx].kind          = NET_SOCK_TCP_LISTEN;
                            cap->active_sockets++;
                            net_send_ok_socket(cap->resp_cid, sid,
                                               bout.bound_ip4, bout.bound_port);
                        }
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_TCP_ACCEPT) {
            int64_t lerr = 0LL;
            int lidx = net_lookup_owned_sock(st, cap_idx, req.sock_id, &lerr);
            if (lidx < 0) {
                net_send_err(cap->resp_cid, lerr);
            } else if ((cap->allow_mask & IXOS_NET_CAP_TCP_LISTEN) == 0ULL) {
                net_send_err(cap->resp_cid, -NET_EPERM);
            } else if (st->socks[lidx].kind != NET_SOCK_TCP_LISTEN) {
                net_send_err(cap->resp_cid, -NET_EINVAL);
            } else if (cap->active_sockets >= cap->max_sockets) {
                net_send_err(cap->resp_cid, -NET_EMFILE);
            } else {
                int cidx = net_alloc_sock_slot(st);
                if (cidx < 0) {
                    net_send_err(cap->resp_cid, -NET_EMFILE);
                } else {
                    /* Non-blocking accept: immediately return -EAGAIN (11) if no peer yet
                     * so this single-event-loop driver never deadlocks waiting on a client! */
                    struct ixos_net_accept_out aout;
                    aout.conn_handle = 0ULL;
                    aout.peer_ip4    = 0ULL;
                    aout.peer_port   = 0ULL;
                    int64_t rc = ixos_io(IXOS_IO_NET_TCP_ACCEPT,
                                         st->socks[lidx].host_handle,
                                         &aout, sizeof(aout));
                    if (rc < 0LL) {
                        net_send_err(cap->resp_cid, rc);
                    } else {
                        uint64_t cid = st->next_sock_id++;
                        st->socks[cidx].active        = 1ULL;
                        st->socks[cidx].sock_id       = cid;
                        st->socks[cidx].owner_cap_idx = (uint64_t)cap_idx;
                        st->socks[cidx].host_handle   = aout.conn_handle;
                        st->socks[cidx].kind          = NET_SOCK_TCP_CONN;
                        cap->active_sockets++;
                        net_send_ok_accept(cap->resp_cid, cid,
                                           aout.peer_ip4, aout.peer_port);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_TCP_CONNECT) {
            if ((cap->allow_mask & IXOS_NET_CAP_TCP_CONNECT) == 0ULL) {
                net_send_err(cap->resp_cid, -NET_EPERM);
            } else {
                int64_t arc = net_cap_check_addr(cap, req.ip4, req.port, 0);
                if (arc < 0LL) {
                    net_send_err(cap->resp_cid, arc);
                } else if (cap->active_sockets >= cap->max_sockets) {
                    net_send_err(cap->resp_cid, -NET_EMFILE);
                } else {
                    int sidx = net_alloc_sock_slot(st);
                    if (sidx < 0) {
                        net_send_err(cap->resp_cid, -NET_EMFILE);
                    } else {
                        struct ixos_net_addr_req areq;
                        struct ixos_net_bind_out bout;
                        areq.ip4     = req.ip4;
                        areq.port    = req.port;
                        areq.backlog = 0ULL;
                        bout.sock_handle = 0ULL;
                        bout.bound_ip4   = 0ULL;
                        bout.bound_port  = 0ULL;
                        int64_t rc = ixos_io(IXOS_IO_NET_TCP_CONNECT,
                                             (uint64_t)(uintptr_t)&areq,
                                             &bout, sizeof(bout));
                        if (rc < 0LL) {
                            net_send_err(cap->resp_cid, rc);
                        } else {
                            uint64_t sid = st->next_sock_id++;
                            st->socks[sidx].active        = 1ULL;
                            st->socks[sidx].sock_id       = sid;
                            st->socks[sidx].owner_cap_idx = (uint64_t)cap_idx;
                            st->socks[sidx].host_handle   = bout.sock_handle;
                            st->socks[sidx].kind          = NET_SOCK_TCP_CONN;
                            cap->active_sockets++;
                            net_send_ok_socket(cap->resp_cid, sid,
                                               bout.bound_ip4, bout.bound_port);
                        }
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_SEND) {
            int64_t serr = 0LL;
            int sidx = net_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
            if (sidx < 0) {
                net_send_err(cap->resp_cid, serr);
            } else if (st->socks[sidx].kind == NET_SOCK_TCP_LISTEN) {
                net_send_err(cap->resp_cid, -NET_EINVAL);
            } else {
                uint64_t wlen = req.data.len;
                if (wlen > IXOS_NET_MAX_DATA) wlen = IXOS_NET_MAX_DATA;
                if (wlen > 0ULL) {
                    ixos_ixcc_bytes_copy_out(&req.data, st->dma_slab, wlen);
                }
                /* Exercise Monitor-enforced TX DMA slab pinning on ring 1! */
                int64_t prc = ixos_io(IXOS_IO_NET_PIN_SLAB, 1ULL, st->dma_slab, 0ULL);
                if (prc != 0LL) {
                    net_send_err(cap->resp_cid, prc);
                } else {
                    int64_t n = ixos_io(IXOS_IO_NET_SEND, st->socks[sidx].host_handle,
                                        st->dma_slab, wlen);
                    int64_t urc = ixos_io(IXOS_IO_NET_UNPIN_SLAB, 1ULL, st->dma_slab, 0ULL);
                    if (urc != 0LL) {
                        net_send_err(cap->resp_cid, urc);
                    } else if (n < 0LL) {
                        net_send_err(cap->resp_cid, n);
                    } else {
                        if (st->dma_pin_logged == 0ULL) {
                            st->dma_pin_logged = 1ULL;
                            net_log_cstr("NET_DMA_PIN_OK\n");
                        }
                        net_send_ok_sent(cap->resp_cid, (uint64_t)n);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_RECV) {
            int64_t serr = 0LL;
            int sidx = net_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
            if (sidx < 0) {
                net_send_err(cap->resp_cid, serr);
            } else if (st->socks[sidx].kind == NET_SOCK_TCP_LISTEN) {
                net_send_err(cap->resp_cid, -NET_EINVAL);
            } else {
                uint64_t want = req.max_len;
                if (want > IXOS_NET_MAX_DATA) want = IXOS_NET_MAX_DATA;
                if (want == 0ULL) {
                    net_send_ok_bytes(cap->resp_cid, 0ULL, st->io_buf, 0ULL);
                } else {
                    /* Non-blocking recv: returns -EAGAIN (11) immediately if empty. */
                    int64_t n = ixos_io(IXOS_IO_NET_RECV, st->socks[sidx].host_handle,
                                        st->io_buf, want);
                    if (n < 0LL) {
                        net_send_err(cap->resp_cid, n);
                    } else {
                        uint64_t eof = (n == 0LL) ? 1ULL : 0ULL;
                        net_send_ok_bytes(cap->resp_cid, eof, st->io_buf, (uint64_t)n);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_UDP_BIND) {
            if ((cap->allow_mask & IXOS_NET_CAP_UDP) == 0ULL) {
                net_send_err(cap->resp_cid, -NET_EPERM);
            } else {
                int64_t arc = net_cap_check_addr(cap, req.ip4, req.port, 1);
                if (arc < 0LL) {
                    net_send_err(cap->resp_cid, arc);
                } else if (cap->active_sockets >= cap->max_sockets) {
                    net_send_err(cap->resp_cid, -NET_EMFILE);
                } else {
                    int sidx = net_alloc_sock_slot(st);
                    if (sidx < 0) {
                        net_send_err(cap->resp_cid, -NET_EMFILE);
                    } else {
                        struct ixos_net_addr_req areq;
                        struct ixos_net_bind_out bout;
                        areq.ip4     = req.ip4;
                        areq.port    = req.port;
                        areq.backlog = 0ULL;
                        bout.sock_handle = 0ULL;
                        bout.bound_ip4   = 0ULL;
                        bout.bound_port  = 0ULL;
                        int64_t rc = ixos_io(IXOS_IO_NET_UDP_BIND,
                                             (uint64_t)(uintptr_t)&areq,
                                             &bout, sizeof(bout));
                        if (rc < 0LL) {
                            net_send_err(cap->resp_cid, rc);
                        } else if (bout.bound_port < cap->port_min ||
                                   bout.bound_port > cap->port_max) {
                            (void)ixos_io(IXOS_IO_NET_CLOSE, bout.sock_handle, 0, 0ULL);
                            net_send_err(cap->resp_cid, -NET_EACCES);
                        } else {
                            uint64_t sid = st->next_sock_id++;
                            st->socks[sidx].active        = 1ULL;
                            st->socks[sidx].sock_id       = sid;
                            st->socks[sidx].owner_cap_idx = (uint64_t)cap_idx;
                            st->socks[sidx].host_handle   = bout.sock_handle;
                            st->socks[sidx].kind          = NET_SOCK_UDP;
                            cap->active_sockets++;
                            net_send_ok_socket(cap->resp_cid, sid,
                                               bout.bound_ip4, bout.bound_port);
                        }
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_UDP_SENDTO) {
            if ((cap->allow_mask & IXOS_NET_CAP_UDP) == 0ULL) {
                net_send_err(cap->resp_cid, -NET_EPERM);
            } else {
                int64_t serr = 0LL;
                int sidx = net_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
                if (sidx < 0) {
                    net_send_err(cap->resp_cid, serr);
                } else if (st->socks[sidx].kind != NET_SOCK_UDP) {
                    net_send_err(cap->resp_cid, -NET_EINVAL);
                } else {
                    int64_t arc = net_cap_check_addr(cap, req.ip4, req.port, 0);
                    if (arc < 0LL) {
                        net_send_err(cap->resp_cid, arc);
                    } else {
                        uint64_t wlen = req.data.len;
                        if (wlen > IXOS_NET_MAX_DATA) wlen = IXOS_NET_MAX_DATA;
                        if (wlen > 0ULL) {
                            ixos_ixcc_bytes_copy_out(&req.data, st->io_buf, wlen);
                        }
                        struct ixos_net_dgram_req dg;
                        dg.sock_handle = st->socks[sidx].host_handle;
                        dg.ip4         = req.ip4;
                        dg.port        = req.port;
                        int64_t n = ixos_io(IXOS_IO_NET_UDP_SENDTO,
                                            (uint64_t)(uintptr_t)&dg,
                                            st->io_buf, wlen);
                        if (n < 0LL) {
                            net_send_err(cap->resp_cid, n);
                        } else {
                            net_send_ok_sent(cap->resp_cid, (uint64_t)n);
                        }
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_UDP_RECVFROM) {
            if ((cap->allow_mask & IXOS_NET_CAP_UDP) == 0ULL) {
                net_send_err(cap->resp_cid, -NET_EPERM);
            } else {
                int64_t serr = 0LL;
                int sidx = net_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
                if (sidx < 0) {
                    net_send_err(cap->resp_cid, serr);
                } else if (st->socks[sidx].kind != NET_SOCK_UDP) {
                    net_send_err(cap->resp_cid, -NET_EINVAL);
                } else {
                    uint64_t want = req.max_len;
                    if (want > IXOS_NET_MAX_DATA) want = IXOS_NET_MAX_DATA;
                    struct ixos_net_dgram_req dg;
                    dg.sock_handle = st->socks[sidx].host_handle;
                    dg.ip4         = 0ULL;
                    dg.port        = 0ULL;
                    /* Non-blocking recvfrom: returns -EAGAIN (11) if queue empty. */
                    int64_t n = ixos_io(IXOS_IO_NET_UDP_RECVFROM,
                                        (uint64_t)(uintptr_t)&dg,
                                        st->io_buf, want);
                    if (n < 0LL) {
                        net_send_err(cap->resp_cid, n);
                    } else {
                        net_send_ok_datagram(cap->resp_cid, dg.ip4, dg.port,
                                             st->io_buf, (uint64_t)n);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_CLOSE) {
            int64_t serr = 0LL;
            int sidx = net_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
            if (sidx < 0) {
                net_send_err(cap->resp_cid, serr);
            } else {
                (void)ixos_io(IXOS_IO_NET_CLOSE, st->socks[sidx].host_handle, 0, 0ULL);
                st->socks[sidx].active        = 0ULL;
                st->socks[sidx].sock_id       = 0ULL;
                st->socks[sidx].owner_cap_idx = 0ULL;
                st->socks[sidx].host_handle   = 0ULL;
                st->socks[sidx].kind          = 0ULL;
                if (cap->active_sockets > 0ULL) cap->active_sockets--;
                net_send_ok_unit(cap->resp_cid, 0ULL);
            }

        } else if (req.op == IXOS_NET_REQ_MINT_CAP) {
            /* Fail-closed monotonic attenuation matching `IxOS.Net.NetPolicy.canMint`. */
            int ok_mask  = ((req.allow_mask & ~cap->allow_mask) == 0ULL);
            int ok_ports = (req.port_min >= cap->port_min &&
                            req.port_max <= cap->port_max &&
                            req.port_min <= req.port_max &&
                            req.port_max <= 65535ULL);
            int ok_quota = (req.max_sockets <= cap->max_sockets);
            if (!ok_mask || !ok_ports || !ok_quota) {
                net_send_err(cap->resp_cid, -NET_EPERM);
            } else {
                int slot = net_alloc_cap_slot(st);
                if (slot < 0) {
                    net_send_err(cap->resp_cid, -NET_EMFILE);
                } else {
                    int64_t sub_req  = ixos_open_chan_peer(cap->req_cid, 0ULL,
                                                           IXOS_NET_REQ_TYPE, 4ULL);
                    int64_t sub_resp = ixos_open_chan_peer(cap->req_cid, 1ULL,
                                                           IXOS_NET_RESP_TYPE, 4ULL);
                    if (sub_req < 0LL || sub_resp < 0LL) {
                        net_send_err(cap->resp_cid, -NET_ENOMEM);
                    } else {
                        st->caps[slot].active         = 1ULL;
                        st->caps[slot].is_root        = 0ULL;
                        st->caps[slot].req_cid        = (uint64_t)sub_req;
                        st->caps[slot].resp_cid       = (uint64_t)sub_resp;
                        st->caps[slot].allow_mask     = req.allow_mask;
                        st->caps[slot].port_min       = req.port_min;
                        st->caps[slot].port_max       = req.port_max;
                        st->caps[slot].max_sockets    = req.max_sockets;
                        st->caps[slot].active_sockets = 0ULL;
                        net_send_ok_subcap(cap->resp_cid,
                                           (uint64_t)sub_req, (uint64_t)sub_resp);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_QUIT) {
            if (cap->is_root == 0ULL) {
                net_send_err(cap->resp_cid, -NET_EPERM);
            } else {
                net_send_ok_unit(cap->resp_cid, req.flags);
                running = 0;
            }

        } else {
            net_send_err(cap->resp_cid, -NET_ENOSYS);
        }

        net_release_msg(&m);
    }

    net_close_all_sockets(st);
    (void)ixos_slab_free(dma_slab);
    (void)ixos_slab_free(st);
    ixos_exit(0ULL);
}

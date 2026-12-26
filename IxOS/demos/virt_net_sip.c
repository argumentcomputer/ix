/*
 * Zero-IoCap In-Memory Virtual Network Switch SIP (`virt_net_sip.c`)
 *
 * An unprivileged, zero-libc, zero-syscall, zero-`netHolder` x86-64 SIP that implements
 * a full virtual loopback TCP + UDP network switch entirely inside two allocated 64 KiB
 * SIP slabs. Issues ZERO `IXOS_IO_NET_*` calls and requires NO kernel/host network
 * capability — spawned via plain `ixosctl spawn-bidir` (NOT `spawn-net-bidir`).
 *
 * Speaks the EXACT SAME canonical native `IxCC` heap ABI (`NetReq` / `NetResp` at slab
 * offset `640`, pinned by `IXOS_NET_REQ_TYPE` / `IXOS_NET_RESP_TYPE` in `ixos_net_abi.h`)
 * as `linux_net_sip.c`, so unchanged client/server SIP binaries (such as
 * `net_orchestrator_main` + `net_worker_main` in `net_clients.ixsip`) run transparently
 * against this virtual switch:
 *
 *   - Up to 16 attenuated `NetCap` slots with identical policy enforcement (`allowMask`,
 *     loopback confinement, `[portMin .. portMax]`, `maxSockets`, strict per-client socket
 *     ownership, monotonic non-amplifying `MINT_CAP` via `ixos_open_chan_peer`, round-robin
 *     `ixos_ipc_recv_any` multiplexing, automatic cleanup on client EOF `-104`, root-only
 *     `QUIT`);
 *   - Virtual TCP listeners with ephemeral port allocation starting at 40000 and an 8-slot
 *     accept queue per listener;
 *   - Virtual TCP stream pairs backed by paired 4 KiB ring buffers (16 half-pipes in a
 *     dedicated 64 KiB ring slab) with clean peer-FIN EOF detection on close;
 *   - Virtual UDP sockets with bound port table and 4-slot datagram inbox per socket
 *     carrying `(src_ip4, src_port, len, data[256])`;
 *   - `GET_INFO` reports `backend_kind = IXOS_NET_BACKEND_VIRTIO_NET (2)`.
 */

#include "ixos_net_abi.h"

#define MAX_VIRT_CAPS     16
#define MAX_VIRT_SOCKS    32
#define MAX_VIRT_LISTENS  8
#define VIRT_ACCEPT_Q_CAP 8
#define MAX_VIRT_PIPES    16
#define VIRT_RING_SIZE    4096ULL
#define MAX_VIRT_UDP      16
#define VIRT_UDP_Q_CAP    4
#define VIRT_UDP_MAX_DATA 256ULL

#define VIRT_ROOT_MAX_SOCKS 24ULL
#define VIRT_EPHEM_START    40000ULL
#define VIRT_EPHEM_END      65535ULL

#define VIRT_SOCK_TCP_LISTEN 1ULL
#define VIRT_SOCK_TCP_CONN   2ULL
#define VIRT_SOCK_UDP        3ULL

#define VIRT_EPERM        1LL
#define VIRT_EBADF        9LL
#define VIRT_EAGAIN       11LL
#define VIRT_ENOMEM       12LL
#define VIRT_EACCES       13LL
#define VIRT_EINVAL       22LL
#define VIRT_EMFILE       24LL
#define VIRT_EPIPE        32LL
#define VIRT_ENOSYS       38LL
#define VIRT_EMSGSIZE     90LL
#define VIRT_EADDRINUSE   98LL
#define VIRT_ECONNREFUSED 111LL

struct virt_cap_slot {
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

struct virt_sock_rec {
    uint64_t active;
    uint64_t sock_id;       /* Monotonic unique non-zero client-visible socket ID */
    uint64_t owner_cap_idx; /* Owning slot in `caps[0..MAX_VIRT_CAPS-1]` */
    uint64_t kind;          /* 1=tcp_listen, 2=tcp_conn, 3=udp */
    uint64_t bound_ip4;
    uint64_t bound_port;
    uint64_t res_idx;       /* listener slot (TCP_LISTEN) or udp inbox slot (UDP) */
    uint64_t rx_pipe;       /* TCP_CONN receive half-pipe index */
    uint64_t tx_pipe;       /* TCP_CONN transmit half-pipe index */
};

struct virt_pending_conn {
    uint64_t s_rx_pipe; /* server reads from this half-pipe (client writes) */
    uint64_t c_rx_pipe; /* client reads from this half-pipe (server writes) */
    uint64_t peer_ip4;
    uint64_t peer_port;
};

struct virt_listener {
    uint64_t                 active;
    uint64_t                 ip4;
    uint64_t                 port;
    uint64_t                 backlog;
    uint64_t                 q_head;
    uint64_t                 q_tail;
    uint64_t                 q_count;
    struct virt_pending_conn q[VIRT_ACCEPT_Q_CAP];
};

struct virt_pipe_meta {
    uint64_t active;
    uint64_t head;
    uint64_t tail;
    uint64_t count;
    uint64_t open_ends;     /* starts at 2 (client + server/pending); freed when 0 */
    uint64_t writer_closed; /* 1 once writer closed (reader sees EOF after draining) */
    uint64_t reader_closed; /* 1 once reader closed (writer gets -EPIPE) */
};

struct virt_udp_dgram {
    uint64_t src_ip4;
    uint64_t src_port;
    uint64_t len;
    uint8_t  data[VIRT_UDP_MAX_DATA];
};

struct virt_udp_inbox {
    uint64_t              active;
    uint64_t              head;
    uint64_t              tail;
    uint64_t              count;
    struct virt_udp_dgram q[VIRT_UDP_Q_CAP];
};

struct virt_net_state {
    struct virt_cap_slot  caps[MAX_VIRT_CAPS];
    struct virt_sock_rec  socks[MAX_VIRT_SOCKS];
    struct virt_listener  listeners[MAX_VIRT_LISTENS];
    struct virt_pipe_meta pipes[MAX_VIRT_PIPES];
    struct virt_udp_inbox udp_inboxes[MAX_VIRT_UDP];
    uint8_t              *tcp_buf_slab;
    uint64_t              next_sock_id;
    uint64_t              next_ephem_port;
    uint64_t              rr_cursor;
    uint64_t              switch_logged;
    uint8_t               io_buf[4096];
};

_Static_assert(sizeof(struct virt_net_state) <= 65536ULL,
               "virt_net_state must fit inside a single 64 KiB slab");
_Static_assert((uint64_t)MAX_VIRT_PIPES * VIRT_RING_SIZE == 65536ULL,
               "virtual TCP ring slab must be exactly 64 KiB");

static void virt_log_cstr(const char *s) {
    uint64_t len = ixos_fs_cstrlen(s);
    if (len > 0ULL) {
        (void)ixos_io(IXOS_IO_WRITE, 1ULL, s, len);
    }
}

static void virt_copy_bytes(uint8_t *dst, const uint8_t *src, uint64_t n) {
    volatile uint8_t *vd = (volatile uint8_t *)dst;
    for (uint64_t i = 0ULL; i < n; i++) {
        vd[i] = src[i];
    }
}

static void virt_release_msg(const struct ixos_msg *m) {
    if (m->kind == IXOS_MSG_OWNED && m->value != 0ULL) {
        (void)ixos_slab_free((void *)(uintptr_t)(m->value & ~0xFFFFULL));
    } else if (m->kind == IXOS_MSG_FROZEN) {
        (void)ixos_drop_arena(m->handle);
    }
}

static int64_t virt_send_frozen_slab(uint64_t resp_cid, void *slab) {
    int64_t aid = ixos_freeze_arena(slab, IXOS_NET_RESP_TYPE);
    if (aid < 0LL) {
        (void)ixos_slab_free(slab);
        return aid;
    }
    int64_t rc = ixos_ipc_send_blocking(resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
                                        IXOS_IXCC_ROOT_OFFSET, IXOS_NET_RESP_TYPE);
    (void)ixos_drop_arena((uint64_t)aid);
    return rc;
}

static void virt_send_err(uint64_t resp_cid, int64_t err_no) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_err(&b, err_no)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)virt_send_frozen_slab(resp_cid, slab);
}

static void virt_send_ok_info(uint64_t resp_cid, const struct virt_cap_slot *cap,
                              uint64_t active_sockets) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_info(&b, IXOS_NET_BACKEND_VIRTIO_NET,
                                      cap->allow_mask, cap->port_min, cap->port_max,
                                      cap->max_sockets, active_sockets)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)virt_send_frozen_slab(resp_cid, slab);
}

static void virt_send_ok_socket(uint64_t resp_cid, uint64_t sock_id,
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
    (void)virt_send_frozen_slab(resp_cid, slab);
}

static void virt_send_ok_accept(uint64_t resp_cid, uint64_t conn_id,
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
    (void)virt_send_frozen_slab(resp_cid, slab);
}

static void virt_send_ok_sent(uint64_t resp_cid, uint64_t written) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_sent(&b, written)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)virt_send_frozen_slab(resp_cid, slab);
}

static void virt_send_ok_bytes(uint64_t resp_cid, uint64_t eof,
                               const void *data, uint64_t len) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) {
        virt_send_err(resp_cid, -VIRT_ENOMEM);
        return;
    }
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_bytes(&b, eof, data, len)) {
        (void)ixos_slab_free(slab);
        virt_send_err(resp_cid, -VIRT_ENOMEM);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)virt_send_frozen_slab(resp_cid, slab);
}

static void virt_send_ok_datagram(uint64_t resp_cid, uint64_t src_ip4,
                                  uint64_t src_port, const void *data, uint64_t len) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) {
        virt_send_err(resp_cid, -VIRT_ENOMEM);
        return;
    }
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_datagram(&b, src_ip4, src_port, data, len)) {
        (void)ixos_slab_free(slab);
        virt_send_err(resp_cid, -VIRT_ENOMEM);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)virt_send_frozen_slab(resp_cid, slab);
}

static void virt_send_ok_subcap(uint64_t resp_cid, uint64_t sub_req, uint64_t sub_resp) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_subcap(&b, sub_req, sub_resp)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)virt_send_frozen_slab(resp_cid, slab);
}

static void virt_send_ok_unit(uint64_t resp_cid, uint64_t code) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    if (!ixos_net_encode_resp_ok_unit(&b, code)) {
        (void)ixos_slab_free(slab);
        return;
    }
    ixos_ixcc_builder_commit(&b);
    (void)virt_send_frozen_slab(resp_cid, slab);
}

/* ==================== Table Lookup & Allocation Helpers ==================== */

static int virt_find_cap_by_req(const struct virt_net_state *st, uint64_t req_cid) {
    for (int i = 0; i < MAX_VIRT_CAPS; i++) {
        if (st->caps[i].active && st->caps[i].req_cid == req_cid) return i;
    }
    return -1;
}

static int virt_alloc_cap_slot(const struct virt_net_state *st) {
    for (int i = 0; i < MAX_VIRT_CAPS; i++) {
        if (!st->caps[i].active) return i;
    }
    return -1;
}

static int virt_find_sock_slot(const struct virt_net_state *st, uint64_t sock_id) {
    if (sock_id == 0ULL) return -1;
    for (int i = 0; i < MAX_VIRT_SOCKS; i++) {
        if (st->socks[i].active && st->socks[i].sock_id == sock_id) return i;
    }
    return -1;
}

static int virt_alloc_sock_slot(const struct virt_net_state *st) {
    for (int i = 0; i < MAX_VIRT_SOCKS; i++) {
        if (!st->socks[i].active) return i;
    }
    return -1;
}

static int virt_alloc_listener_slot(const struct virt_net_state *st) {
    for (int i = 0; i < MAX_VIRT_LISTENS; i++) {
        if (!st->listeners[i].active) return i;
    }
    return -1;
}

static int virt_alloc_pipe_slot(const struct virt_net_state *st) {
    for (int i = 0; i < MAX_VIRT_PIPES; i++) {
        if (!st->pipes[i].active) return i;
    }
    return -1;
}

static int virt_alloc_udp_slot(const struct virt_net_state *st) {
    for (int i = 0; i < MAX_VIRT_UDP; i++) {
        if (!st->udp_inboxes[i].active) return i;
    }
    return -1;
}

static uint64_t virt_total_active_sockets(const struct virt_net_state *st) {
    uint64_t n = 0ULL;
    for (int i = 0; i < MAX_VIRT_SOCKS; i++) {
        if (st->socks[i].active) n++;
    }
    return n;
}

static int virt_tcp_port_in_use(const struct virt_net_state *st, uint64_t ip4, uint64_t port) {
    for (int i = 0; i < MAX_VIRT_LISTENS; i++) {
        if (!st->listeners[i].active) continue;
        if (st->listeners[i].port != port) continue;
        if (st->listeners[i].ip4 == ip4 || st->listeners[i].ip4 == 0ULL || ip4 == 0ULL) {
            return 1;
        }
    }
    return 0;
}

static int virt_find_tcp_listener(const struct virt_net_state *st, uint64_t ip4, uint64_t port) {
    for (int i = 0; i < MAX_VIRT_LISTENS; i++) {
        if (!st->listeners[i].active) continue;
        if (st->listeners[i].port != port) continue;
        if (st->listeners[i].ip4 == ip4 || st->listeners[i].ip4 == 0ULL) {
            return i;
        }
    }
    return -1;
}

static int virt_udp_port_in_use(const struct virt_net_state *st, uint64_t ip4, uint64_t port) {
    for (int i = 0; i < MAX_VIRT_SOCKS; i++) {
        if (!st->socks[i].active || st->socks[i].kind != VIRT_SOCK_UDP) continue;
        if (st->socks[i].bound_port != port) continue;
        if (st->socks[i].bound_ip4 == ip4 || st->socks[i].bound_ip4 == 0ULL || ip4 == 0ULL) {
            return 1;
        }
    }
    return 0;
}

static int virt_find_udp_sock(const struct virt_net_state *st, uint64_t ip4, uint64_t port) {
    for (int i = 0; i < MAX_VIRT_SOCKS; i++) {
        if (!st->socks[i].active || st->socks[i].kind != VIRT_SOCK_UDP) continue;
        if (st->socks[i].bound_port != port) continue;
        if (st->socks[i].bound_ip4 == ip4 || st->socks[i].bound_ip4 == 0ULL) {
            return i;
        }
    }
    return -1;
}

static uint64_t virt_next_ephem(struct virt_net_state *st) {
    uint64_t p = st->next_ephem_port;
    if (p < VIRT_EPHEM_START || p > VIRT_EPHEM_END) p = VIRT_EPHEM_START;
    st->next_ephem_port = (p >= VIRT_EPHEM_END) ? VIRT_EPHEM_START : (p + 1ULL);
    return p;
}

/* Allocate an unused ephemeral port inside `cap->port_min..cap->port_max` (preferring 40000+). */
static uint64_t virt_alloc_bind_port(struct virt_net_state *st,
                                     const struct virt_cap_slot *cap,
                                     uint64_t ip4, int is_udp) {
    uint64_t span = VIRT_EPHEM_END - VIRT_EPHEM_START + 1ULL;
    for (uint64_t k = 0ULL; k < span; k++) {
        uint64_t p = virt_next_ephem(st);
        if (p < cap->port_min || p > cap->port_max) continue;
        int used = is_udp ? virt_udp_port_in_use(st, ip4, p)
                          : virt_tcp_port_in_use(st, ip4, p);
        if (!used) return p;
    }
    /* Fallback for narrow caps strictly below 40000. */
    uint64_t lo = (cap->port_min == 0ULL) ? 1ULL : cap->port_min;
    uint64_t hi = (cap->port_max > 65535ULL) ? 65535ULL : cap->port_max;
    for (uint64_t p = lo; p <= hi; p++) {
        int used = is_udp ? virt_udp_port_in_use(st, ip4, p)
                          : virt_tcp_port_in_use(st, ip4, p);
        if (!used) return p;
    }
    return 0ULL;
}

/* ==================== Pipe & Socket Lifecycle ==================== */

static void virt_pipe_release_end(struct virt_net_state *st, uint64_t pidx,
                                  int close_writer, int close_reader) {
    if (pidx >= (uint64_t)MAX_VIRT_PIPES) return;
    struct virt_pipe_meta *p = &st->pipes[pidx];
    if (!p->active) return;
    if (close_writer) p->writer_closed = 1ULL;
    if (close_reader) p->reader_closed = 1ULL;
    if (p->open_ends > 0ULL) p->open_ends--;
    if (p->open_ends == 0ULL) {
        p->active        = 0ULL;
        p->head          = 0ULL;
        p->tail          = 0ULL;
        p->count         = 0ULL;
        p->writer_closed = 0ULL;
        p->reader_closed = 0ULL;
    }
}

static void virt_close_sock(struct virt_net_state *st, int sidx) {
    struct virt_sock_rec *s = &st->socks[sidx];
    if (!s->active) return;

    if (s->kind == VIRT_SOCK_TCP_LISTEN) {
        if (s->res_idx < (uint64_t)MAX_VIRT_LISTENS) {
            struct virt_listener *ls = &st->listeners[s->res_idx];
            while (ls->q_count > 0ULL) {
                struct virt_pending_conn *pc = &ls->q[ls->q_head];
                virt_pipe_release_end(st, pc->s_rx_pipe, 0, 1);
                virt_pipe_release_end(st, pc->c_rx_pipe, 1, 0);
                ls->q_head = (ls->q_head + 1ULL) % (uint64_t)VIRT_ACCEPT_Q_CAP;
                ls->q_count--;
            }
            ls->active  = 0ULL;
            ls->ip4     = 0ULL;
            ls->port    = 0ULL;
            ls->backlog = 0ULL;
            ls->q_head  = 0ULL;
            ls->q_tail  = 0ULL;
            ls->q_count = 0ULL;
        }
    } else if (s->kind == VIRT_SOCK_TCP_CONN) {
        virt_pipe_release_end(st, s->tx_pipe, 1, 0);
        virt_pipe_release_end(st, s->rx_pipe, 0, 1);
    } else if (s->kind == VIRT_SOCK_UDP) {
        if (s->res_idx < (uint64_t)MAX_VIRT_UDP) {
            struct virt_udp_inbox *inb = &st->udp_inboxes[s->res_idx];
            inb->active = 0ULL;
            inb->head   = 0ULL;
            inb->tail   = 0ULL;
            inb->count  = 0ULL;
        }
    }

    uint64_t owner = s->owner_cap_idx;
    if (owner < (uint64_t)MAX_VIRT_CAPS && st->caps[owner].active_sockets > 0ULL) {
        st->caps[owner].active_sockets--;
    }
    s->active        = 0ULL;
    s->sock_id       = 0ULL;
    s->owner_cap_idx = 0ULL;
    s->kind          = 0ULL;
    s->bound_ip4     = 0ULL;
    s->bound_port    = 0ULL;
    s->res_idx       = 0ULL;
    s->rx_pipe       = 0ULL;
    s->tx_pipe       = 0ULL;
}

static void virt_close_cap_sockets(struct virt_net_state *st, int cap_idx) {
    for (int i = 0; i < MAX_VIRT_SOCKS; i++) {
        if (st->socks[i].active && st->socks[i].owner_cap_idx == (uint64_t)cap_idx) {
            virt_close_sock(st, i);
        }
    }
    st->caps[cap_idx].active_sockets = 0ULL;
}

static void virt_close_all_sockets(struct virt_net_state *st) {
    for (int i = 0; i < MAX_VIRT_SOCKS; i++) {
        if (st->socks[i].active) {
            virt_close_sock(st, i);
        }
    }
    for (int c = 0; c < MAX_VIRT_CAPS; c++) {
        st->caps[c].active_sockets = 0ULL;
    }
}

/* ==================== Policy & Ownership Checks ==================== */

static int64_t virt_cap_check_addr(const struct virt_cap_slot *cap,
                                   uint64_t ip4, uint64_t port, int allow_zero_port) {
    if (ip4 > 0xFFFFFFFFULL) return -VIRT_EINVAL;
    if ((cap->allow_mask & IXOS_NET_CAP_EXTERNAL) == 0ULL && !ixos_net_is_loopback(ip4)) {
        return -VIRT_EACCES;
    }
    if (port > 65535ULL) return -VIRT_EACCES;
    if (port == 0ULL) {
        return allow_zero_port ? 0LL : -VIRT_EACCES;
    }
    if (port < cap->port_min || port > cap->port_max) {
        return -VIRT_EACCES;
    }
    return 0LL;
}

static int virt_lookup_owned_sock(const struct virt_net_state *st,
                                  int cap_idx, uint64_t sock_id, int64_t *err_out) {
    int sidx = virt_find_sock_slot(st, sock_id);
    if (sidx < 0) {
        *err_out = -VIRT_EBADF;
        return -1;
    }
    if (st->socks[sidx].owner_cap_idx != (uint64_t)cap_idx) {
        *err_out = -VIRT_EPERM;
        return -1;
    }
    *err_out = 0LL;
    return sidx;
}

static void virt_init_state(struct virt_net_state *st, uint8_t *tcp_buf_slab) {
    for (int i = 0; i < MAX_VIRT_CAPS; i++) {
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
    for (int i = 0; i < MAX_VIRT_SOCKS; i++) {
        st->socks[i].active        = 0ULL;
        st->socks[i].sock_id       = 0ULL;
        st->socks[i].owner_cap_idx = 0ULL;
        st->socks[i].kind          = 0ULL;
        st->socks[i].bound_ip4     = 0ULL;
        st->socks[i].bound_port    = 0ULL;
        st->socks[i].res_idx       = 0ULL;
        st->socks[i].rx_pipe       = 0ULL;
        st->socks[i].tx_pipe       = 0ULL;
    }
    for (int i = 0; i < MAX_VIRT_LISTENS; i++) {
        st->listeners[i].active  = 0ULL;
        st->listeners[i].ip4     = 0ULL;
        st->listeners[i].port    = 0ULL;
        st->listeners[i].backlog = 0ULL;
        st->listeners[i].q_head  = 0ULL;
        st->listeners[i].q_tail  = 0ULL;
        st->listeners[i].q_count = 0ULL;
    }
    for (int i = 0; i < MAX_VIRT_PIPES; i++) {
        st->pipes[i].active        = 0ULL;
        st->pipes[i].head          = 0ULL;
        st->pipes[i].tail          = 0ULL;
        st->pipes[i].count         = 0ULL;
        st->pipes[i].open_ends     = 0ULL;
        st->pipes[i].writer_closed = 0ULL;
        st->pipes[i].reader_closed = 0ULL;
    }
    for (int i = 0; i < MAX_VIRT_UDP; i++) {
        st->udp_inboxes[i].active = 0ULL;
        st->udp_inboxes[i].head   = 0ULL;
        st->udp_inboxes[i].tail   = 0ULL;
        st->udp_inboxes[i].count  = 0ULL;
    }
    st->tcp_buf_slab    = tcp_buf_slab;
    st->next_sock_id    = 1ULL;
    st->next_ephem_port = VIRT_EPHEM_START;
    st->rr_cursor       = 0ULL;
    st->switch_logged   = 0ULL;
}

/* ==================== Ring Buffer Helpers ==================== */

static uint64_t virt_ring_write(struct virt_net_state *st, uint64_t pidx,
                                const uint8_t *src, uint64_t len) {
    struct virt_pipe_meta *p = &st->pipes[pidx];
    uint8_t *ring = st->tcp_buf_slab + pidx * VIRT_RING_SIZE;
    uint64_t avail = VIRT_RING_SIZE - p->count;
    uint64_t n = (len < avail) ? len : avail;
    for (uint64_t i = 0ULL; i < n; i++) {
        ring[p->tail] = src[i];
        p->tail = (p->tail + 1ULL) & (VIRT_RING_SIZE - 1ULL);
    }
    p->count += n;
    return n;
}

static uint64_t virt_ring_read(struct virt_net_state *st, uint64_t pidx,
                               uint8_t *dst, uint64_t max_len) {
    struct virt_pipe_meta *p = &st->pipes[pidx];
    const uint8_t *ring = st->tcp_buf_slab + pidx * VIRT_RING_SIZE;
    uint64_t n = (max_len < p->count) ? max_len : p->count;
    for (uint64_t i = 0ULL; i < n; i++) {
        dst[i] = ring[p->head];
        p->head = (p->head + 1ULL) & (VIRT_RING_SIZE - 1ULL);
    }
    p->count -= n;
    return n;
}

/* ==================== Main Virtual Switch Event Loop ==================== */

void virt_net_main(void *region_base, uint64_t root_req_cid, uint64_t root_resp_cid) {
    (void)region_base;

    struct virt_net_state *st = (struct virt_net_state *)ixos_slab_alloc(4);
    if (!st) ixos_exit(1ULL);

    uint8_t *tcp_buf_slab = (uint8_t *)ixos_slab_alloc(4);
    if (!tcp_buf_slab) {
        (void)ixos_slab_free(st);
        ixos_exit(2ULL);
    }

    virt_init_state(st, tcp_buf_slab);

    st->caps[0].active         = 1ULL;
    st->caps[0].is_root        = 1ULL;
    st->caps[0].req_cid        = root_req_cid;
    st->caps[0].resp_cid       = root_resp_cid;
    st->caps[0].allow_mask     = IXOS_NET_CAP_LOOPBACK_ALL;
    st->caps[0].port_min       = 1ULL;
    st->caps[0].port_max       = 65535ULL;
    st->caps[0].max_sockets    = VIRT_ROOT_MAX_SOCKS;
    st->caps[0].active_sockets = 0ULL;

    int running = 1;
    while (running) {
        uint64_t watch[MAX_VIRT_CAPS];
        uint64_t nwatch = 0ULL;
        uint64_t start = st->rr_cursor % (uint64_t)MAX_VIRT_CAPS;
        for (uint64_t k = 0ULL; k < (uint64_t)MAX_VIRT_CAPS; k++) {
            uint64_t idx = (start + k) % (uint64_t)MAX_VIRT_CAPS;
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
            int idx = virt_find_cap_by_req(st, ready_cid);
            if (idx >= 0) {
                virt_close_cap_sockets(st, idx);
                uint64_t was_root = st->caps[idx].is_root;
                st->caps[idx].active = 0ULL;
                if (was_root != 0ULL) {
                    running = 0;
                }
            }
            continue;
        }
        if (rrc != 0LL) break;

        int cap_idx = virt_find_cap_by_req(st, ready_cid);
        if (cap_idx < 0 ||
            (m.kind != IXOS_MSG_OWNED && m.kind != IXOS_MSG_FROZEN) ||
            m.value == 0ULL) {
            virt_release_msg(&m);
            continue;
        }
        struct virt_cap_slot *cap = &st->caps[cap_idx];

        struct ixos_net_req_view req;
        if (!ixos_net_decode_req(m.value, &req)) {
            virt_send_err(cap->resp_cid, -VIRT_EINVAL);
            virt_release_msg(&m);
            continue;
        }

        if (req.op == IXOS_NET_REQ_GET_INFO) {
            uint64_t active = (cap->is_root != 0ULL)
                ? virt_total_active_sockets(st)
                : cap->active_sockets;
            virt_send_ok_info(cap->resp_cid, cap, active);

        } else if (req.op == IXOS_NET_REQ_TCP_LISTEN) {
            if ((cap->allow_mask & IXOS_NET_CAP_TCP_LISTEN) == 0ULL) {
                virt_send_err(cap->resp_cid, -VIRT_EPERM);
            } else {
                int64_t arc = virt_cap_check_addr(cap, req.ip4, req.port, 1);
                if (arc < 0LL) {
                    virt_send_err(cap->resp_cid, arc);
                } else if (cap->active_sockets >= cap->max_sockets) {
                    virt_send_err(cap->resp_cid, -VIRT_EMFILE);
                } else {
                    int sidx = virt_alloc_sock_slot(st);
                    int lidx = virt_alloc_listener_slot(st);
                    if (sidx < 0 || lidx < 0) {
                        virt_send_err(cap->resp_cid, -VIRT_EMFILE);
                    } else {
                        uint64_t bport = req.port;
                        if (bport == 0ULL) {
                            bport = virt_alloc_bind_port(st, cap, req.ip4, 0);
                            if (bport == 0ULL) {
                                virt_send_err(cap->resp_cid, -VIRT_EADDRINUSE);
                                virt_release_msg(&m);
                                continue;
                            }
                        } else if (virt_tcp_port_in_use(st, req.ip4, bport)) {
                            virt_send_err(cap->resp_cid, -VIRT_EADDRINUSE);
                            virt_release_msg(&m);
                            continue;
                        }
                        uint64_t bl = req.backlog;
                        if (bl == 0ULL) bl = 1ULL;
                        if (bl > (uint64_t)VIRT_ACCEPT_Q_CAP) bl = (uint64_t)VIRT_ACCEPT_Q_CAP;

                        st->listeners[lidx].active  = 1ULL;
                        st->listeners[lidx].ip4     = req.ip4;
                        st->listeners[lidx].port    = bport;
                        st->listeners[lidx].backlog = bl;
                        st->listeners[lidx].q_head  = 0ULL;
                        st->listeners[lidx].q_tail  = 0ULL;
                        st->listeners[lidx].q_count = 0ULL;

                        uint64_t sid = st->next_sock_id++;
                        st->socks[sidx].active        = 1ULL;
                        st->socks[sidx].sock_id       = sid;
                        st->socks[sidx].owner_cap_idx = (uint64_t)cap_idx;
                        st->socks[sidx].kind          = VIRT_SOCK_TCP_LISTEN;
                        st->socks[sidx].bound_ip4     = req.ip4;
                        st->socks[sidx].bound_port    = bport;
                        st->socks[sidx].res_idx       = (uint64_t)lidx;
                        st->socks[sidx].rx_pipe       = 0ULL;
                        st->socks[sidx].tx_pipe       = 0ULL;
                        cap->active_sockets++;
                        virt_send_ok_socket(cap->resp_cid, sid, req.ip4, bport);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_TCP_ACCEPT) {
            int64_t lerr = 0LL;
            int lsidx = virt_lookup_owned_sock(st, cap_idx, req.sock_id, &lerr);
            if (lsidx < 0) {
                virt_send_err(cap->resp_cid, lerr);
            } else if ((cap->allow_mask & IXOS_NET_CAP_TCP_LISTEN) == 0ULL) {
                virt_send_err(cap->resp_cid, -VIRT_EPERM);
            } else if (st->socks[lsidx].kind != VIRT_SOCK_TCP_LISTEN) {
                virt_send_err(cap->resp_cid, -VIRT_EINVAL);
            } else if (cap->active_sockets >= cap->max_sockets) {
                virt_send_err(cap->resp_cid, -VIRT_EMFILE);
            } else {
                struct virt_listener *ls = &st->listeners[st->socks[lsidx].res_idx];
                if (ls->q_count == 0ULL) {
                    virt_send_err(cap->resp_cid, -VIRT_EAGAIN);
                } else {
                    int cidx = virt_alloc_sock_slot(st);
                    if (cidx < 0) {
                        virt_send_err(cap->resp_cid, -VIRT_EMFILE);
                    } else {
                        struct virt_pending_conn pc = ls->q[ls->q_head];
                        ls->q_head = (ls->q_head + 1ULL) % (uint64_t)VIRT_ACCEPT_Q_CAP;
                        ls->q_count--;

                        uint64_t cid = st->next_sock_id++;
                        st->socks[cidx].active        = 1ULL;
                        st->socks[cidx].sock_id       = cid;
                        st->socks[cidx].owner_cap_idx = (uint64_t)cap_idx;
                        st->socks[cidx].kind          = VIRT_SOCK_TCP_CONN;
                        st->socks[cidx].bound_ip4     = ls->ip4;
                        st->socks[cidx].bound_port    = ls->port;
                        st->socks[cidx].res_idx       = 0ULL;
                        st->socks[cidx].rx_pipe       = pc.s_rx_pipe;
                        st->socks[cidx].tx_pipe       = pc.c_rx_pipe;
                        cap->active_sockets++;
                        virt_send_ok_accept(cap->resp_cid, cid, pc.peer_ip4, pc.peer_port);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_TCP_CONNECT) {
            if ((cap->allow_mask & IXOS_NET_CAP_TCP_CONNECT) == 0ULL) {
                virt_send_err(cap->resp_cid, -VIRT_EPERM);
            } else {
                int64_t arc = virt_cap_check_addr(cap, req.ip4, req.port, 0);
                if (arc < 0LL) {
                    virt_send_err(cap->resp_cid, arc);
                } else if (cap->active_sockets >= cap->max_sockets) {
                    virt_send_err(cap->resp_cid, -VIRT_EMFILE);
                } else {
                    int lidx = virt_find_tcp_listener(st, req.ip4, req.port);
                    if (lidx < 0) {
                        virt_send_err(cap->resp_cid, -VIRT_ECONNREFUSED);
                    } else {
                        struct virt_listener *ls = &st->listeners[lidx];
                        if (ls->q_count >= ls->backlog ||
                            ls->q_count >= (uint64_t)VIRT_ACCEPT_Q_CAP) {
                            virt_send_err(cap->resp_cid, -VIRT_EAGAIN);
                        } else {
                            int sidx = virt_alloc_sock_slot(st);
                            int p_crx = virt_alloc_pipe_slot(st);
                            if (sidx < 0 || p_crx < 0) {
                                virt_send_err(cap->resp_cid, -VIRT_EMFILE);
                            } else {
                                st->pipes[p_crx].active = 1ULL;
                                int p_srx = virt_alloc_pipe_slot(st);
                                if (p_srx < 0) {
                                    st->pipes[p_crx].active = 0ULL;
                                    virt_send_err(cap->resp_cid, -VIRT_EMFILE);
                                } else {
                                    st->pipes[p_crx].head          = 0ULL;
                                    st->pipes[p_crx].tail          = 0ULL;
                                    st->pipes[p_crx].count         = 0ULL;
                                    st->pipes[p_crx].open_ends     = 2ULL;
                                    st->pipes[p_crx].writer_closed = 0ULL;
                                    st->pipes[p_crx].reader_closed = 0ULL;

                                    st->pipes[p_srx].active        = 1ULL;
                                    st->pipes[p_srx].head          = 0ULL;
                                    st->pipes[p_srx].tail          = 0ULL;
                                    st->pipes[p_srx].count         = 0ULL;
                                    st->pipes[p_srx].open_ends     = 2ULL;
                                    st->pipes[p_srx].writer_closed = 0ULL;
                                    st->pipes[p_srx].reader_closed = 0ULL;

                                    uint64_t cport = virt_next_ephem(st);
                                    uint64_t cip4  = IXOS_NET_IPV4_LOOPBACK;

                                    struct virt_pending_conn *pc = &ls->q[ls->q_tail];
                                    pc->s_rx_pipe = (uint64_t)p_srx;
                                    pc->c_rx_pipe = (uint64_t)p_crx;
                                    pc->peer_ip4  = cip4;
                                    pc->peer_port = cport;
                                    ls->q_tail = (ls->q_tail + 1ULL) % (uint64_t)VIRT_ACCEPT_Q_CAP;
                                    ls->q_count++;

                                    uint64_t sid = st->next_sock_id++;
                                    st->socks[sidx].active        = 1ULL;
                                    st->socks[sidx].sock_id       = sid;
                                    st->socks[sidx].owner_cap_idx = (uint64_t)cap_idx;
                                    st->socks[sidx].kind          = VIRT_SOCK_TCP_CONN;
                                    st->socks[sidx].bound_ip4     = cip4;
                                    st->socks[sidx].bound_port    = cport;
                                    st->socks[sidx].res_idx       = 0ULL;
                                    st->socks[sidx].rx_pipe       = (uint64_t)p_crx;
                                    st->socks[sidx].tx_pipe       = (uint64_t)p_srx;
                                    cap->active_sockets++;
                                    virt_send_ok_socket(cap->resp_cid, sid, cip4, cport);
                                }
                            }
                        }
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_SEND) {
            int64_t serr = 0LL;
            int sidx = virt_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
            if (sidx < 0) {
                virt_send_err(cap->resp_cid, serr);
            } else if (st->socks[sidx].kind != VIRT_SOCK_TCP_CONN) {
                virt_send_err(cap->resp_cid, -VIRT_EINVAL);
            } else {
                uint64_t txp = st->socks[sidx].tx_pipe;
                if (st->pipes[txp].reader_closed != 0ULL) {
                    virt_send_err(cap->resp_cid, -VIRT_EPIPE);
                } else {
                    uint64_t wlen = req.data.len;
                    if (wlen > IXOS_NET_MAX_DATA) wlen = IXOS_NET_MAX_DATA;
                    if (wlen == 0ULL) {
                        virt_send_ok_sent(cap->resp_cid, 0ULL);
                    } else if (st->pipes[txp].count >= VIRT_RING_SIZE) {
                        virt_send_err(cap->resp_cid, -VIRT_EAGAIN);
                    } else {
                        ixos_ixcc_bytes_copy_out(&req.data, st->io_buf, wlen);
                        uint64_t wrote = virt_ring_write(st, txp, st->io_buf, wlen);
                        if (st->switch_logged == 0ULL) {
                            st->switch_logged = 1ULL;
                            virt_log_cstr("VIRT_NET_SWITCH_OK\n");
                        }
                        virt_send_ok_sent(cap->resp_cid, wrote);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_RECV) {
            int64_t serr = 0LL;
            int sidx = virt_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
            if (sidx < 0) {
                virt_send_err(cap->resp_cid, serr);
            } else if (st->socks[sidx].kind != VIRT_SOCK_TCP_CONN) {
                virt_send_err(cap->resp_cid, -VIRT_EINVAL);
            } else {
                uint64_t want = req.max_len;
                if (want > IXOS_NET_MAX_DATA) want = IXOS_NET_MAX_DATA;
                if (want == 0ULL) {
                    virt_send_ok_bytes(cap->resp_cid, 0ULL, st->io_buf, 0ULL);
                } else {
                    uint64_t rxp = st->socks[sidx].rx_pipe;
                    if (st->pipes[rxp].count > 0ULL) {
                        uint64_t n = virt_ring_read(st, rxp, st->io_buf, want);
                        virt_send_ok_bytes(cap->resp_cid, 0ULL, st->io_buf, n);
                    } else if (st->pipes[rxp].writer_closed != 0ULL) {
                        /* Peer closed stream: deliver clean TCP FIN EOF. */
                        virt_send_ok_bytes(cap->resp_cid, 1ULL, st->io_buf, 0ULL);
                    } else {
                        virt_send_err(cap->resp_cid, -VIRT_EAGAIN);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_UDP_BIND) {
            if ((cap->allow_mask & IXOS_NET_CAP_UDP) == 0ULL) {
                virt_send_err(cap->resp_cid, -VIRT_EPERM);
            } else {
                int64_t arc = virt_cap_check_addr(cap, req.ip4, req.port, 1);
                if (arc < 0LL) {
                    virt_send_err(cap->resp_cid, arc);
                } else if (cap->active_sockets >= cap->max_sockets) {
                    virt_send_err(cap->resp_cid, -VIRT_EMFILE);
                } else {
                    int sidx = virt_alloc_sock_slot(st);
                    int uidx = virt_alloc_udp_slot(st);
                    if (sidx < 0 || uidx < 0) {
                        virt_send_err(cap->resp_cid, -VIRT_EMFILE);
                    } else {
                        uint64_t bport = req.port;
                        if (bport == 0ULL) {
                            bport = virt_alloc_bind_port(st, cap, req.ip4, 1);
                            if (bport == 0ULL) {
                                virt_send_err(cap->resp_cid, -VIRT_EADDRINUSE);
                                virt_release_msg(&m);
                                continue;
                            }
                        } else if (virt_udp_port_in_use(st, req.ip4, bport)) {
                            virt_send_err(cap->resp_cid, -VIRT_EADDRINUSE);
                            virt_release_msg(&m);
                            continue;
                        }

                        st->udp_inboxes[uidx].active = 1ULL;
                        st->udp_inboxes[uidx].head   = 0ULL;
                        st->udp_inboxes[uidx].tail   = 0ULL;
                        st->udp_inboxes[uidx].count  = 0ULL;

                        uint64_t sid = st->next_sock_id++;
                        st->socks[sidx].active        = 1ULL;
                        st->socks[sidx].sock_id       = sid;
                        st->socks[sidx].owner_cap_idx = (uint64_t)cap_idx;
                        st->socks[sidx].kind          = VIRT_SOCK_UDP;
                        st->socks[sidx].bound_ip4     = req.ip4;
                        st->socks[sidx].bound_port    = bport;
                        st->socks[sidx].res_idx       = (uint64_t)uidx;
                        st->socks[sidx].rx_pipe       = 0ULL;
                        st->socks[sidx].tx_pipe       = 0ULL;
                        cap->active_sockets++;
                        virt_send_ok_socket(cap->resp_cid, sid, req.ip4, bport);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_UDP_SENDTO) {
            if ((cap->allow_mask & IXOS_NET_CAP_UDP) == 0ULL) {
                virt_send_err(cap->resp_cid, -VIRT_EPERM);
            } else {
                int64_t serr = 0LL;
                int sidx = virt_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
                if (sidx < 0) {
                    virt_send_err(cap->resp_cid, serr);
                } else if (st->socks[sidx].kind != VIRT_SOCK_UDP) {
                    virt_send_err(cap->resp_cid, -VIRT_EINVAL);
                } else {
                    int64_t arc = virt_cap_check_addr(cap, req.ip4, req.port, 0);
                    if (arc < 0LL) {
                        virt_send_err(cap->resp_cid, arc);
                    } else if (req.data.len > VIRT_UDP_MAX_DATA) {
                        virt_send_err(cap->resp_cid, -VIRT_EMSGSIZE);
                    } else {
                        uint64_t wlen = req.data.len;
                        if (wlen > 0ULL) {
                            ixos_ixcc_bytes_copy_out(&req.data, st->io_buf, wlen);
                        }
                        int didx = virt_find_udp_sock(st, req.ip4, req.port);
                        if (didx >= 0) {
                            struct virt_udp_inbox *inb =
                                &st->udp_inboxes[st->socks[didx].res_idx];
                            if (inb->count < (uint64_t)VIRT_UDP_Q_CAP) {
                                struct virt_udp_dgram *dg = &inb->q[inb->tail];
                                dg->src_ip4  = st->socks[sidx].bound_ip4;
                                dg->src_port = st->socks[sidx].bound_port;
                                dg->len      = wlen;
                                if (wlen > 0ULL) {
                                    virt_copy_bytes(dg->data, st->io_buf, wlen);
                                }
                                inb->tail = (inb->tail + 1ULL) % (uint64_t)VIRT_UDP_Q_CAP;
                                inb->count++;
                            }
                        }
                        if (st->switch_logged == 0ULL) {
                            st->switch_logged = 1ULL;
                            virt_log_cstr("VIRT_NET_SWITCH_OK\n");
                        }
                        virt_send_ok_sent(cap->resp_cid, wlen);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_UDP_RECVFROM) {
            if ((cap->allow_mask & IXOS_NET_CAP_UDP) == 0ULL) {
                virt_send_err(cap->resp_cid, -VIRT_EPERM);
            } else {
                int64_t serr = 0LL;
                int sidx = virt_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
                if (sidx < 0) {
                    virt_send_err(cap->resp_cid, serr);
                } else if (st->socks[sidx].kind != VIRT_SOCK_UDP) {
                    virt_send_err(cap->resp_cid, -VIRT_EINVAL);
                } else {
                    struct virt_udp_inbox *inb = &st->udp_inboxes[st->socks[sidx].res_idx];
                    if (inb->count == 0ULL) {
                        virt_send_err(cap->resp_cid, -VIRT_EAGAIN);
                    } else {
                        struct virt_udp_dgram *dg = &inb->q[inb->head];
                        uint64_t want = req.max_len;
                        if (want > IXOS_NET_MAX_DATA) want = IXOS_NET_MAX_DATA;
                        uint64_t n = (dg->len < want) ? dg->len : want;
                        uint64_t src_ip4  = dg->src_ip4;
                        uint64_t src_port = dg->src_port;
                        if (n > 0ULL) {
                            virt_copy_bytes(st->io_buf, dg->data, n);
                        }
                        inb->head = (inb->head + 1ULL) % (uint64_t)VIRT_UDP_Q_CAP;
                        inb->count--;
                        virt_send_ok_datagram(cap->resp_cid, src_ip4, src_port, st->io_buf, n);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_CLOSE) {
            int64_t serr = 0LL;
            int sidx = virt_lookup_owned_sock(st, cap_idx, req.sock_id, &serr);
            if (sidx < 0) {
                virt_send_err(cap->resp_cid, serr);
            } else {
                virt_close_sock(st, sidx);
                virt_send_ok_unit(cap->resp_cid, 0ULL);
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
                virt_send_err(cap->resp_cid, -VIRT_EPERM);
            } else {
                int slot = virt_alloc_cap_slot(st);
                if (slot < 0) {
                    virt_send_err(cap->resp_cid, -VIRT_EMFILE);
                } else {
                    int64_t sub_req  = ixos_open_chan_peer(cap->req_cid, 0ULL,
                                                           IXOS_NET_REQ_TYPE, 4ULL);
                    int64_t sub_resp = ixos_open_chan_peer(cap->req_cid, 1ULL,
                                                           IXOS_NET_RESP_TYPE, 4ULL);
                    if (sub_req < 0LL || sub_resp < 0LL) {
                        virt_send_err(cap->resp_cid, -VIRT_ENOMEM);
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
                        virt_send_ok_subcap(cap->resp_cid,
                                            (uint64_t)sub_req, (uint64_t)sub_resp);
                    }
                }
            }

        } else if (req.op == IXOS_NET_REQ_QUIT) {
            if (cap->is_root == 0ULL) {
                virt_send_err(cap->resp_cid, -VIRT_EPERM);
            } else {
                virt_send_ok_unit(cap->resp_cid, req.flags);
                running = 0;
            }

        } else {
            virt_send_err(cap->resp_cid, -VIRT_ENOSYS);
        }

        virt_release_msg(&m);
    }

    virt_close_all_sockets(st);
    (void)ixos_slab_free(tcp_buf_slab);
    (void)ixos_slab_free(st);
    ixos_exit(0ULL);
}

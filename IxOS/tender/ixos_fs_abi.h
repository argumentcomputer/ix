#ifndef IXOS_FS_ABI_H
#define IXOS_FS_ABI_H

/*
 * Canonical Content-Addressed IxOS Filesystem SIP Protocol (`ixos_fs_abi.h`)
 *
 * Shared by any FS SIP implementation (Stage 1 Linux `--mount` FS SIP, in-memory/overlay
 * Mock FS SIP, or Stage 3 VirtIO-blk FS SIP) and any client SIP.
 *
 * Every client talks to an FS SIP exclusively over a delegated `(req_cid, resp_cid)` pair
 * typed by `IXOS_FS_REQ_TYPE` / `IXOS_FS_RESP_TYPE`. The FS SIP binds each `req_cid` to a
 * `(subtree_prefix, writable)` capability — no ambient `/` and no `SipId` disclosure.
 */

#include "ixos_abi.h"

static const uint64_t IXOS_FS_REQ_TYPE[4] = {
    0x000000000000f501ULL, 0ULL, 0ULL, 0x0000000000000001ULL
};
static const uint64_t IXOS_FS_RESP_TYPE[4] = {
    0x000000000000f502ULL, 0ULL, 0ULL, 0x0000000000000002ULL
};

#define IXOS_FS_OP_STAT        1ULL
#define IXOS_FS_OP_READ        2ULL
#define IXOS_FS_OP_WRITE       3ULL
#define IXOS_FS_OP_READDIR     4ULL
#define IXOS_FS_OP_MKDIR       5ULL
#define IXOS_FS_OP_UNLINK      6ULL
#define IXOS_FS_OP_RENAME      7ULL
#define IXOS_FS_OP_MINT_SUBDIR 8ULL
#define IXOS_FS_OP_QUIT        99ULL

#define IXOS_FS_MAX_WRITE_DATA 64000ULL
#define IXOS_FS_MAX_READ_DATA  64512ULL

struct ixos_fs_req {
    uint64_t op;
    uint64_t offset;
    uint64_t length;
    uint64_t flags;
    uint64_t data_len;
    char     path[256];
    char     path2[256];
    uint8_t  data[IXOS_FS_MAX_WRITE_DATA];
};

struct ixos_fs_resp {
    int64_t  status;       /* 0 = ok, < 0 = -errno */
    uint64_t kind;         /* IXOS_FS_KIND_FILE / DIR */
    uint64_t file_size;    /* file byte size or bytes written */
    uint64_t mtime_ns;
    uint64_t data_len;     /* valid bytes in `data[]` */
    uint64_t sub_req_cid;  /* minted DirCap request channel (OP_MINT_SUBDIR) */
    uint64_t sub_resp_cid; /* minted DirCap response channel (OP_MINT_SUBDIR) */
    uint64_t reserved;
    uint8_t  data[IXOS_FS_MAX_READ_DATA];
};

static inline void ixos_fs_copy_cstr(char *dst, uint64_t cap, const char *src) {
    uint64_t i = 0;
    if (src) {
        while (i + 1 < cap && src[i] != '\0') {
            dst[i] = src[i];
            i++;
        }
    }
    dst[i] = '\0';
}

/*
 * Send a zero-copy `OWNED` request slab on `req_cid` and receive a zero-copy `FROZEN`
 * (`PF_R`) response slab on `resp_cid`. Caller MUST release `*out_aid` via
 * `ixos_drop_arena(*out_aid)` when finished reading `*out_resp`.
 */
static inline int64_t ixos_fs_rpc(uint64_t req_cid, uint64_t resp_cid,
                                  struct ixos_fs_req *req_slab,
                                  const struct ixos_fs_resp **out_resp,
                                  uint64_t *out_aid) {
    int64_t rc = ixos_ipc_send(req_cid, IXOS_MSG_OWNED,
                               (uint64_t)(uintptr_t)req_slab, 0, IXOS_FS_REQ_TYPE);
    if (rc != 0) {
        (void)ixos_slab_free(req_slab);
        return rc;
    }
    struct ixos_msg m = {0, 0, 0};
    rc = ixos_ipc_recv(resp_cid, 4, &m);
    if (rc != 0) return rc;
    if (m.kind != IXOS_MSG_FROZEN || m.value == 0) {
        if (m.kind == IXOS_MSG_OWNED && m.value != 0) (void)ixos_slab_free((void *)(uintptr_t)m.value);
        return -5; /* -EIO */
    }
    *out_resp = (const struct ixos_fs_resp *)(uintptr_t)m.value;
    *out_aid  = m.handle;
    return 0;
}

static inline int64_t ixos_fs_call_simple(uint64_t req_cid, uint64_t resp_cid,
                                          uint64_t op, const char *path, const char *path2,
                                          uint64_t offset, uint64_t length, uint64_t flags,
                                          const void *wdata, uint64_t wlen,
                                          const struct ixos_fs_resp **out_resp,
                                          uint64_t *out_aid) {
    struct ixos_fs_req *req = (struct ixos_fs_req *)ixos_slab_alloc(4);
    if (!req) return -12; /* -ENOMEM */
    req->op = op;
    req->offset = offset;
    req->length = length;
    req->flags = flags;
    if (wlen > IXOS_FS_MAX_WRITE_DATA) wlen = IXOS_FS_MAX_WRITE_DATA;
    req->data_len = wlen;
    ixos_fs_copy_cstr(req->path, sizeof(req->path), path);
    ixos_fs_copy_cstr(req->path2, sizeof(req->path2), path2);
    if (wdata && wlen > 0) {
        const uint8_t *s = (const uint8_t *)wdata;
        for (uint64_t i = 0; i < wlen; i++) req->data[i] = s[i];
    }
    return ixos_fs_rpc(req_cid, resp_cid, req, out_resp, out_aid);
}

#endif /* IXOS_FS_ABI_H */

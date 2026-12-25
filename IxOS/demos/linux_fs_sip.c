/*
 * Stage 1 Linux Host-Mount Filesystem Driver SIP (`linux_fs_sip.c`)
 *
 * An isolated, zero-libc, zero-syscall x86-64 SIP holding the Monitor's unique
 * `fsMountHolder` `IoCap` (`--mount <host_dir>`). Speaks the **native `IxCC` heap ABI**
 * (`FsReq` / `FsResp` with native `0x7F02` `String`/`ByteArray` cells at slab offset `640`,
 * pinned by real α-invariant 256-bit Ixon v5 `typeAddr` hashes), so BOTH 100% pure Ix SIPs
 * (`ixcc --ixos`) and C SIPs talk directly to Linux files with zero serialization:
 *
 *   1. Multi-client multiplexing via `ixos_ipc_recv_any` (zero busy-wait; automatically
 *      reclaims client slots on EOF `-104`);
 *   2. Attenuated subtree delegation via `FsReq.mintSubdir` + `ixos_open_chan_peer`
 *      (monotonic RO/RW attenuation, zero `..` escape, zero `SipId` disclosure);
 *   3. Zero-copy `PF_R` FrozenArena Page Cache: Linux file bytes are read directly into a
 *      native `IxCC` `0x7F02` `ByteArray` cell wrapped in `FsResp.okBytes` (stamped with
 *      immortal `rc = 0x80000000` so Perceus `inc`/`dec` perform zero writes on `PF_R`
 *      slabs!). Repeat reads across any number of Ix or C client SIPs return the EXACT SAME
 *      physical `PF_R` slab pointer, and can be forwarded zero-copy to `EntryKind.pure` Ix
 *      functions! Automatically invalidated on write/unlink/rename.
 */

#include "ixos_fs_abi.h"

#define MAX_MOUNT_CAPS 32
#define MAX_PAGE_CACHE 16

struct mount_cap {
    uint64_t active;
    uint64_t req_cid;
    uint64_t resp_cid;
    uint64_t writable;
    uint64_t is_root;
    char     prefix[256]; /* "" for root, else e.g. "alice/src" (no leading/trailing '/') */
};

struct page_cache_slot {
    uint64_t used;
    uint64_t offset;
    uint64_t req_len;
    uint64_t file_size;
    uint64_t mtime_ns;
    uint64_t arena_id;
    char     host_path[256];
};

struct fs_server_state {
    struct mount_cap       caps[MAX_MOUNT_CAPS];
    struct page_cache_slot cache[MAX_PAGE_CACHE];
    uint64_t               cache_evict_cursor;
};

static int fs_streq(const char *a, const char *b) {
    uint64_t i = 0;
    while (a[i] != '\0' && b[i] != '\0') {
        if (a[i] != b[i]) return 0;
        i++;
    }
    return a[i] == b[i];
}

/*
 * Strictly validate `rel` and join it beneath `prefix` into `out[256]`.
 * Rejects leading '/', trailing '/', '//', '.', '..', '\\', and control bytes.
 * Empty `rel` or `"."` resolves to `prefix` (or `"."` if `prefix` is empty).
 */
static int fs_resolve_under_prefix(const char *prefix, const char *rel, char out[256]) {
    if (!rel) return 0;
    if (rel[0] == '\0' || (rel[0] == '.' && rel[1] == '\0')) {
        uint64_t plen = ixos_fs_cstrlen(prefix);
        if (plen == 0) {
            out[0] = '.'; out[1] = '\0';
            return 1;
        }
        if (plen >= 256) return 0;
        for (uint64_t i = 0; i <= plen; i++) out[i] = prefix[i];
        return 1;
    }
    if (rel[0] == '/') return 0;
    uint64_t rlen = 0;
    uint64_t cstart = 0;
    while (rel[rlen] != '\0') {
        unsigned char c = (unsigned char)rel[rlen];
        if (rlen >= 250 || c < 0x20 || c == '\\') return 0;
        if (c == '/') {
            uint64_t clen = rlen - cstart;
            if (clen == 0) return 0;
            if (clen == 1 && rel[cstart] == '.') return 0;
            if (clen == 2 && rel[cstart] == '.' && rel[cstart + 1] == '.') return 0;
            cstart = rlen + 1;
        }
        rlen++;
    }
    uint64_t lclen = rlen - cstart;
    if (lclen == 0) return 0;
    if (lclen == 1 && rel[cstart] == '.') return 0;
    if (lclen == 2 && rel[cstart] == '.' && rel[cstart + 1] == '.') return 0;

    uint64_t plen = ixos_fs_cstrlen(prefix);
    if (plen == 0) {
        if (rlen >= 256) return 0;
        for (uint64_t i = 0; i <= rlen; i++) out[i] = rel[i];
        return 1;
    }
    if (plen + 1 + rlen >= 256) return 0;
    for (uint64_t i = 0; i < plen; i++) out[i] = prefix[i];
    out[plen] = '/';
    for (uint64_t i = 0; i <= rlen; i++) out[plen + 1 + i] = rel[i];
    return 1;
}

static void fs_cache_invalidate_path(struct fs_server_state *st, const char *host_path) {
    for (uint64_t i = 0; i < MAX_PAGE_CACHE; i++) {
        if (st->cache[i].used && fs_streq(st->cache[i].host_path, host_path)) {
            (void)ixos_drop_arena(st->cache[i].arena_id);
            st->cache[i].used = 0;
        }
    }
}

static void fs_cache_drop_all(struct fs_server_state *st) {
    for (uint64_t i = 0; i < MAX_PAGE_CACHE; i++) {
        if (st->cache[i].used) {
            (void)ixos_drop_arena(st->cache[i].arena_id);
            st->cache[i].used = 0;
        }
    }
}

static int64_t fs_send_frozen_slab(uint64_t resp_cid, void *slab) {
    int64_t aid = ixos_freeze_arena(slab, IXOS_FS_RESP_TYPE);
    if (aid < 0) {
        (void)ixos_slab_free(slab);
        return aid;
    }
    int64_t rc = ixos_ipc_send(resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
                               IXOS_IXCC_ROOT_OFFSET, IXOS_FS_RESP_TYPE);
    (void)ixos_drop_arena((uint64_t)aid);
    return rc;
}

static void fs_send_err(uint64_t resp_cid, int64_t neg_err) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1 /* frozen */);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_ERR, 1);
    uint64_t code = (neg_err < 0) ? (uint64_t)(-neg_err) : (uint64_t)neg_err;
    if (code == 0ULL) code = 1ULL;
    if (root) root[1] = ixos_ixcc_tag_u64(code);
    ixos_ixcc_builder_commit(&b);
    (void)fs_send_frozen_slab(resp_cid, slab);
}

static void fs_send_ok_unit(uint64_t resp_cid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_OK_UNIT, 1);
    if (root) root[1] = ixos_ixcc_tag_u64(0ULL);
    ixos_ixcc_builder_commit(&b);
    (void)fs_send_frozen_slab(resp_cid, slab);
}

static void fs_send_ok_stat(uint64_t resp_cid, uint64_t kind, uint64_t sz, uint64_t mtime) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_OK_STAT, 3);
    if (root) {
        root[1] = ixos_ixcc_tag_u64(kind);
        root[2] = ixos_ixcc_tag_u64(sz);
        root[3] = ixos_ixcc_tag_u64(mtime);
    }
    ixos_ixcc_builder_commit(&b);
    (void)fs_send_frozen_slab(resp_cid, slab);
}

static void fs_send_ok_write(uint64_t resp_cid, uint64_t written) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_OK_WRITE, 1);
    if (root) root[1] = ixos_ixcc_tag_u64(written);
    ixos_ixcc_builder_commit(&b);
    (void)fs_send_frozen_slab(resp_cid, slab);
}

static void fs_send_ok_subdir(uint64_t resp_cid, uint64_t sub_req, uint64_t sub_resp) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return;
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 1);
    uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_OK_SUBDIR, 2);
    if (root) {
        root[1] = ixos_ixcc_tag_u64(sub_req);
        root[2] = ixos_ixcc_tag_u64(sub_resp);
    }
    ixos_ixcc_builder_commit(&b);
    (void)fs_send_frozen_slab(resp_cid, slab);
}

static int fs_find_cap_by_req(const struct fs_server_state *st, uint64_t req_cid) {
    for (int i = 0; i < MAX_MOUNT_CAPS; i++) {
        if (st->caps[i].active && st->caps[i].req_cid == req_cid) return i;
    }
    return -1;
}

static int fs_alloc_cap_slot(const struct fs_server_state *st) {
    for (int i = 0; i < MAX_MOUNT_CAPS; i++) {
        if (!st->caps[i].active) return i;
    }
    return -1;
}

static void fs_release_msg(const struct ixos_msg *m) {
    if (m->kind == IXOS_MSG_OWNED && m->value != 0ULL) {
        /* Owned slab base is 64 KiB-aligned beneath `m->value` (root at +640). */
        (void)ixos_slab_free((void *)(uintptr_t)(m->value & ~0xFFFFULL));
    } else if (m->kind == IXOS_MSG_FROZEN) {
        (void)ixos_drop_arena(m->handle);
    }
}

uint64_t linux_fs_main(void *region_base, uint64_t root_req_cid,
                       uint64_t root_resp_cid, uint64_t account) {
    (void)region_base;
    (void)account;

    struct fs_server_state *st = (struct fs_server_state *)ixos_slab_alloc(4);
    if (!st) return 1;
    st->caps[0].active    = 1;
    st->caps[0].req_cid   = root_req_cid;
    st->caps[0].resp_cid  = root_resp_cid;
    st->caps[0].writable  = 1;
    st->caps[0].is_root   = 1;
    st->caps[0].prefix[0] = '\0';

    int running = 1;
    while (running) {
        uint64_t watch[MAX_MOUNT_CAPS];
        uint64_t nwatch = 0;
        for (int i = 0; i < MAX_MOUNT_CAPS; i++) {
            if (st->caps[i].active) watch[nwatch++] = st->caps[i].req_cid;
        }
        if (nwatch == 0) break;

        uint64_t ready_cid = 0;
        struct ixos_msg m;
        m.kind = 0; m.value = 0; m.handle = 0;
        int64_t rrc = ixos_ipc_recv_any(watch, nwatch, 4, &ready_cid, &m);
        if (rrc == -104) {
            int idx = fs_find_cap_by_req(st, ready_cid);
            if (idx >= 0) st->caps[idx].active = 0;
            continue;
        }
        if (rrc != 0) break;

        int cap_idx = fs_find_cap_by_req(st, ready_cid);
        if (cap_idx < 0 || (m.kind != IXOS_MSG_OWNED && m.kind != IXOS_MSG_FROZEN) || m.value == 0ULL) {
            fs_release_msg(&m);
            continue;
        }
        struct mount_cap *cap = &st->caps[cap_idx];

        struct ixos_fs_req_view req;
        if (!ixos_fs_decode_req(m.value, &req)) {
            fs_send_err(cap->resp_cid, -22); /* -EINVAL: malformed native FsReq */
            fs_release_msg(&m);
            continue;
        }

        if (req.op == IXOS_FS_REQ_QUIT) {
            if (!cap->is_root) {
                fs_send_err(cap->resp_cid, -13); /* -EACCES: only root DirCap can stop FS SIP */
            } else {
                fs_send_ok_unit(cap->resp_cid);
                running = 0;
            }
        } else if (req.op == IXOS_FS_REQ_STAT) {
            char hpath[256];
            if (!fs_resolve_under_prefix(cap->prefix, req.path, hpath)) {
                fs_send_err(cap->resp_cid, -13);
            } else {
                struct ixos_fs_stat fst;
                fst.size = 0; fst.kind = 0; fst.mtime_ns = 0; fst.mode = 0;
                int64_t rc = ixos_io(IXOS_IO_FS_STAT, (uint64_t)(uintptr_t)hpath, &fst, 0);
                if (rc < 0) fs_send_err(cap->resp_cid, rc);
                else fs_send_ok_stat(cap->resp_cid, fst.kind, fst.size, fst.mtime_ns);
            }
        } else if (req.op == IXOS_FS_REQ_READ) {
            char hpath[256];
            if (!fs_resolve_under_prefix(cap->prefix, req.path, hpath)) {
                fs_send_err(cap->resp_cid, -13);
            } else {
                struct ixos_fs_stat fst;
                fst.size = 0; fst.kind = 0; fst.mtime_ns = 0; fst.mode = 0;
                int64_t src = ixos_io(IXOS_IO_FS_STAT, (uint64_t)(uintptr_t)hpath, &fst, 0);
                if (src < 0) {
                    fs_send_err(cap->resp_cid, src);
                } else if (fst.kind != IXOS_FS_KIND_FILE) {
                    fs_send_err(cap->resp_cid, -21); /* -EISDIR */
                } else {
                    uint64_t want = req.length;
                    if (want == 0ULL || want > IXOS_FS_MAX_DATA) want = IXOS_FS_MAX_DATA;
                    uint64_t avail = (req.offset < fst.size) ? (fst.size - req.offset) : 0ULL;
                    uint64_t alloc_len = (want < avail) ? want : avail;

                    /* Check PF_R FrozenArena Page Cache for an exact zero-copy hit! */
                    int hit = -1;
                    for (int ci = 0; ci < MAX_PAGE_CACHE; ci++) {
                        if (st->cache[ci].used &&
                            st->cache[ci].offset == req.offset &&
                            st->cache[ci].req_len == want &&
                            st->cache[ci].file_size == fst.size &&
                            st->cache[ci].mtime_ns == fst.mtime_ns &&
                            fs_streq(st->cache[ci].host_path, hpath)) {
                            hit = ci;
                            break;
                        }
                    }
                    if (hit >= 0) {
                        /* ZERO-COPY PAGE CACHE HIT: share exact PF_R native-Ix FsResp slab! */
                        (void)ixos_ipc_send(cap->resp_cid, IXOS_MSG_FROZEN,
                                            st->cache[hit].arena_id, IXOS_IXCC_ROOT_OFFSET,
                                            IXOS_FS_RESP_TYPE);
                    } else {
                        uint8_t rbuf[4096];
                        int64_t n = 0;
                        if (alloc_len > 0ULL) {
                            struct ixos_fs_io_req ior;
                            ior.path   = hpath;
                            ior.offset = req.offset;
                            ior.len    = alloc_len;
                            ior.flags  = 0;
                            n = ixos_io(IXOS_IO_FS_READ, (uint64_t)(uintptr_t)&ior,
                                        rbuf, alloc_len);
                        }
                        if (n < 0) {
                            fs_send_err(cap->resp_cid, n);
                        } else {
                            void *slab = ixos_slab_alloc(4);
                            if (!slab) {
                                fs_send_err(cap->resp_cid, -12);
                            } else {
                                struct ixos_ixcc_builder b;
                                ixos_ixcc_builder_init(&b, slab, 1 /* immortal PF_R */);
                                uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_OK_BYTES, 3);
                                uint64_t  ba   = ixos_ixcc_alloc_bytes(&b, rbuf, (uint64_t)n);
                                if (!root || !ba) {
                                    (void)ixos_slab_free(slab);
                                    fs_send_err(cap->resp_cid, -12);
                                } else {
                                    root[1] = ixos_ixcc_tag_u64(fst.size);
                                    root[2] = ixos_ixcc_tag_u64(fst.mtime_ns);
                                    root[3] = ba;
                                    ixos_ixcc_builder_commit(&b);

                                    int64_t aid = ixos_freeze_arena(slab, IXOS_FS_RESP_TYPE);
                                    if (aid < 0) {
                                        (void)ixos_slab_free(slab);
                                    } else {
                                        /* Insert into PF_R page cache (keeping 1 ref in FS SIP!). */
                                        uint64_t slot = st->cache_evict_cursor % MAX_PAGE_CACHE;
                                        st->cache_evict_cursor++;
                                        if (st->cache[slot].used) {
                                            (void)ixos_drop_arena(st->cache[slot].arena_id);
                                        }
                                        st->cache[slot].used      = 1;
                                        st->cache[slot].offset    = req.offset;
                                        st->cache[slot].req_len   = want;
                                        st->cache[slot].file_size = fst.size;
                                        st->cache[slot].mtime_ns  = fst.mtime_ns;
                                        st->cache[slot].arena_id  = (uint64_t)aid;
                                        ixos_fs_copy_cstr(st->cache[slot].host_path,
                                                          sizeof(st->cache[slot].host_path), hpath);
                                        (void)ixos_ipc_send(cap->resp_cid, IXOS_MSG_FROZEN,
                                                            (uint64_t)aid, IXOS_IXCC_ROOT_OFFSET,
                                                            IXOS_FS_RESP_TYPE);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else if (req.op == IXOS_FS_REQ_WRITE) {
            if (!cap->writable) {
                fs_send_err(cap->resp_cid, -13); /* -EACCES: read-only DirCap! */
            } else {
                char hpath[256];
                if (!fs_resolve_under_prefix(cap->prefix, req.path, hpath)) {
                    fs_send_err(cap->resp_cid, -13);
                } else {
                    uint8_t wbuf[4096];
                    uint64_t wlen = req.data.len;
                    if (wlen > IXOS_FS_MAX_DATA) wlen = IXOS_FS_MAX_DATA;
                    ixos_ixcc_bytes_copy_out(&req.data, wbuf, wlen);
                    struct ixos_fs_io_req ior;
                    ior.path   = hpath;
                    ior.offset = req.offset;
                    ior.len    = wlen;
                    ior.flags  = req.flags;
                    int64_t n = ixos_io(IXOS_IO_FS_WRITE, (uint64_t)(uintptr_t)&ior,
                                        wbuf, wlen);
                    fs_cache_invalidate_path(st, hpath);
                    if (n < 0) fs_send_err(cap->resp_cid, n);
                    else fs_send_ok_write(cap->resp_cid, (uint64_t)n);
                }
            }
        } else if (req.op == IXOS_FS_REQ_READDIR) {
            char hpath[256];
            if (!fs_resolve_under_prefix(cap->prefix, req.path, hpath)) {
                fs_send_err(cap->resp_cid, -13);
            } else {
                uint8_t dbuf[4096];
                int64_t n = ixos_io(IXOS_IO_FS_READDIR, (uint64_t)(uintptr_t)hpath,
                                    dbuf, IXOS_FS_MAX_DATA);
                if (n < 0) {
                    fs_send_err(cap->resp_cid, n);
                } else {
                    void *slab = ixos_slab_alloc(4);
                    if (!slab) {
                        fs_send_err(cap->resp_cid, -12);
                    } else {
                        struct ixos_ixcc_builder b;
                        ixos_ixcc_builder_init(&b, slab, 1);
                        uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_OK_BYTES, 3);
                        uint64_t  ba   = ixos_ixcc_alloc_bytes(&b, dbuf, (uint64_t)n);
                        if (!root || !ba) {
                            (void)ixos_slab_free(slab);
                            fs_send_err(cap->resp_cid, -12);
                        } else {
                            root[1] = ixos_ixcc_tag_u64((uint64_t)n);
                            root[2] = ixos_ixcc_tag_u64(0ULL);
                            root[3] = ba;
                            ixos_ixcc_builder_commit(&b);
                            (void)fs_send_frozen_slab(cap->resp_cid, slab);
                        }
                    }
                }
            }
        } else if (req.op == IXOS_FS_REQ_MKDIR) {
            if (!cap->writable) {
                fs_send_err(cap->resp_cid, -13);
            } else {
                char hpath[256];
                if (!fs_resolve_under_prefix(cap->prefix, req.path, hpath)) {
                    fs_send_err(cap->resp_cid, -13);
                } else {
                    int64_t rc = ixos_io(IXOS_IO_FS_MKDIR, (uint64_t)(uintptr_t)hpath, 0, 0);
                    if (rc < 0) fs_send_err(cap->resp_cid, rc);
                    else fs_send_ok_unit(cap->resp_cid);
                }
            }
        } else if (req.op == IXOS_FS_REQ_UNLINK) {
            if (!cap->writable) {
                fs_send_err(cap->resp_cid, -13);
            } else {
                char hpath[256];
                if (!fs_resolve_under_prefix(cap->prefix, req.path, hpath)) {
                    fs_send_err(cap->resp_cid, -13);
                } else {
                    int64_t rc = ixos_io(IXOS_IO_FS_UNLINK, (uint64_t)(uintptr_t)hpath,
                                         (const void *)(uintptr_t)req.flags, 0);
                    fs_cache_invalidate_path(st, hpath);
                    if (rc < 0) fs_send_err(cap->resp_cid, rc);
                    else fs_send_ok_unit(cap->resp_cid);
                }
            }
        } else if (req.op == IXOS_FS_REQ_RENAME) {
            if (!cap->writable) {
                fs_send_err(cap->resp_cid, -13);
            } else {
                char h1[256], h2[256];
                if (!fs_resolve_under_prefix(cap->prefix, req.path, h1) ||
                    !fs_resolve_under_prefix(cap->prefix, req.path2, h2)) {
                    fs_send_err(cap->resp_cid, -13);
                } else {
                    int64_t rc = ixos_io(IXOS_IO_FS_RENAME, (uint64_t)(uintptr_t)h1, h2, 0);
                    fs_cache_invalidate_path(st, h1);
                    fs_cache_invalidate_path(st, h2);
                    if (rc < 0) fs_send_err(cap->resp_cid, rc);
                    else fs_send_ok_unit(cap->resp_cid);
                }
            }
        } else if (req.op == IXOS_FS_REQ_MINT_SUBDIR) {
            uint64_t want_w = (req.flags != 0ULL) ? 1ULL : 0ULL;
            char hpath[256];
            if (want_w && !cap->writable) {
                /* Monotonic attenuation: RO DirCap can NEVER mint an RW DirCap! */
                fs_send_err(cap->resp_cid, -13);
            } else if (!fs_resolve_under_prefix(cap->prefix, req.path, hpath)) {
                fs_send_err(cap->resp_cid, -13);
            } else {
                struct ixos_fs_stat fst;
                fst.size = 0; fst.kind = 0; fst.mtime_ns = 0; fst.mode = 0;
                int64_t src = ixos_io(IXOS_IO_FS_STAT, (uint64_t)(uintptr_t)hpath, &fst, 0);
                int slot = fs_alloc_cap_slot(st);
                if (src < 0) {
                    fs_send_err(cap->resp_cid, src);
                } else if (fst.kind != IXOS_FS_KIND_DIR) {
                    fs_send_err(cap->resp_cid, -20); /* -ENOTDIR */
                } else if (slot < 0) {
                    fs_send_err(cap->resp_cid, -24); /* -EMFILE */
                } else {
                    int64_t sub_req  = ixos_open_chan_peer(cap->req_cid, 0, IXOS_FS_REQ_TYPE, 4);
                    int64_t sub_resp = ixos_open_chan_peer(cap->req_cid, 1, IXOS_FS_RESP_TYPE, 4);
                    if (sub_req < 0 || sub_resp < 0) {
                        fs_send_err(cap->resp_cid, -12);
                    } else {
                        st->caps[slot].active   = 1;
                        st->caps[slot].req_cid  = (uint64_t)sub_req;
                        st->caps[slot].resp_cid = (uint64_t)sub_resp;
                        st->caps[slot].writable = want_w;
                        st->caps[slot].is_root  = 0;
                        if (fs_streq(hpath, ".")) {
                            st->caps[slot].prefix[0] = '\0';
                        } else {
                            ixos_fs_copy_cstr(st->caps[slot].prefix,
                                              sizeof(st->caps[slot].prefix), hpath);
                        }
                        fs_send_ok_subdir(cap->resp_cid, (uint64_t)sub_req, (uint64_t)sub_resp);
                    }
                }
            }
        } else {
            fs_send_err(cap->resp_cid, -38); /* -ENOSYS */
        }

        fs_release_msg(&m);
    }

    fs_cache_drop_all(st);
    (void)ixos_slab_free(st);
    return 0;
}

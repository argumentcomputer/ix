/*
 * Stage 1 Linux FS Capability, Confinement & Overlay-Swap Demo SIPs (`linux_fs_demo_sips.c`)
 *
 * Uses the unified **native `IxCC` heap ABI** (`ixos_fs_abi.h`, pinned by the real 256-bit
 * α-invariant Ixon v5 `FsReq`/`FsResp` hashes).
 *
 * Four freestanding, zero-libc, zero-syscall x86-64 SIP entrypoints:
 *   1. `fs_shell_root_main`: Exercises Linux FS CRUD (mkdir, atomic CoW write, stat, readdir,
 *      read, rename, unlink), mints nested attenuated `DirCap`s (`/` -> `alice` RW -> `src` RO),
 *      delegates ONLY the RO `alice/src` capability to `fs_worker_main` via `ixos_spawn_typed`,
 *      and verifies hardware-level zero-copy `PF_R` page-cache sharing (`worker_ptr == alice_ptr`)!
 *   2. `fs_worker_main`: Unprivileged worker declaring `[chanSend FS_REQ, chanRecv FS_RESP, word, chanSend WORD]`.
 *      Mode 1 (RO `alice/src`): reads `hello.txt`, lists `.`, and runs adversarial checks proving
 *      `..`/absolute path escapes, symlink escapes (`RESOLVE_NO_SYMLINKS`), RO writes/unlinks/mkdirs,
 *      RO->RW escalation (`mintSubdir writable=1`), and unauthorized `quit` ALL fail closed!
 *      Mode 2 (Overlay Mock FS swap): exact same binary wired to `mock_fs_main` reads virtual data!
 *   3. `mock_fs_main`: Ordinary unprivileged SIP (ZERO `IoCap`!) serving native `IxCC` `FsResp`
 *      cells in RAM (`okBytes`, `okStat`, `readdir`, RO rejection on writes) for per-process FS
 *      virtualization — works identically with both C clients and 100% pure Ix actors!
 *   4. `rogue_fs_main`: Adversarial SIP attempting direct `ixos_io(IXOS_IO_FS_*)` calls without
 *      holding `fsMountHolder` — verifies every call fails closed with `-EPERM (-1)`.
 */

#include "ixos_fs_abi.h"

static const uint64_t NAT_WORD_TYPE[4] = {
    0x000000000000f503ULL, 0ULL, 0ULL, 0x0000000000000003ULL
};
static const uint64_t FS_WORKER_ADDR[4] = {
    0x000000000000f500ULL, 0ULL, 0ULL, 0x0000000000000002ULL
};

static int d_bytes_eq(const struct ixos_ixcc_bytes_ref *a, const char *b, uint64_t n) {
    if (a->len != n) return 0;
    for (uint64_t i = 0; i < n; i++) {
        if (ixos_ixcc_byte_at(a, i) != (uint8_t)b[i]) return 0;
    }
    return 1;
}

static int d_bytes_contains(const struct ixos_ixcc_bytes_ref *hay, const char *needle) {
    uint64_t nlen = ixos_fs_cstrlen(needle);
    if (nlen == 0 || nlen > hay->len) return 0;
    for (uint64_t i = 0; i + nlen <= hay->len; i++) {
        uint64_t j = 0;
        while (j < nlen && ixos_ixcc_byte_at(hay, i + j) == (uint8_t)needle[j]) j++;
        if (j == nlen) return 1;
    }
    return 0;
}

struct log_buf {
    char     buf[512];
    uint64_t len;
};

static void lg_str(struct log_buf *lb, const char *s) {
    while (*s && lb->len < sizeof(lb->buf)) lb->buf[lb->len++] = *s++;
}

static void lg_bytes_ref(struct log_buf *lb, const struct ixos_ixcc_bytes_ref *br) {
    for (uint64_t i = 0; i < br->len && lb->len < sizeof(lb->buf); i++) {
        lb->buf[lb->len++] = (char)ixos_ixcc_byte_at(br, i);
    }
}

static void lg_hex64(struct log_buf *lb, uint64_t v) {
    static const char HEX[] = "0123456789abcdef";
    lg_str(lb, "0x");
    for (int sh = 60; sh >= 0; sh -= 4) {
        if (lb->len < sizeof(lb->buf)) lb->buf[lb->len++] = HEX[(v >> sh) & 0xFULL];
    }
}

static void lg_flush(struct log_buf *lb) {
    if (lb->len > 0) {
        (void)ixos_io(IXOS_IO_WRITE, 1, lb->buf, lb->len);
        lb->len = 0;
    }
}

/* ==================== 1. Unprivileged Worker SIP ==================== */
uint64_t fs_worker_main(void *region_base, uint64_t req_cid, uint64_t resp_cid,
                        uint64_t mode, uint64_t done_cid) {
    (void)region_base;
    struct log_buf lb;
    lb.len = 0;

    if (mode == 2ULL) {
        /* Mode 2: Exact same worker binary redirected to an unprivileged in-memory Overlay FS SIP! */
        struct ixos_fs_resp_view r;
        uint64_t aid = 0;
        if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_READ, "hello.txt", "",
                                0, 1024, 0, 0, 0, &r, &aid) != 0 || r.status != 0) {
            return 21;
        }
        const char *want = "from-overlay-mock-fs!";
        uint64_t wlen = ixos_fs_cstrlen(want);
        if (!d_bytes_eq(&r.data, want, wlen)) {
            (void)ixos_drop_arena(aid);
            return 22;
        }
        lg_str(&lb, "WORKER_MOCK_OK data=");
        lg_bytes_ref(&lb, &r.data);
        lg_str(&lb, "\n");
        lg_flush(&lb);
        (void)ixos_drop_arena(aid);
        return 0;
    }

    /* Mode 1: Running strictly confined inside attenuated RO `alice/src` DirCap! */
    struct ixos_fs_resp_view r;
    uint64_t aid = 0;
    if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_READ, "hello.txt", "",
                            0, 4096, 0, 0, 0, &r, &aid) != 0 || r.status != 0) {
        return 11;
    }
    const char *want = "Hello from IxOS Linux FS!";
    uint64_t wlen = ixos_fs_cstrlen(want);
    if (!d_bytes_eq(&r.data, want, wlen)) {
        (void)ixos_drop_arena(aid);
        return 12;
    }
    uint64_t worker_ptr = r.raw_root;
    (void)ixos_drop_arena(aid);

    /* Verify READDIR inside `alice/src` sees `hello.txt` (and hides symlinks). */
    if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_READDIR, ".", "",
                            0, 4096, 0, 0, 0, &r, &aid) != 0 || r.status != 0) {
        return 13;
    }
    if (!d_bytes_contains(&r.data, "hello.txt") ||
        d_bytes_contains(&r.data, "evil_link")) {
        (void)ixos_drop_arena(aid);
        return 14;
    }
    (void)ixos_drop_arena(aid);

    /* Adversarial 1: Path traversal escapes (`..`, `../../bob/secret.txt`, `/etc/hostname`). */
    for (int i = 0; i < 3; i++) {
        const char *bp = (i == 0) ? "../secret.txt" :
                         (i == 1) ? "../../bob/secret.txt" : "/etc/hostname";
        if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_READ, bp, "",
                                0, 128, 0, 0, 0, &r, &aid) != 0) {
            return 15;
        }
        int64_t st = r.status;
        (void)ixos_drop_arena(aid);
        if (st >= 0) return 16; /* MUST fail closed! */
    }

    /* Adversarial 2: Symlink escape (`evil_link -> /etc/hostname`) blocked by RESOLVE_NO_SYMLINKS! */
    if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_READ, "evil_link", "",
                            0, 128, 0, 0, 0, &r, &aid) != 0) {
        return 17;
    }
    int64_t sym_st = r.status;
    (void)ixos_drop_arena(aid);
    if (sym_st >= 0) return 18; /* MUST fail closed (-ELOOP = -40)! */

    /* Adversarial 3: Read-only DirCap MUST refuse WRITE, MKDIR, UNLINK, RO->RW escalation, QUIT! */
    const char *pwn = "pwned";
    if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_WRITE, "pwn.txt", "",
                            0, 0, IXOS_FS_O_CREATE | IXOS_FS_O_ATOMIC, pwn, 5, &r, &aid) != 0) {
        return 19;
    }
    if (r.status != -13) { (void)ixos_drop_arena(aid); return 20; }
    (void)ixos_drop_arena(aid);

    if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_MKDIR, "bad_dir", "",
                            0, 0, 0, 0, 0, &r, &aid) != 0) return 23;
    if (r.status != -13) { (void)ixos_drop_arena(aid); return 24; }
    (void)ixos_drop_arena(aid);

    if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_UNLINK, "hello.txt", "",
                            0, 0, 0, 0, 0, &r, &aid) != 0) return 25;
    if (r.status != -13) { (void)ixos_drop_arena(aid); return 26; }
    (void)ixos_drop_arena(aid);

    if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_MINT_SUBDIR, ".", "",
                            0, 0, 1 /* want writable! */, 0, 0, &r, &aid) != 0) return 27;
    if (r.status != -13) { (void)ixos_drop_arena(aid); return 28; }
    (void)ixos_drop_arena(aid);

    if (ixos_fs_call_native(req_cid, resp_cid, IXOS_FS_REQ_QUIT, "", "",
                            0, 0, 0, 0, 0, &r, &aid) != 0) return 29;
    if (r.status != -13) { (void)ixos_drop_arena(aid); return 30; }
    (void)ixos_drop_arena(aid);

    lg_str(&lb, "WORKER_RO_OK ptr=");
    lg_hex64(&lb, worker_ptr);
    lg_str(&lb, " sym_blocked=true traversal_blocked=true ro_enforced=true\n");
    lg_flush(&lb);

    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, worker_ptr, 0, NAT_WORD_TYPE);
    return 0;
}

/* ==================== 2. Unprivileged In-Memory Overlay/Mock FS SIP ==================== */
/* Serves virtual native `IxCC` `FsResp` replies in RAM until client disconnects (EOF -104)! */
uint64_t mock_fs_main(void *region_base, uint64_t req_cid, uint64_t resp_cid) {
    (void)region_base;
    for (;;) {
        struct ixos_msg m;
        m.kind = 0; m.value = 0; m.handle = 0;
        int64_t rc = ixos_ipc_recv(req_cid, 4, &m);
        if (rc != 0) break; /* EOF (-104) when client exits cleanly! */

        struct ixos_fs_req_view req;
        int decoded = ((m.kind == IXOS_MSG_OWNED || m.kind == IXOS_MSG_FROZEN) && m.value != 0ULL)
                      ? ixos_fs_decode_req(m.value, &req) : 0;

        void *slab = ixos_slab_alloc(4);
        if (slab) {
            struct ixos_ixcc_builder b;
            ixos_ixcc_builder_init(&b, slab, 1);
            if (!decoded) {
                uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_ERR, 1);
                if (root) root[1] = ixos_ixcc_tag_u64(22ULL);
            } else if (req.op == IXOS_FS_REQ_READ) {
                const char *msg = "from-overlay-mock-fs!";
                uint64_t n = ixos_fs_cstrlen(msg);
                uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_OK_BYTES, 3);
                uint64_t  ba   = ixos_ixcc_alloc_bytes(&b, msg, n);
                if (root && ba) {
                    root[1] = ixos_ixcc_tag_u64(n);
                    root[2] = ixos_ixcc_tag_u64(1ULL);
                    root[3] = ba;
                }
            } else if (req.op == IXOS_FS_REQ_READDIR) {
                const char *listing = "F 21 hello.txt\n";
                uint64_t n = ixos_fs_cstrlen(listing);
                uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_OK_BYTES, 3);
                uint64_t  ba   = ixos_ixcc_alloc_bytes(&b, listing, n);
                if (root && ba) {
                    root[1] = ixos_ixcc_tag_u64(n);
                    root[2] = ixos_ixcc_tag_u64(0ULL);
                    root[3] = ba;
                }
            } else if (req.op == IXOS_FS_REQ_STAT) {
                uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_OK_STAT, 3);
                if (root) {
                    root[1] = ixos_ixcc_tag_u64(IXOS_FS_KIND_FILE);
                    root[2] = ixos_ixcc_tag_u64(21ULL);
                    root[3] = ixos_ixcc_tag_u64(1ULL);
                }
            } else {
                uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_RESP_ERR, 1);
                if (root) root[1] = ixos_ixcc_tag_u64(13ULL); /* -EACCES */
            }
            ixos_ixcc_builder_commit(&b);
            int64_t aid = ixos_freeze_arena(slab, IXOS_FS_RESP_TYPE);
            if (aid >= 0) {
                (void)ixos_ipc_send(resp_cid, IXOS_MSG_FROZEN, (uint64_t)aid,
                                    IXOS_IXCC_ROOT_OFFSET, IXOS_FS_RESP_TYPE);
                (void)ixos_drop_arena((uint64_t)aid);
            } else {
                (void)ixos_slab_free(slab);
            }
        }

        if (m.kind == IXOS_MSG_OWNED && m.value != 0ULL) {
            (void)ixos_slab_free((void *)(uintptr_t)(m.value & ~0xFFFFULL));
        } else if (m.kind == IXOS_MSG_FROZEN) {
            (void)ixos_drop_arena(m.handle);
        }
    }
    return 0;
}

/* ==================== 3. Adversarial Rogue FS SIP (Zero IoCap!) ==================== */
uint64_t rogue_fs_main(void *region_base) {
    (void)region_base;
    struct ixos_fs_stat fst;
    fst.size = 0; fst.kind = 0; fst.mtime_ns = 0; fst.mode = 0;
    if (ixos_io(IXOS_IO_FS_STAT, (uint64_t)(uintptr_t)".", &fst, 0) != -1) return 1;

    uint8_t buf[64];
    struct ixos_fs_io_req ior;
    ior.path = "bob/secret.txt"; ior.offset = 0; ior.len = 64; ior.flags = 0;
    if (ixos_io(IXOS_IO_FS_READ, (uint64_t)(uintptr_t)&ior, buf, 64) != -1) return 2;

    ior.path = "rogue.txt"; ior.flags = IXOS_FS_O_CREATE | IXOS_FS_O_ATOMIC;
    if (ixos_io(IXOS_IO_FS_WRITE, (uint64_t)(uintptr_t)&ior, "x", 1) != -1) return 3;

    if (ixos_io(IXOS_IO_FS_MKDIR, (uint64_t)(uintptr_t)"rogue_dir", 0, 0) != -1) return 4;

    struct log_buf lb;
    lb.len = 0;
    lg_str(&lb, "ROGUE_DIRECT_IO_BLOCKED all_eperm=true\n");
    lg_flush(&lb);
    return 0;
}

/* Minimal holder SIP for verifying Monitor's unique `fsMountHolder` rejection + kill revocation. */
uint64_t hold_fs_main(void *region_base) {
    (void)region_base;
    for (;;) ixos_yield();
}

/* ==================== 4. Root / Shell Orchestrator SIP ==================== */
uint64_t fs_shell_root_main(void *region_base, uint64_t root_req, uint64_t root_resp,
                            uint64_t account) {
    (void)region_base;
    struct ixos_fs_resp_view r;
    uint64_t aid = 0;

    /* 1. Create directory hierarchy & atomic CoW files on Linux `--mount`. */
    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_MKDIR, "alice", "",
                            0, 0, 0, 0, 0, &r, &aid) != 0 || (r.status != 0 && r.status != -17))
        return 41;
    (void)ixos_drop_arena(aid);

    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_MKDIR, "alice/src", "",
                            0, 0, 0, 0, 0, &r, &aid) != 0 || (r.status != 0 && r.status != -17))
        return 42;
    (void)ixos_drop_arena(aid);

    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_MKDIR, "bob", "",
                            0, 0, 0, 0, 0, &r, &aid) != 0 || (r.status != 0 && r.status != -17))
        return 43;
    (void)ixos_drop_arena(aid);

    const char *hello = "Hello from IxOS Linux FS!";
    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_WRITE, "alice/src/hello.txt", "",
                            0, 0, IXOS_FS_O_ATOMIC, hello, ixos_fs_cstrlen(hello), &r, &aid) != 0 ||
        r.status != 0)
        return 44;
    (void)ixos_drop_arena(aid);

    const char *asec = "ALICE_PRIVATE";
    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_WRITE, "alice/secret.txt", "",
                            0, 0, IXOS_FS_O_ATOMIC, asec, ixos_fs_cstrlen(asec), &r, &aid) != 0 ||
        r.status != 0)
        return 45;
    (void)ixos_drop_arena(aid);

    const char *bsec = "BOB_TOP_SECRET";
    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_WRITE, "bob/secret.txt", "",
                            0, 0, IXOS_FS_O_ATOMIC, bsec, ixos_fs_cstrlen(bsec), &r, &aid) != 0 ||
        r.status != 0)
        return 46;
    (void)ixos_drop_arena(aid);

    /* Test RENAME + UNLINK lifecycle! */
    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_WRITE, "alice/tmp.txt", "",
                            0, 0, IXOS_FS_O_ATOMIC, "temp", 4, &r, &aid) != 0 || r.status != 0)
        return 47;
    (void)ixos_drop_arena(aid);

    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_RENAME,
                            "alice/tmp.txt", "alice/renamed.txt", 0, 0, 0, 0, 0, &r, &aid) != 0 ||
        r.status != 0)
        return 48;
    (void)ixos_drop_arena(aid);

    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_UNLINK, "alice/renamed.txt", "",
                            0, 0, 0, 0, 0, &r, &aid) != 0 || r.status != 0)
        return 49;
    (void)ixos_drop_arena(aid);

    /* 2. Mint nested attenuated DirCaps: root -> alice (RW) -> alice/src (RO)! */
    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_MINT_SUBDIR, "alice", "",
                            0, 0, 1 /* RW */, 0, 0, &r, &aid) != 0 || r.status != 0)
        return 50;
    uint64_t alice_req  = r.sub_req_cid;
    uint64_t alice_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    if (ixos_fs_call_native(alice_req, alice_resp, IXOS_FS_REQ_MINT_SUBDIR, "src", "",
                            0, 0, 0 /* RO! */, 0, 0, &r, &aid) != 0 || r.status != 0)
        return 51;
    uint64_t src_req  = r.sub_req_cid;
    uint64_t src_resp = r.sub_resp_cid;
    (void)ixos_drop_arena(aid);

    /* 3. Alice reads `src/hello.txt` and holds the PF_R FrozenArena so Worker hits page cache! */
    struct ixos_fs_resp_view alice_r;
    uint64_t alice_aid = 0;
    if (ixos_fs_call_native(alice_req, alice_resp, IXOS_FS_REQ_READ, "src/hello.txt", "",
                            0, 4096, 0, 0, 0, &alice_r, &alice_aid) != 0 || alice_r.status != 0)
        return 52;
    uint64_t alice_ptr = alice_r.raw_root;

    /* 4. Delegate ONLY the attenuated RO `alice/src` DirCap to `fs_worker_main`! */
    int64_t done_cid = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1);
    if (done_cid < 0) { (void)ixos_drop_arena(alice_aid); return 53; }

    struct ixos_spawn_arg sa[4];
    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    sa[0].arg0 = src_req; sa[0].offset = 0; sa[0].cls = 0;
    for (int i = 0; i < 4; i++) sa[0].type_addr[i] = IXOS_FS_REQ_TYPE[i];

    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV;
    sa[1].arg0 = src_resp; sa[1].offset = 0; sa[1].cls = 0;
    for (int i = 0; i < 4; i++) sa[1].type_addr[i] = IXOS_FS_RESP_TYPE[i];

    sa[2].kind = IXOS_SPAWN_ARG_WORD;
    sa[2].arg0 = 1ULL; sa[2].offset = 0; sa[2].cls = 0;
    for (int i = 0; i < 4; i++) sa[2].type_addr[i] = NAT_WORD_TYPE[i];

    sa[3].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    sa[3].arg0 = (uint64_t)done_cid; sa[3].offset = 0; sa[3].cls = 0;
    for (int i = 0; i < 4; i++) sa[3].type_addr[i] = NAT_WORD_TYPE[i];

    if (ixos_spawn_typed(account, FS_WORKER_ADDR, sa, 4) < 0) {
        (void)ixos_drop_arena(alice_aid);
        return 54;
    }

    struct ixos_msg dm;
    dm.kind = 0; dm.value = 0; dm.handle = 0;
    if (ixos_ipc_recv((uint64_t)done_cid, 4, &dm) != 0 || dm.kind != IXOS_MSG_INLINE_WORD) {
        (void)ixos_drop_arena(alice_aid);
        return 55;
    }
    uint64_t worker_ptr = dm.value;
    (void)ixos_drop_arena(alice_aid);

    if (worker_ptr != alice_ptr) return 56; /* MUST be exact same PF_R cached slab pointer! */

    struct log_buf lb;
    lb.len = 0;
    lg_str(&lb, "SHELL_FS_OK cache_hit_ptr=");
    lg_hex64(&lb, alice_ptr);
    lg_str(&lb, " exact_match=true\n");
    lg_flush(&lb);

    /* 5. Cleanly shut down the Linux FS SIP via root DirCap. */
    if (ixos_fs_call_native(root_req, root_resp, IXOS_FS_REQ_QUIT, "", "",
                            0, 0, 0, 0, 0, &r, &aid) != 0 || r.status != 0)
        return 57;
    (void)ixos_drop_arena(aid);
    return 0;
}

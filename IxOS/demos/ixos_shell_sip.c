/*
 * Capability-Native IxOS Shell + Content-Addressed Catalog/Store SIP (`ixos_shell_sip.c`)
 *
 * Designed from first principles around IxOS capabilities rather than POSIX/bash:
 *   - No ambient `/` or `$PATH` in the Monitor Core: the Shell holds an explicit root
 *     `DirCap` `(fs_req, fs_resp)` to the Linux FS Driver SIP (native `IxCC` `FsReq`/`FsResp`
 *     ABI pinned by real 256-bit α-invariant Ixon v5 hashes) and spawns its own unprivileged
 *     Catalog/Store SIP over typed channels `(cat_req, cat_resp)`.
 *   - Least-privilege launching (`run <app> [--ro [dir] | --rw [dir] | --mock]`):
 *       * Compute apps receive ZERO filesystem capability.
 *       * FS-capable Ix apps receive ONLY an attenuated `DirCap` minted for the requested
 *         directory (defaulting to read-only on the current scope!) — OR `--mock` dynamically
 *         instantiates an unprivileged in-memory Mock FS SIP and wires the app directly to it!
 *   - Hardware zero-copy `PF_R` pure-Ix analysis (`analyze <file>`): reads a Linux file into
 *     the FS SIP's `PF_R` page cache and passes that exact `PF_R` `FsResp` slab zero-copy to
 *     100% pure Ix `IxFsMod.analyzeResp` (`EntryKind.pure`) via `ixos_call_typed`.
 *   - Supports both live interactive TTY (`run_ixos_shell_demo.sh --interactive`) and scripted
 *     sessions with cooperative `ixos_yield` on stdin `-EAGAIN`.
 */

#include "ixos_fs_abi.h"

/* Typed IPC channel digests for Shell <-> Catalog/Store & completion notifications. */
static const uint64_t CATALOG_REQ_TYPE[4] = {
    0x000000000000c001ULL, 0ULL, 0ULL, 0x0000000000000001ULL
};
static const uint64_t CATALOG_RESP_TYPE[4] = {
    0x000000000000c002ULL, 0ULL, 0ULL, 0x0000000000000002ULL
};
static const uint64_t NAT_WORD_TYPE[4] = {
    0x000000000000f503ULL, 0ULL, 0ULL, 0x0000000000000003ULL
};

/* Well-known content addresses for the Shell's service peers & demo catalog entries. */
static const uint64_t CATALOG_ADDR[4] = {
    0x4444444444444444ULL, 0x4444444444444444ULL,
    0x4444444444444444ULL, 0x4444444444440002ULL
};
static const uint64_t MOCK_FS_ADDR[4] = {
    0x000000000000f500ULL, 0ULL, 0ULL, 0x0000000000000003ULL
};
static const uint64_t IX_ANALYZE_ADDR[4] = {
    0x000000000000a501ULL, 0ULL, 0ULL, 0x0000000000000001ULL
};

#define CAT_OP_LIST         1ULL
#define CAT_OP_SEARCH       2ULL
#define CAT_OP_RESOLVE      3ULL
#define CAT_OP_ALIAS        4ULL
#define CAT_OP_QUIT         5ULL
#define CAT_OP_FETCH_IMAGE  6ULL
#define CAT_OP_FETCH_STREAM 7ULL

/* Declared launch capability profile for each Catalog entry. */
#define CAP_COMPUTE        0ULL /* Pure compute / step SIP: gets ZERO FS capability! */
#define CAP_FS_ACTOR       1ULL /* Pure Ix Actor requiring [chanSend FsReq, chanRecv FsResp, chanSend Nat] */
#define CAP_FS_PURE        2ULL /* Pure Ix function taking [frozen FsResp, chanSend Nat] -> Nat */
#define CAP_STREAM_SRC     3ULL /* Pure Ix Bridge: [chanSend FsReq, chanRecv FsResp, chanSend Stream, chanSend Nat] */
#define CAP_STREAM_XFORM   4ULL /* Pure Ix Stream: [chanRecv Stream, chanSend Stream, chanSend Nat] */
#define CAP_STREAM_WC      5ULL /* Pure Ix Sink:   [chanRecv Stream, chanSend Nat] */
#define CAP_STREAM_FS_SINK 6ULL /* Pure Ix Bridge: [chanRecv Stream, chanRecv FsResp, chanSend FsReq, chanSend Nat] */

#define STORE_BLOB_MAGIC   0x53544F5245424C4BULL
#define STORE_STREAM_MAGIC 0x53545245414D434BULL
#define STORE_CHUNK_CAP    65480ULL /* Fits with 48B header inside a single 64 KiB slab */

struct store_image_blob {
    uint64_t magic;
    uint64_t byte_len;
    int64_t  status;
    uint8_t  bytes[65500];
};

struct store_stream_chunk {
    uint64_t magic;
    uint64_t seq;
    uint64_t byte_len;
    uint64_t is_last;
    int64_t  status;
    uint64_t reserved;
    uint8_t  bytes[STORE_CHUNK_CAP];
};

#define MAX_CATALOG_ENTRIES 32
#define MAX_REPLY_ENTRIES   24

struct catalog_entry {
    char     name[32];
    char     tags[64];
    char     summary[96];
    char     store_file[32];
    uint64_t target_addr[4];
    uint64_t cap_kind; /* CAP_COMPUTE / CAP_FS_ACTOR / CAP_FS_PURE */
    int64_t  code_id;  /* >= 0 if loaded in Monitor Function Registry, < 0 otherwise */
};

struct catalog_req {
    uint64_t op;
    char     arg1[64];
    char     arg2[64];
};

struct catalog_resp {
    int64_t              status;
    uint64_t             count;
    char                 note[96];
    struct catalog_entry entries[MAX_REPLY_ENTRIES];
};

/* ---------- Minimal Freestanding Output & String Helpers ---------- */

struct out_buf {
    char     data[2048];
    uint64_t len;
};

static void ob_flush(struct out_buf *ob) {
    if (ob->len > 0) {
        (void)ixos_io(IXOS_IO_WRITE_RAW, 1, ob->data, ob->len);
        ob->len = 0;
    }
}

static void ob_char(struct out_buf *ob, char c) {
    if (ob->len >= sizeof(ob->data)) ob_flush(ob);
    ob->data[ob->len++] = c;
}

static void ob_str(struct out_buf *ob, const char *s) {
    while (*s != '\0') ob_char(ob, *s++);
}

static void ob_pad(struct out_buf *ob, uint64_t have, uint64_t width) {
    while (have < width) { ob_char(ob, ' '); have++; }
}

static void ob_u64(struct out_buf *ob, uint64_t v) {
    char rev[24];
    int r = 0;
    if (v == 0) {
        rev[r++] = '0';
    } else {
        while (v > 0) {
            rev[r++] = (char)('0' + (v % 10));
            v /= 10;
        }
    }
    while (r > 0) ob_char(ob, rev[--r]);
}

static void ob_hex64(struct out_buf *ob, uint64_t v) {
    static const char hex[17] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        ob_char(ob, hex[(v >> (60 - 4 * i)) & 0xFULL]);
    }
}

static void ob_digest_short(struct out_buf *ob, const uint64_t d[4]) {
    static const char hex[17] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) ob_char(ob, hex[(d[0] >> (60 - 4 * i)) & 0xFULL]);
    ob_str(ob, "..");
    for (int i = 12; i < 16; i++) ob_char(ob, hex[(d[3] >> (60 - 4 * i)) & 0xFULL]);
}

static void ob_digest_full(struct out_buf *ob, const uint64_t d[4]) {
    ob_hex64(ob, d[0]);
    ob_hex64(ob, d[1]);
    ob_hex64(ob, d[2]);
    ob_hex64(ob, d[3]);
}

static void ob_errno_name(struct out_buf *ob, int64_t st) {
    int64_t e = (st < 0) ? -st : st;
    if (e == 1)       ob_str(ob, "EPERM");
    else if (e == 2)  ob_str(ob, "ENOENT");
    else if (e == 12) ob_str(ob, "ENOMEM");
    else if (e == 13) ob_str(ob, "EACCES");
    else if (e == 17) ob_str(ob, "EEXIST");
    else if (e == 20) ob_str(ob, "ENOTDIR");
    else if (e == 21) ob_str(ob, "EISDIR");
    else if (e == 22) ob_str(ob, "EINVAL");
    else if (e == 32) ob_str(ob, "EPIPE");
    else if (e == 39) ob_str(ob, "ENOTEMPTY");
    else if (e == 40) ob_str(ob, "ELOOP");
    else { ob_str(ob, "ERR#"); ob_u64(ob, (uint64_t)e); }
}

static void str_copy(char *dst, uint64_t cap, const char *src) {
    uint64_t i = 0;
    if (src) {
        while (i + 1 < cap && src[i] != '\0') {
            dst[i] = src[i];
            i++;
        }
    }
    dst[i] = '\0';
}

static uint64_t str_len(const char *s) {
    uint64_t n = 0;
    while (s[n] != '\0') n++;
    return n;
}

static int str_eq(const char *a, const char *b) {
    uint64_t i = 0;
    while (a[i] != '\0' && b[i] != '\0') {
        if (a[i] != b[i]) return 0;
        i++;
    }
    return a[i] == b[i];
}

static char ascii_lower(char c) {
    return (c >= 'A' && c <= 'Z') ? (char)(c + ('a' - 'A')) : c;
}

static int str_starts_with_ci(const char *s, const char *pfx) {
    uint64_t i = 0;
    while (pfx[i] != '\0') {
        if (s[i] == '\0' || ascii_lower(s[i]) != ascii_lower(pfx[i])) return 0;
        i++;
    }
    return 1;
}

static int str_contains_ci(const char *hay, const char *needle) {
    if (needle[0] == '\0') return 1;
    uint64_t hlen = str_len(hay);
    uint64_t nlen = str_len(needle);
    if (nlen > hlen) return 0;
    for (uint64_t i = 0; i + nlen <= hlen; i++) {
        uint64_t j = 0;
        while (j < nlen && ascii_lower(hay[i + j]) == ascii_lower(needle[j])) j++;
        if (j == nlen) return 1;
    }
    return 0;
}

static int parse_u64(const char *s, uint64_t *out) {
    if (!s || s[0] == '\0') return 0;
    uint64_t acc = 0;
    for (uint64_t i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return 0;
        acc = acc * 10ULL + (uint64_t)(s[i] - '0');
    }
    *out = acc;
    return 1;
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

static int parse_digest_hex(const char *s, uint64_t out[4]) {
    if (str_len(s) != 64) return 0;
    for (int w = 0; w < 4; w++) {
        uint64_t acc = 0;
        for (int i = 0; i < 16; i++) {
            int nib = hex_nibble(s[w * 16 + i]);
            if (nib < 0) return 0;
            acc = (acc << 4) | (uint64_t)nib;
        }
        out[w] = acc;
    }
    return 1;
}

static void digest_to_hex_buf(const uint64_t d[4], char buf[65]) {
    static const char hex[17] = "0123456789abcdef";
    for (int w = 0; w < 4; w++) {
        for (int i = 0; i < 16; i++) {
            buf[w * 16 + i] = hex[(d[w] >> (60 - 4 * i)) & 0xFULL];
        }
    }
    buf[64] = '\0';
}

static void copy_entry(struct catalog_entry *dst, const struct catalog_entry *src) {
    str_copy(dst->name, sizeof(dst->name), src->name);
    str_copy(dst->tags, sizeof(dst->tags), src->tags);
    str_copy(dst->summary, sizeof(dst->summary), src->summary);
    str_copy(dst->store_file, sizeof(dst->store_file), src->store_file);
    for (int i = 0; i < 4; i++) dst->target_addr[i] = src->target_addr[i];
    dst->cap_kind = src->cap_kind;
    dst->code_id  = src->code_id;
}

/* ============================================================================
 * 1. CATALOG + STORE SIP (Unprivileged Name/Tag Discovery & Image Store)
 * ============================================================================ */

static void seed_entry(struct catalog_entry *e, const char *name, const char *tags,
                       const char *summary, const char *store_file, uint64_t cap_kind,
                       uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3) {
    str_copy(e->name, sizeof(e->name), name);
    str_copy(e->tags, sizeof(e->tags), tags);
    str_copy(e->summary, sizeof(e->summary), summary);
    str_copy(e->store_file, sizeof(e->store_file), store_file ? store_file : "");
    e->target_addr[0] = w0;
    e->target_addr[1] = w1;
    e->target_addr[2] = w2;
    e->target_addr[3] = w3;
    e->cap_kind = cap_kind;
    e->code_id  = -2;
}

uint64_t catalog_main(void *region_base, uint64_t req_chan, uint64_t resp_chan) {
    (void)region_base;

    struct catalog_entry *table = (struct catalog_entry *)ixos_slab_alloc(4);
    if (!table) return 1;

    uint64_t n_entries = 0;
    /* 100% pure Ix FS SIPs (each independent `.ixsip` package loaded dynamically from Store!). */
    seed_entry(&table[n_entries++], "ix-read", "ix fs reader pure-ix zero-copy stream",
               "100% Ix actor: streams hello.txt via DirCap or MockFS", "ix_reader.ixsip",
               CAP_FS_ACTOR, 0x000000000000a501ULL, 0ULL, 0ULL, 0x0000000000000002ULL);
    seed_entry(&table[n_entries++], "ix-write", "ix fs writer pure-ix atomic",
               "100% Ix actor: atomically writes & verifies ix_note.txt (needs --rw)", "ix_writer.ixsip",
               CAP_FS_ACTOR, 0x000000000000a501ULL, 0ULL, 0ULL, 0x0000000000000003ULL);
    seed_entry(&table[n_entries++], "ix-bigfile", "ix fs chunked multi-slab stream",
               "100% Ix actor: writes & streams 10KB multi-chunk big_ix.txt (--rw)", "ix_bigfile.ixsip",
               CAP_FS_ACTOR, 0x000000000000a501ULL, 0ULL, 0ULL, 0x0000000000000005ULL);
    seed_entry(&table[n_entries++], "ix-analyze", "ix fs pure zero-copy wc",
               "100% Ix pure fn: zero-copy PF_R file stats (use: analyze <file>)", "ix_analyze.ixsip",
               CAP_FS_PURE,  0x000000000000a501ULL, 0ULL, 0ULL, 0x0000000000000001ULL);
    /* 100% pure Ix typed zero-copy stream pipeline stages (multi-entry > 64 KiB `ix_streams.ixsip`!). */
    seed_entry(&table[n_entries++], "ix-src-hello", "ix stream pipe src fs hello",
               "100% Ix source: streams hello.txt -> Chan StreamMsg", "ix_streams.ixsip",
               CAP_STREAM_SRC,     0x000000000000a601ULL, 0ULL, 0ULL, 0x0000000000000001ULL);
    seed_entry(&table[n_entries++], "ix-src-big", "ix stream pipe src fs big multi-chunk",
               "100% Ix source: streams 10KB big_ix.txt (3 chunks) -> Stream", "ix_streams.ixsip",
               CAP_STREAM_SRC,     0x000000000000a601ULL, 0ULL, 0ULL, 0x0000000000000002ULL);
    seed_entry(&table[n_entries++], "ix-upper", "ix stream pipe xform upper ascii",
               "100% Ix transform: Stream -> ASCII uppercase -> Stream", "ix_streams.ixsip",
               CAP_STREAM_XFORM,   0x000000000000a601ULL, 0ULL, 0ULL, 0x0000000000000003ULL);
    seed_entry(&table[n_entries++], "ix-pass", "ix stream pipe xform zero-copy passthrough",
               "100% Ix transform: zero-copy PF_R ArenaId passthrough", "ix_streams.ixsip",
               CAP_STREAM_XFORM,   0x000000000000a601ULL, 0ULL, 0ULL, 0x0000000000000004ULL);
    seed_entry(&table[n_entries++], "ix-wc", "ix stream pipe sink stats wc",
               "100% Ix sink: streaming TextStats + EOF checksum verifier", "ix_streams.ixsip",
               CAP_STREAM_WC,      0x000000000000a601ULL, 0ULL, 0ULL, 0x0000000000000005ULL);
    seed_entry(&table[n_entries++], "ix-save", "ix stream pipe sink fs write",
               "100% Ix sink: writes Stream -> out_stream.txt (needs --rw)", "ix_streams.ixsip",
               CAP_STREAM_FS_SINK, 0x000000000000a601ULL, 0ULL, 0ULL, 0x0000000000000006ULL);
    /* 100% pure Ix compute SIP (on-demand load from Store, ZERO FS capability). */
    seed_entry(&table[n_entries++], "ix-fib", "ix ixcc math compute store",
               "100% Ix StepMachine fib(n) (no FS cap; on-demand Store load)", "ix_fib.ixsip",
               CAP_COMPUTE,  0x5555555555555555ULL, 0x5555555555555555ULL,
               0x5555555555555555ULL, 0x5555555555550001ULL);
    /* Pre-loaded lightweight compute / scheduler SIPs (ZERO FS capability). */
    seed_entry(&table[n_entries++], "fib", "math compute fibonacci",
               "Compute Fibonacci(n) natively (arg: n; no FS cap)", "",
               CAP_COMPUTE,  0x3333333333333333ULL, 0x3333333333333333ULL,
               0x3333333333333333ULL, 0x3333333333330001ULL);
    seed_entry(&table[n_entries++], "primes", "math compute sieve",
               "Count primes <= limit cooperatively (arg: limit; no FS cap)", "",
               CAP_COMPUTE,  0x3333333333333333ULL, 0x3333333333333333ULL,
               0x3333333333333333ULL, 0x3333333333330002ULL);
    seed_entry(&table[n_entries++], "sleeper", "sched background kill",
               "Background worker holding 1 slab until terminated via kill", "",
               CAP_COMPUTE,  0x3333333333333333ULL, 0x3333333333333333ULL,
               0x3333333333333333ULL, 0x3333333333330004ULL);

    for (;;) {
        struct ixos_msg msg;
        msg.kind = 0; msg.value = 0; msg.handle = 0;
        if (ixos_ipc_recv(req_chan, 4, &msg) != 0) break;
        if (msg.kind != IXOS_MSG_FROZEN) {
            if (msg.kind == IXOS_MSG_OWNED && msg.value != 0ULL) {
                (void)ixos_slab_free((void *)(uintptr_t)msg.value);
            }
            break;
        }

        const struct catalog_req *req = (const struct catalog_req *)(uintptr_t)msg.value;

        if (req->op == CAT_OP_FETCH_STREAM) {
            char fname[64];
            str_copy(fname, sizeof(fname), req->arg1);
            (void)ixos_drop_arena(msg.handle);

            uint64_t offset = 0ULL;
            uint64_t seq = 0ULL;
            int stream_broken = 0;
            for (; seq < IXOS_CODE_MAX_CHUNKS; seq++) {
                struct store_stream_chunk *ck =
                    (struct store_stream_chunk *)ixos_slab_alloc(4);
                if (!ck) { stream_broken = 1; break; }
                ck->magic    = STORE_STREAM_MAGIC;
                ck->seq      = seq;
                ck->byte_len = 0ULL;
                ck->is_last  = 1ULL;
                ck->status   = -2;
                ck->reserved = 0ULL;

                if (fname[0] != '\0') {
                    struct ixos_store_read_req sreq;
                    sreq.name   = fname;
                    sreq.offset = offset;
                    int64_t got = ixos_io(IXOS_IO_READ_STORE_AT,
                                          (uint64_t)(uintptr_t)&sreq,
                                          ck->bytes, STORE_CHUNK_CAP);
                    if (got < 0) {
                        ck->status  = got;
                        ck->is_last = 1ULL;
                    } else if (got == 0) {
                        ck->byte_len = 0ULL;
                        ck->status   = (seq == 0ULL) ? -2 : 0;
                        ck->is_last  = 1ULL;
                    } else {
                        ck->byte_len = (uint64_t)got;
                        ck->status   = 0;
                        ck->is_last  = ((uint64_t)got < STORE_CHUNK_CAP ||
                                        seq + 1ULL >= IXOS_CODE_MAX_CHUNKS) ? 1ULL : 0ULL;
                        offset += (uint64_t)got;
                    }
                }
                uint64_t last = ck->is_last; /* read BEFORE OWNED transfer revokes PROT_RW! */
                if (ixos_ipc_send_blocking(resp_chan, IXOS_MSG_OWNED,
                                           (uint64_t)(uintptr_t)ck, 0,
                                           CATALOG_RESP_TYPE) != 0) {
                    (void)ixos_slab_free(ck);
                    stream_broken = 1;
                    break;
                }
                if (last) break;
            }
            if (stream_broken) break;
            continue;
        }

        if (req->op == CAT_OP_FETCH_IMAGE) {
            struct store_image_blob *blob = (struct store_image_blob *)ixos_slab_alloc(4);
            if (!blob) {
                (void)ixos_drop_arena(msg.handle);
                break;
            }
            blob->magic = STORE_BLOB_MAGIC;
            blob->byte_len = 0;
            blob->status = -2;
            if (req->arg1[0] != '\0') {
                int64_t got = ixos_io(IXOS_IO_READ_STORE, (uint64_t)(uintptr_t)req->arg1,
                                      blob->bytes, sizeof(blob->bytes));
                if (got > 0) {
                    blob->byte_len = (uint64_t)got;
                    blob->status = 0;
                } else {
                    blob->status = got;
                }
            }
            (void)ixos_drop_arena(msg.handle);
            if (ixos_ipc_send(resp_chan, IXOS_MSG_OWNED, (uint64_t)(uintptr_t)blob, 0,
                              CATALOG_RESP_TYPE) != 0) {
                (void)ixos_slab_free(blob);
                break;
            }
            continue;
        }

        struct catalog_resp *resp = (struct catalog_resp *)ixos_slab_alloc(4);
        if (!resp) {
            (void)ixos_drop_arena(msg.handle);
            break;
        }
        resp->status  = 0;
        resp->count   = 0;
        resp->note[0] = '\0';
        uint64_t should_quit = 0;

        if (req->op == CAT_OP_LIST) {
            for (uint64_t i = 0; i < n_entries && resp->count < MAX_REPLY_ENTRIES; i++) {
                table[i].code_id = ixos_lookup_entry(table[i].target_addr);
                copy_entry(&resp->entries[resp->count++], &table[i]);
            }
        } else if (req->op == CAT_OP_SEARCH) {
            char hexbuf[65];
            for (uint64_t i = 0; i < n_entries && resp->count < MAX_REPLY_ENTRIES; i++) {
                digest_to_hex_buf(table[i].target_addr, hexbuf);
                if (str_contains_ci(table[i].name, req->arg1) ||
                    str_contains_ci(table[i].tags, req->arg1) ||
                    str_contains_ci(table[i].summary, req->arg1) ||
                    str_contains_ci(hexbuf, req->arg1)) {
                    table[i].code_id = ixos_lookup_entry(table[i].target_addr);
                    copy_entry(&resp->entries[resp->count++], &table[i]);
                }
            }
        } else if (req->op == CAT_OP_RESOLVE) {
            int64_t found = -1;
            for (uint64_t i = 0; i < n_entries; i++) {
                if (str_eq(table[i].name, req->arg1)) { found = (int64_t)i; break; }
            }
            if (found < 0 && req->arg1[0] != '\0') {
                uint64_t hits = 0;
                int64_t last_hit = -1;
                for (uint64_t i = 0; i < n_entries; i++) {
                    if (str_starts_with_ci(table[i].name, req->arg1)) {
                        hits++; last_hit = (int64_t)i;
                    }
                }
                if (hits == 1) found = last_hit;
                else if (hits > 1) {
                    resp->status = -3;
                    str_copy(resp->note, sizeof(resp->note), "ambiguous prefix; try 'find'");
                }
            }
            if (found >= 0) {
                table[found].code_id = ixos_lookup_entry(table[found].target_addr);
                copy_entry(&resp->entries[0], &table[found]);
                resp->count = 1;
                resp->status = 0;
            } else if (resp->status == 0) {
                resp->status = -2;
                str_copy(resp->note, sizeof(resp->note), "not in catalog");
            }
        } else if (req->op == CAT_OP_ALIAS) {
            int64_t src_idx = -1;
            for (uint64_t i = 0; i < n_entries; i++) {
                if (str_eq(table[i].name, req->arg2)) { src_idx = (int64_t)i; break; }
            }
            if (src_idx < 0) {
                resp->status = -2;
                str_copy(resp->note, sizeof(resp->note), "source app not found");
            } else if (n_entries >= MAX_CATALOG_ENTRIES) {
                resp->status = -1;
                str_copy(resp->note, sizeof(resp->note), "catalog full");
            } else {
                copy_entry(&table[n_entries], &table[src_idx]);
                str_copy(table[n_entries].name, sizeof(table[n_entries].name), req->arg1);
                table[n_entries].code_id = ixos_lookup_entry(table[n_entries].target_addr);
                copy_entry(&resp->entries[0], &table[n_entries]);
                n_entries++;
                resp->count = 1;
                resp->status = 0;
            }
        } else if (req->op == CAT_OP_QUIT) {
            resp->status = 0;
            should_quit = 1;
        } else {
            resp->status = -1;
        }

        (void)ixos_drop_arena(msg.handle);
        if (ixos_ipc_send(resp_chan, IXOS_MSG_OWNED, (uint64_t)(uintptr_t)resp, 0,
                          CATALOG_RESP_TYPE) != 0) {
            (void)ixos_slab_free(resp);
            break;
        }
        if (should_quit) break;
    }

    (void)ixos_slab_free(table);
    return 0;
}

/* ============================================================================
 * 2. CAPABILITY-NATIVE IXOS SHELL SIP (`ixos_shell_main`)
 * ============================================================================ */

struct line_reader {
    char     buf[1024];
    uint64_t pos;
    uint64_t end;
    int      eof;
};

struct shell_state {
    uint64_t          fs_req;
    uint64_t          fs_resp;
    uint64_t          cat_req;
    uint64_t          cat_resp;
    uint64_t          account;
    uint64_t          session_rw;  /* 1 = rw, 0 = locked ro */
    char              scope[256];  /* "" for root "/", else "docs" or "docs/sub" */
    struct out_buf    ob;
    struct line_reader lr;
};

static int read_line(struct line_reader *lr, char *out, uint64_t cap) {
    uint64_t olen = 0;
    for (;;) {
        while (lr->pos < lr->end) {
            char c = lr->buf[lr->pos++];
            if (c == '\r') continue;
            if (c == '\n') { out[olen] = '\0'; return 1; }
            if (olen + 1 < cap) out[olen++] = c;
        }
        if (lr->eof) {
            if (olen > 0) { out[olen] = '\0'; return 1; }
            return 0;
        }
        int64_t n = ixos_io(IXOS_IO_READ, 0, lr->buf, sizeof(lr->buf));
        if (n == -11) { /* -EAGAIN: yield cooperatively! */
            ixos_yield();
            continue;
        }
        if (n <= 0) {
            lr->eof = 1;
            if (olen > 0) { out[olen] = '\0'; return 1; }
            return 0;
        }
        lr->pos = 0;
        lr->end = (uint64_t)n;
    }
}

/* Resolve `arg` relative to `scope` into clean FS path (`""` -> `"."`, no leading `/`). */
static int join_scope_path(const char *scope, const char *arg, char out[256]) {
    if (!arg || arg[0] == '\0' || (arg[0] == '.' && arg[1] == '\0')) {
        if (scope[0] == '\0') { out[0] = '.'; out[1] = '\0'; return 1; }
        str_copy(out, 256, scope);
        return 1;
    }
    /* Strip leading '/' to mean relative to mounted root DirCap. */
    if (arg[0] == '/') {
        const char *p = arg + 1;
        if (p[0] == '\0') { out[0] = '.'; out[1] = '\0'; return 1; }
        str_copy(out, 256, p);
        return 1;
    }
    if (scope[0] == '\0') {
        str_copy(out, 256, arg);
        return 1;
    }
    uint64_t sl = str_len(scope);
    uint64_t al = str_len(arg);
    if (sl + 1 + al >= 256) return 0;
    for (uint64_t i = 0; i < sl; i++) out[i] = scope[i];
    out[sl] = '/';
    for (uint64_t i = 0; i <= al; i++) out[sl + 1 + i] = arg[i];
    return 1;
}

static void ob_scope(struct out_buf *ob, const char *scope) {
    ob_char(ob, '/');
    if (scope[0] != '\0') ob_str(ob, scope);
}

static struct catalog_resp *query_catalog(struct shell_state *sh,
                                          uint64_t op, const char *a1, const char *a2) {
    struct catalog_req *q = (struct catalog_req *)ixos_slab_alloc(4);
    if (!q) return 0;
    q->op = op;
    str_copy(q->arg1, sizeof(q->arg1), a1 ? a1 : "");
    str_copy(q->arg2, sizeof(q->arg2), a2 ? a2 : "");

    int64_t aid = ixos_freeze_arena(q, CATALOG_REQ_TYPE);
    if (aid < 0) { (void)ixos_slab_free(q); return 0; }
    if (ixos_ipc_send(sh->cat_req, IXOS_MSG_FROZEN, (uint64_t)aid, 0, CATALOG_REQ_TYPE) != 0) {
        (void)ixos_drop_arena((uint64_t)aid);
        return 0;
    }
    (void)ixos_drop_arena((uint64_t)aid);

    struct ixos_msg reply;
    reply.kind = 0; reply.value = 0; reply.handle = 0;
    if (ixos_ipc_recv(sh->cat_resp, 4, &reply) != 0 || reply.kind != IXOS_MSG_OWNED) {
        return 0;
    }
    return (struct catalog_resp *)(uintptr_t)reply.value;
}

/* Ensure `target` is loaded in the Monitor; stream `store_file` (up to 2 MiB!) from Store SIP if needed. */
static int64_t ensure_loaded(struct shell_state *sh, const uint64_t target[4],
                             const char *name, const char *store_file) {
    int64_t cid = ixos_lookup_entry(target);
    if (cid >= 0) return cid;
    if (!store_file || store_file[0] == '\0') return -2;

    ob_str(&sh->ob, "  [store] fetching '");
    ob_str(&sh->ob, store_file);
    ob_str(&sh->ob, "' for '");
    ob_str(&sh->ob, name);
    ob_str(&sh->ob, "'...\n");
    ob_flush(&sh->ob);

    struct catalog_req *q = (struct catalog_req *)ixos_slab_alloc(4);
    if (!q) return -12;
    q->op = CAT_OP_FETCH_STREAM;
    str_copy(q->arg1, sizeof(q->arg1), store_file);
    q->arg2[0] = '\0';

    int64_t aid = ixos_freeze_arena(q, CATALOG_REQ_TYPE);
    if (aid < 0) { (void)ixos_slab_free(q); return -5; }
    if (ixos_ipc_send_blocking(sh->cat_req, IXOS_MSG_FROZEN, (uint64_t)aid, 0,
                               CATALOG_REQ_TYPE) != 0) {
        (void)ixos_drop_arena((uint64_t)aid);
        return -5;
    }
    (void)ixos_drop_arena((uint64_t)aid);

    void *slabs[IXOS_CODE_MAX_CHUNKS];
    uint64_t n_slabs = 0ULL;
    struct ixos_code_iovec iov;
    iov.count = 0ULL;
    iov.total_len = 0ULL;
    uint64_t total_bytes = 0ULL;
    int fetch_ok = 1;

    for (;;) {
        struct ixos_msg reply;
        reply.kind = 0; reply.value = 0; reply.handle = 0;
        if (ixos_ipc_recv(sh->cat_resp, 4, &reply) != 0 || reply.kind != IXOS_MSG_OWNED) {
            fetch_ok = 0;
            break;
        }
        struct store_stream_chunk *ck = (struct store_stream_chunk *)(uintptr_t)reply.value;
        if (n_slabs < IXOS_CODE_MAX_CHUNKS) {
            slabs[n_slabs++] = ck;
        } else {
            (void)ixos_slab_free(ck);
            fetch_ok = 0;
            break;
        }
        if (ck->magic != STORE_STREAM_MAGIC || ck->status != 0) {
            fetch_ok = 0;
        } else if (ck->byte_len > 0ULL) {
            if (ck->byte_len > STORE_CHUNK_CAP || iov.count >= IXOS_CODE_MAX_CHUNKS) {
                fetch_ok = 0;
            } else {
                iov.chunks[iov.count].ptr = ck->bytes;
                iov.chunks[iov.count].len = ck->byte_len;
                iov.count++;
                total_bytes += ck->byte_len;
            }
        }
        if (ck->is_last) break;
    }

    int64_t res = -2;
    if (fetch_ok && iov.count > 0ULL && total_bytes > 0ULL) {
        iov.total_len = total_bytes;
        int64_t loaded_cid = (iov.count == 1ULL)
            ? ixos_load_code(iov.chunks[0].ptr, iov.chunks[0].len)
            : ixos_load_code_chunks(&iov);
        if (loaded_cid >= 0) {
            if (iov.count == 1ULL) {
                ob_str(&sh->ob, "  [admit] loaded '");
                ob_str(&sh->ob, store_file);
                ob_str(&sh->ob, "' (");
                ob_u64(&sh->ob, total_bytes);
                ob_str(&sh->ob, "B) -> code=");
                ob_u64(&sh->ob, (uint64_t)loaded_cid);
                ob_str(&sh->ob, "\n");
            } else {
                ob_str(&sh->ob, "  [admit] streamed '");
                ob_str(&sh->ob, store_file);
                ob_str(&sh->ob, "' (");
                ob_u64(&sh->ob, total_bytes);
                ob_str(&sh->ob, "B in ");
                ob_u64(&sh->ob, iov.count);
                ob_str(&sh->ob, " chunks) -> code=");
                ob_u64(&sh->ob, (uint64_t)loaded_cid);
                ob_str(&sh->ob, "\n");
            }
            ob_flush(&sh->ob);
            res = ixos_lookup_entry(target);
        }
    }
    for (uint64_t i = 0; i < n_slabs; i++) {
        (void)ixos_slab_free(slabs[i]);
    }
    return res;
}

static void print_catalog_entries(struct out_buf *ob, const struct catalog_resp *resp) {
    if (resp->count == 0) {
        ob_str(ob, "  (no matches)\n");
        ob_flush(ob);
        return;
    }
    for (uint64_t i = 0; i < resp->count; i++) {
        const struct catalog_entry *e = &resp->entries[i];
        ob_str(ob, "  ");
        ob_str(ob, e->name);
        ob_pad(ob, str_len(e->name), 13);
        if (e->cap_kind == CAP_FS_ACTOR)            ob_str(ob, "[ix:fs-actor] ");
        else if (e->cap_kind == CAP_FS_PURE)        ob_str(ob, "[ix:fs-pure]  ");
        else if (e->cap_kind == CAP_STREAM_SRC)     ob_str(ob, "[ix:src]      ");
        else if (e->cap_kind == CAP_STREAM_XFORM)   ob_str(ob, "[ix:xform]    ");
        else if (e->cap_kind == CAP_STREAM_WC)      ob_str(ob, "[ix:wc]       ");
        else if (e->cap_kind == CAP_STREAM_FS_SINK) ob_str(ob, "[ix:sink]     ");
        else                                        ob_str(ob, "[compute]     ");

        if (e->code_id >= 0) {
            ob_str(ob, "loaded   ");
        } else if (e->store_file[0] != '\0') {
            ob_str(ob, "in-store ");
        } else {
            ob_str(ob, "missing  ");
        }
        ob_digest_short(ob, e->target_addr);
        ob_str(ob, "  ");
        ob_str(ob, e->summary);
        ob_str(ob, "\n");
    }
    ob_flush(ob);
}

static void print_readdir_table(struct out_buf *ob, const struct ixos_ixcc_bytes_ref *br) {
    if (br->len == 0) {
        ob_str(ob, "  (empty directory)\n");
        ob_flush(ob);
        return;
    }
    /* Format from tender `IXOS_IO_FS_READDIR`: "<F|D> <size> <name>\n" */
    uint64_t i = 0;
    while (i < br->len) {
        char kind = (char)ixos_ixcc_byte_at(br, i);
        while (i < br->len && ixos_ixcc_byte_at(br, i) != ' ' && ixos_ixcc_byte_at(br, i) != '\t' &&
               ixos_ixcc_byte_at(br, i) != '\n') i++;
        if (i < br->len && (ixos_ixcc_byte_at(br, i) == ' ' || ixos_ixcc_byte_at(br, i) == '\t')) i++;
        char szbuf[32];
        uint64_t sn = 0;
        while (i < br->len && ixos_ixcc_byte_at(br, i) != ' ' && ixos_ixcc_byte_at(br, i) != '\t' &&
               ixos_ixcc_byte_at(br, i) != '\n') {
            if (sn + 1 < sizeof(szbuf)) szbuf[sn++] = (char)ixos_ixcc_byte_at(br, i);
            i++;
        }
        szbuf[sn] = '\0';
        if (i < br->len && (ixos_ixcc_byte_at(br, i) == ' ' || ixos_ixcc_byte_at(br, i) == '\t')) i++;
        char namebuf[256];
        uint64_t nn = 0;
        while (i < br->len && ixos_ixcc_byte_at(br, i) != '\n') {
            if (nn + 1 < sizeof(namebuf)) namebuf[nn++] = (char)ixos_ixcc_byte_at(br, i);
            i++;
        }
        namebuf[nn] = '\0';
        if (i < br->len && ixos_ixcc_byte_at(br, i) == '\n') i++;

        ob_str(ob, (kind == 'D') ? "  dir   " : "  file  ");
        if (kind == 'D') {
            ob_str(ob, "       -  ");
        } else {
            ob_pad(ob, sn, 7);
            ob_str(ob, szbuf);
            ob_str(ob, "B  ");
        }
        ob_str(ob, namebuf);
        if (kind == 'D') ob_char(ob, '/');
        ob_char(ob, '\n');
    }
    ob_flush(ob);
}

static uint64_t split_tokens(char *line, char *toks[12]) {
    uint64_t n = 0;
    char *p = line;
    while (*p != '\0' && n < 12) {
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '\0') break;
        toks[n++] = p;
        while (*p != '\0' && *p != ' ' && *p != '\t') p++;
        if (*p != '\0') *p++ = '\0';
    }
    return n;
}

/* Split command + first argument + raw remaining text (for `write <file> <text...>`). */
static int split_write_cmd(char *line, char **out_file, char **out_text) {
    char *p = line;
    while (*p == ' ' || *p == '\t') p++;
    while (*p != '\0' && *p != ' ' && *p != '\t') p++; /* skip "write" */
    while (*p == ' ' || *p == '\t') p++;
    if (*p == '\0') return 0;
    *out_file = p;
    while (*p != '\0' && *p != ' ' && *p != '\t') p++;
    if (*p == '\0') {
        *out_text = p;
        return 1;
    }
    *p++ = '\0';
    while (*p == ' ' || *p == '\t') p++;
    *out_text = p;
    return 1;
}

static void cmd_help(struct out_buf *ob) {
    ob_str(ob,
        "IxOS Capability-Native Shell Commands:\n"
        "  Session & Capabilities:\n"
        "    caps                         Show active typed capabilities & scope\n"
        "    where                        Show current directory scope & mode\n"
        "    lock                         Attenuate this shell session to read-only\n"
        "    help                         Show this reference\n"
        "  Filesystem (native IxCC FsReq/FsResp over DirCap):\n"
        "    ls [path]                    List directory entries\n"
        "    enter <dir> | up | root      Navigate directory scope\n"
        "    read <file>                  Zero-copy PF_R read (shows page-cache slab)\n"
        "    write <file> <text...>       Atomic copy-on-write file write\n"
        "    mkdir <dir>                  Create directory\n"
        "    mv <old> <new>               Rename file or directory\n"
        "    rm <path> | rmdir <dir>      Remove file or empty directory\n"
        "    info <path>                  Show file/dir metadata\n"
        "    analyze <file>               Zero-copy PF_R handoff to pure Ix analyzer!\n"
        "  Apps, Store & Scoped Launching:\n"
        "    apps                         List catalog apps, caps & Monitor load status\n"
        "    find <keyword>               Search catalog by name, tag, cap, or hash\n"
        "    inspect <name>               Show full 256-bit Ixon hash & capabilities\n"
        "    load <name>                  Fetch .ixsip from Store & admit via ixos_load_code\n"
        "    alias <new> <existing>       Register local alias in Catalog SIP\n"
        "    run <app> [--ro [dir] | --rw [dir] | --mock] [args...]\n"
        "                                 Launch app with explicit attenuated capability\n"
        "                                 (FS apps default to --ro on current scope!)\n"
        "    pipe <src> -> <xform> [-> <sink>] [--ro [dir] | --rw [dir]]\n"
        "                                 Run concurrent Monitor-typed zero-copy stream\n"
        "                                 pipeline across cores (Chan IxOS.Stream.StreamMsg)\n"
        "    kill <sipId>                 Terminate a running SIP\n"
        "    quit                         Cleanly shut down FS, Catalog & Shell\n");
    ob_flush(ob);
}

static void cmd_run(struct shell_state *sh, char *toks[12], uint64_t ntok) {
    if (ntok < 2) {
        ob_str(&sh->ob, "  usage: run <app|hash64> [--ro [dir] | --rw [dir] | --mock] [args...]\n");
        ob_flush(&sh->ob);
        return;
    }
    const char *app = toks[1];
    uint64_t target[4];
    char resolved_name[32];
    char store_file[32];
    uint64_t cap_kind = CAP_COMPUTE;
    store_file[0] = '\0';
    int have_target = 0;

    if (parse_digest_hex(app, target)) {
        str_copy(resolved_name, sizeof(resolved_name), "<hash>");
        have_target = 1;
    } else {
        struct catalog_resp *r = query_catalog(sh, CAT_OP_RESOLVE, app, "");
        if (!r) {
            ob_str(&sh->ob, "  error: catalog IPC failed\n");
            ob_flush(&sh->ob);
            return;
        }
        if (r->status == 0 && r->count == 1) {
            for (int i = 0; i < 4; i++) target[i] = r->entries[0].target_addr[i];
            str_copy(resolved_name, sizeof(resolved_name), r->entries[0].name);
            str_copy(store_file, sizeof(store_file), r->entries[0].store_file);
            cap_kind = r->entries[0].cap_kind;
            have_target = 1;
        } else {
            ob_str(&sh->ob, "  unknown app '");
            ob_str(&sh->ob, app);
            ob_str(&sh->ob, "' (");
            ob_str(&sh->ob, r->note);
            ob_str(&sh->ob, ")\n");
            ob_flush(&sh->ob);
        }
        (void)ixos_slab_free(r);
    }
    if (!have_target) return;

    if (cap_kind == CAP_FS_PURE) {
        ob_str(&sh->ob, "  '");
        ob_str(&sh->ob, resolved_name);
        ob_str(&sh->ob, "' is a pure FsResp function — invoke via 'analyze <file>'\n");
        ob_flush(&sh->ob);
        return;
    }
    if (cap_kind == CAP_STREAM_SRC || cap_kind == CAP_STREAM_XFORM ||
        cap_kind == CAP_STREAM_WC  || cap_kind == CAP_STREAM_FS_SINK) {
        ob_str(&sh->ob, "  '");
        ob_str(&sh->ob, resolved_name);
        ob_str(&sh->ob, "' is a typed Stream stage — compose via 'pipe <src> -> ...'\n");
        ob_flush(&sh->ob);
        return;
    }

    int64_t code_id = ensure_loaded(sh, target, resolved_name, store_file);
    if (code_id < 0) {
        ob_str(&sh->ob, "  '");
        ob_str(&sh->ob, resolved_name);
        ob_str(&sh->ob, "' is not loaded in Monitor or Store\n");
        ob_flush(&sh->ob);
        return;
    }

    /* Parse optional capability grant flags: --ro [dir] | --rw [dir] | --mock */
    int use_mock = 0;
    uint64_t want_rw = 0; /* Least privilege default: read-only! */
    const char *cap_dir = ".";
    uint64_t arg_idx = 2;

    if (arg_idx < ntok && str_eq(toks[arg_idx], "--mock")) {
        use_mock = 1;
        arg_idx++;
    } else if (arg_idx < ntok && (str_eq(toks[arg_idx], "--ro") || str_eq(toks[arg_idx], "--rw"))) {
        want_rw = str_eq(toks[arg_idx], "--rw") ? 1ULL : 0ULL;
        arg_idx++;
        if (arg_idx < ntok && toks[arg_idx][0] != '-') {
            cap_dir = toks[arg_idx++];
        }
    }

    if (cap_kind == CAP_COMPUTE) {
        uint64_t a0 = 0, a1 = 0, a2 = 0;
        if (arg_idx < ntok)     (void)parse_u64(toks[arg_idx++], &a0);
        if (arg_idx < ntok)     (void)parse_u64(toks[arg_idx++], &a1);
        if (arg_idx < ntok)     (void)parse_u64(toks[arg_idx++], &a2);
        int64_t child = ixos_spawn(sh->account, target, a0, a1, a2);
        if (child < 0) {
            ob_str(&sh->ob, "  spawn failed for '");
            ob_str(&sh->ob, resolved_name);
            ob_str(&sh->ob, "'\n");
        } else {
            ob_str(&sh->ob, "  [run] '");
            ob_str(&sh->ob, resolved_name);
            ob_str(&sh->ob, "' cap=none (compute-only) -> sip=");
            ob_u64(&sh->ob, (uint64_t)child);
            ob_str(&sh->ob, "\n");
        }
        ob_flush(&sh->ob);
        ixos_yield();
        return;
    }

    /* CAP_FS_ACTOR: bind either MockFS or an attenuated DirCap from Linux FS SIP! */
    uint64_t child_req = 0, child_resp = 0;
    char grant_desc[300];
    grant_desc[0] = '\0';

    if (use_mock) {
        int64_t mreq  = ixos_open_chan(IXOS_SELF_SIP, IXOS_FS_REQ_TYPE, 4);
        int64_t mresp = ixos_open_chan(IXOS_SELF_SIP, IXOS_FS_RESP_TYPE, 4);
        if (mreq < 0 || mresp < 0) {
            ob_str(&sh->ob, "  error: failed to open MockFS channels\n");
            ob_flush(&sh->ob);
            return;
        }
        struct ixos_spawn_arg msa[2];
        msa[0].kind = IXOS_SPAWN_ARG_CHAN_RECV; msa[0].arg0 = (uint64_t)mreq;  msa[0].offset = 0; msa[0].cls = 0;
        msa[1].kind = IXOS_SPAWN_ARG_CHAN_SEND; msa[1].arg0 = (uint64_t)mresp; msa[1].offset = 0; msa[1].cls = 0;
        for (int i = 0; i < 4; i++) {
            msa[0].type_addr[i] = IXOS_FS_REQ_TYPE[i];
            msa[1].type_addr[i] = IXOS_FS_RESP_TYPE[i];
        }
        if (ixos_spawn_typed(sh->account, MOCK_FS_ADDR, msa, 2) < 0) {
            ob_str(&sh->ob, "  error: failed to spawn MockFS SIP\n");
            ob_flush(&sh->ob);
            return;
        }
        child_req  = (uint64_t)mreq;
        child_resp = (uint64_t)mresp;
        str_copy(grant_desc, sizeof(grant_desc), "MockFS(virtual-ram, ro)");
    } else {
        if (want_rw && !sh->session_rw) {
            ob_str(&sh->ob, "  denied: shell session is locked read-only (cannot grant --rw)\n");
            ob_flush(&sh->ob);
            return;
        }
        char full_dir[256];
        if (!join_scope_path(sh->scope, cap_dir, full_dir)) {
            ob_str(&sh->ob, "  error: invalid directory path\n");
            ob_flush(&sh->ob);
            return;
        }
        struct ixos_fs_resp_view mr;
        uint64_t maid = 0;
        if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_MINT_SUBDIR,
                                full_dir, "", 0, 0, want_rw, 0, 0, &mr, &maid) != 0) {
            ob_str(&sh->ob, "  error: FS mintSubdir IPC failed\n");
            ob_flush(&sh->ob);
            return;
        }
        if (mr.status != 0) {
            ob_str(&sh->ob, "  cannot mint DirCap for '");
            ob_str(&sh->ob, full_dir);
            ob_str(&sh->ob, "': ");
            ob_errno_name(&sh->ob, mr.status);
            ob_str(&sh->ob, "\n");
            ob_flush(&sh->ob);
            (void)ixos_drop_arena(maid);
            return;
        }
        child_req  = mr.sub_req_cid;
        child_resp = mr.sub_resp_cid;
        (void)ixos_drop_arena(maid);

        /* Format human-readable grant summary: DirCap(/<dir>, ro|rw) */
        uint64_t p = 0;
        const char *pre = "DirCap(/";
        for (uint64_t i = 0; pre[i] != '\0'; i++) grant_desc[p++] = pre[i];
        if (!(full_dir[0] == '.' && full_dir[1] == '\0')) {
            for (uint64_t i = 0; full_dir[i] != '\0' && p < 260; i++) grant_desc[p++] = full_dir[i];
        }
        const char *suf = want_rw ? ", rw)" : ", ro)";
        for (uint64_t i = 0; suf[i] != '\0' && p < 295; i++) grant_desc[p++] = suf[i];
        grant_desc[p] = '\0';
    }

    int64_t done_cid = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1);
    if (done_cid < 0) {
        ob_str(&sh->ob, "  error: failed to open done channel\n");
        ob_flush(&sh->ob);
        return;
    }

    struct ixos_spawn_arg sa[3];
    sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[0].arg0 = child_req;           sa[0].offset = 0; sa[0].cls = 0;
    sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = child_resp;          sa[1].offset = 0; sa[1].cls = 0;
    sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = (uint64_t)done_cid;  sa[2].offset = 0; sa[2].cls = 0;
    for (int i = 0; i < 4; i++) {
        sa[0].type_addr[i] = IXOS_FS_REQ_TYPE[i];
        sa[1].type_addr[i] = IXOS_FS_RESP_TYPE[i];
        sa[2].type_addr[i] = NAT_WORD_TYPE[i];
    }

    int64_t child = ixos_spawn_typed(sh->account, target, sa, 3);
    if (child < 0) {
        ob_str(&sh->ob, "  spawn_typed rejected for '");
        ob_str(&sh->ob, resolved_name);
        ob_str(&sh->ob, "'\n");
        ob_flush(&sh->ob);
        return;
    }

    ob_str(&sh->ob, "  [run] '");
    ob_str(&sh->ob, resolved_name);
    ob_str(&sh->ob, "' granted ");
    ob_str(&sh->ob, grant_desc);
    ob_str(&sh->ob, " -> sip=");
    ob_u64(&sh->ob, (uint64_t)child);
    ob_str(&sh->ob, "\n");
    ob_flush(&sh->ob);

    struct ixos_msg dm;
    dm.kind = 0; dm.value = 0; dm.handle = 0;
    if (ixos_ipc_recv((uint64_t)done_cid, 4, &dm) == 0 && dm.kind == IXOS_MSG_INLINE_WORD) {
        ob_str(&sh->ob, "  [done] '");
        ob_str(&sh->ob, resolved_name);
        ob_str(&sh->ob, "' exited code=");
        ob_u64(&sh->ob, dm.value);
        if (dm.value != 0ULL) {
            ob_str(&sh->ob, " (");
            ob_errno_name(&sh->ob, (int64_t)dm.value);
            ob_str(&sh->ob, ")");
        }
        ob_str(&sh->ob, "\n");
        ob_flush(&sh->ob);
    }
}

/* Concurrent Monitor-typed zero-copy stream pipeline (`pipe <s0> -> <s1> [-> <s2>] [--ro|--rw]`). */
static void cmd_pipe(struct shell_state *sh, char *toks[12], uint64_t ntok) {
    if (ntok < 4) {
        ob_str(&sh->ob, "  usage: pipe <src> -> <stage2> [-> <stage3>] [--ro [dir] | --rw [dir]]\n");
        ob_flush(&sh->ob);
        return;
    }

    const char *stage_names[4];
    uint64_t n_stages = 0ULL;
    uint64_t want_rw  = 0ULL; /* Least privilege default: read-only sink! */
    const char *cap_dir = ".";

    uint64_t ti = 1ULL;
    while (ti < ntok) {
        if (str_eq(toks[ti], "--ro") || str_eq(toks[ti], "--rw")) {
            want_rw = str_eq(toks[ti], "--rw") ? 1ULL : 0ULL;
            ti++;
            if (ti < ntok && toks[ti][0] != '-') cap_dir = toks[ti++];
            break;
        }
        if (str_eq(toks[ti], "->")) { ti++; continue; }
        if (n_stages >= 4ULL) {
            ob_str(&sh->ob, "  error: pipeline supports at most 4 stages\n");
            ob_flush(&sh->ob);
            return;
        }
        stage_names[n_stages++] = toks[ti++];
    }

    if (n_stages < 2ULL) {
        ob_str(&sh->ob, "  error: pipeline needs at least 2 stages (e.g. pipe ix-src-hello -> ix-wc)\n");
        ob_flush(&sh->ob);
        return;
    }

    /* Resolve every stage in the Catalog & validate capability pipeline shape. */
    struct catalog_entry stages[4];
    for (uint64_t i = 0; i < n_stages; i++) {
        struct catalog_resp *r = query_catalog(sh, CAT_OP_RESOLVE, stage_names[i], "");
        if (!r) {
            ob_str(&sh->ob, "  error: catalog IPC failed\n");
            ob_flush(&sh->ob);
            return;
        }
        int ok = (r->status == 0 && r->count == 1);
        if (ok) copy_entry(&stages[i], &r->entries[0]);
        else {
            ob_str(&sh->ob, "  unknown stage '");
            ob_str(&sh->ob, stage_names[i]);
            ob_str(&sh->ob, "' (");
            ob_str(&sh->ob, r->note);
            ob_str(&sh->ob, ")\n");
            ob_flush(&sh->ob);
        }
        (void)ixos_slab_free(r);
        if (!ok) return;
    }

    if (stages[0].cap_kind != CAP_STREAM_SRC) {
        ob_str(&sh->ob, "  type error: first stage '"); ob_str(&sh->ob, stages[0].name);
        ob_str(&sh->ob, "' is not a Stream source\n"); ob_flush(&sh->ob); return;
    }
    for (uint64_t i = 1; i + 1 < n_stages; i++) {
        if (stages[i].cap_kind != CAP_STREAM_XFORM) {
            ob_str(&sh->ob, "  type error: middle stage '"); ob_str(&sh->ob, stages[i].name);
            ob_str(&sh->ob, "' is not a Stream -> Stream transform\n"); ob_flush(&sh->ob); return;
        }
    }
    uint64_t last_kind = stages[n_stages - 1].cap_kind;
    if (last_kind != CAP_STREAM_WC && last_kind != CAP_STREAM_FS_SINK) {
        ob_str(&sh->ob, "  type error: final stage '"); ob_str(&sh->ob, stages[n_stages - 1].name);
        ob_str(&sh->ob, "' is not a Stream sink\n"); ob_flush(&sh->ob); return;
    }

    if (last_kind == CAP_STREAM_FS_SINK && want_rw && !sh->session_rw) {
        ob_str(&sh->ob, "  denied: shell session is locked read-only (cannot grant --rw)\n");
        ob_flush(&sh->ob);
        return;
    }

    /* Stream-load any unloaded stage images (> 64 KiB multi-chunk Store loading!). */
    for (uint64_t i = 0; i < n_stages; i++) {
        if (ensure_loaded(sh, stages[i].target_addr, stages[i].name, stages[i].store_file) < 0) {
            ob_str(&sh->ob, "  error: could not load stage '");
            ob_str(&sh->ob, stages[i].name);
            ob_str(&sh->ob, "' from Store\n");
            ob_flush(&sh->ob);
            return;
        }
    }

    char full_dir[256];
    if (!join_scope_path(sh->scope, cap_dir, full_dir)) {
        ob_str(&sh->ob, "  error: invalid directory path\n");
        ob_flush(&sh->ob);
        return;
    }

    /* Mint attenuated RO DirCap for source stage 0 (source NEVER needs write!). */
    uint64_t src_req = 0ULL, src_resp = 0ULL;
    {
        struct ixos_fs_resp_view mr;
        uint64_t maid = 0ULL;
        if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_MINT_SUBDIR,
                                full_dir, "", 0, 0, 0ULL, 0, 0, &mr, &maid) != 0) {
            ob_str(&sh->ob, "  error: FS mintSubdir IPC failed for source\n");
            ob_flush(&sh->ob);
            return;
        }
        if (mr.status != 0) {
            ob_str(&sh->ob, "  cannot mint source DirCap: ");
            ob_errno_name(&sh->ob, mr.status);
            ob_str(&sh->ob, "\n");
            ob_flush(&sh->ob);
            (void)ixos_drop_arena(maid);
            return;
        }
        src_req  = mr.sub_req_cid;
        src_resp = mr.sub_resp_cid;
        (void)ixos_drop_arena(maid);
    }

    /* Mint attenuated DirCap (default RO, or RW if `--rw`) for FS sink if present. */
    uint64_t sink_req = 0ULL, sink_resp = 0ULL;
    if (last_kind == CAP_STREAM_FS_SINK) {
        struct ixos_fs_resp_view mr;
        uint64_t maid = 0ULL;
        if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_MINT_SUBDIR,
                                full_dir, "", 0, 0, want_rw, 0, 0, &mr, &maid) != 0) {
            ob_str(&sh->ob, "  error: FS mintSubdir IPC failed for sink\n");
            ob_flush(&sh->ob);
            return;
        }
        if (mr.status != 0) {
            ob_str(&sh->ob, "  cannot mint sink DirCap: ");
            ob_errno_name(&sh->ob, mr.status);
            ob_str(&sh->ob, "\n");
            ob_flush(&sh->ob);
            (void)ixos_drop_arena(maid);
            return;
        }
        sink_req  = mr.sub_req_cid;
        sink_resp = mr.sub_resp_cid;
        (void)ixos_drop_arena(maid);
    }

    /* Open Monitor-typed bounded StreamMsg channels (cap=2 for cooperative backpressure!) & done chans. */
    uint64_t stream_ch[3] = {0, 0, 0};
    uint64_t done_ch[4]   = {0, 0, 0, 0};
    for (uint64_t i = 0; i + 1 < n_stages; i++) {
        int64_t c = ixos_open_chan(IXOS_SELF_SIP, IXOS_STREAM_MSG_TYPE, 2);
        if (c < 0) { ob_str(&sh->ob, "  error: failed to open StreamMsg channel\n"); ob_flush(&sh->ob); return; }
        stream_ch[i] = (uint64_t)c;
    }
    for (uint64_t i = 0; i < n_stages; i++) {
        int64_t c = ixos_open_chan(IXOS_SELF_SIP, NAT_WORD_TYPE, 1);
        if (c < 0) { ob_str(&sh->ob, "  error: failed to open done channel\n"); ob_flush(&sh->ob); return; }
        done_ch[i] = (uint64_t)c;
    }

    /* Spawn stages BACKWARDS (sink -> middle -> source) so every downstream receiver is live first! */
    int64_t sips[4] = {-1, -1, -1, -1};
    for (int64_t si = (int64_t)n_stages - 1; si >= 0; si--) {
        uint64_t i = (uint64_t)si;
        struct ixos_spawn_arg sa[4];
        uint64_t nsa = 0ULL;
        uint64_t k = stages[i].cap_kind;

        if (k == CAP_STREAM_FS_SINK) {
            /* ch0=stream_in, ch1=fs_resp, ch2=fs_req, done=done_ch */
            sa[0].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[0].arg0 = stream_ch[i - 1]; sa[0].offset = 0; sa[0].cls = 0;
            sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = sink_resp;        sa[1].offset = 0; sa[1].cls = 0;
            sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = sink_req;         sa[2].offset = 0; sa[2].cls = 0;
            sa[3].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[3].arg0 = done_ch[i];       sa[3].offset = 0; sa[3].cls = 0;
            for (int w = 0; w < 4; w++) {
                sa[0].type_addr[w] = IXOS_STREAM_MSG_TYPE[w];
                sa[1].type_addr[w] = IXOS_FS_RESP_TYPE[w];
                sa[2].type_addr[w] = IXOS_FS_REQ_TYPE[w];
                sa[3].type_addr[w] = NAT_WORD_TYPE[w];
            }
            nsa = 4ULL;
        } else if (k == CAP_STREAM_WC) {
            /* ch0=stream_in, done=done_ch */
            sa[0].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[0].arg0 = stream_ch[i - 1]; sa[0].offset = 0; sa[0].cls = 0;
            sa[1].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[1].arg0 = done_ch[i];       sa[1].offset = 0; sa[1].cls = 0;
            for (int w = 0; w < 4; w++) {
                sa[0].type_addr[w] = IXOS_STREAM_MSG_TYPE[w];
                sa[1].type_addr[w] = NAT_WORD_TYPE[w];
            }
            nsa = 2ULL;
        } else if (k == CAP_STREAM_XFORM) {
            /* ch0=stream_in, ch1=stream_out, done=done_ch */
            sa[0].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[0].arg0 = stream_ch[i - 1]; sa[0].offset = 0; sa[0].cls = 0;
            sa[1].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[1].arg0 = stream_ch[i];     sa[1].offset = 0; sa[1].cls = 0;
            sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = done_ch[i];       sa[2].offset = 0; sa[2].cls = 0;
            for (int w = 0; w < 4; w++) {
                sa[0].type_addr[w] = IXOS_STREAM_MSG_TYPE[w];
                sa[1].type_addr[w] = IXOS_STREAM_MSG_TYPE[w];
                sa[2].type_addr[w] = NAT_WORD_TYPE[w];
            }
            nsa = 3ULL;
        } else { /* CAP_STREAM_SRC */
            /* ch0=fs_req, ch1=fs_resp, ch2=stream_out, done=done_ch */
            sa[0].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[0].arg0 = src_req;      sa[0].offset = 0; sa[0].cls = 0;
            sa[1].kind = IXOS_SPAWN_ARG_CHAN_RECV; sa[1].arg0 = src_resp;     sa[1].offset = 0; sa[1].cls = 0;
            sa[2].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[2].arg0 = stream_ch[0]; sa[2].offset = 0; sa[2].cls = 0;
            sa[3].kind = IXOS_SPAWN_ARG_CHAN_SEND; sa[3].arg0 = done_ch[0];   sa[3].offset = 0; sa[3].cls = 0;
            for (int w = 0; w < 4; w++) {
                sa[0].type_addr[w] = IXOS_FS_REQ_TYPE[w];
                sa[1].type_addr[w] = IXOS_FS_RESP_TYPE[w];
                sa[2].type_addr[w] = IXOS_STREAM_MSG_TYPE[w];
                sa[3].type_addr[w] = NAT_WORD_TYPE[w];
            }
            nsa = 4ULL;
        }

        sips[i] = ixos_spawn_typed(sh->account, stages[i].target_addr, sa, nsa);
        if (sips[i] < 0) {
            ob_str(&sh->ob, "  error: spawn_typed failed for pipeline stage '");
            ob_str(&sh->ob, stages[i].name);
            ob_str(&sh->ob, "'\n");
            ob_flush(&sh->ob);
            for (uint64_t j = i + 1; j < n_stages; j++) {
                if (sips[j] >= 0) (void)ixos_kill((uint64_t)sips[j]);
            }
            return;
        }
    }

    ob_str(&sh->ob, "  [pipe] ");
    for (uint64_t i = 0; i < n_stages; i++) {
        if (i > 0) ob_str(&sh->ob, " -> ");
        ob_str(&sh->ob, stages[i].name);
        ob_str(&sh->ob, "(sip=");
        ob_u64(&sh->ob, (uint64_t)sips[i]);
        ob_char(&sh->ob, ')');
    }
    ob_str(&sh->ob, " [Chan StreamMsg cap=2");
    if (last_kind == CAP_STREAM_FS_SINK) {
        ob_str(&sh->ob, want_rw ? ", sink=rw" : ", sink=ro");
    }
    ob_str(&sh->ob, "]\n");
    ob_flush(&sh->ob);

    /* Wait cleanly for EVERY stage to complete (sink -> upstream) and print exit summary! */
    uint64_t codes[4] = {0, 0, 0, 0};
    for (int64_t si = (int64_t)n_stages - 1; si >= 0; si--) {
        struct ixos_msg dm;
        dm.kind = 0; dm.value = 0; dm.handle = 0;
        if (ixos_ipc_recv(done_ch[si], 4, &dm) == 0 && dm.kind == IXOS_MSG_INLINE_WORD) {
            codes[si] = dm.value;
        }
    }
    ob_str(&sh->ob, "  [pipe-done]");
    for (uint64_t i = 0; i < n_stages; i++) {
        ob_char(&sh->ob, ' ');
        ob_str(&sh->ob, stages[i].name);
        ob_char(&sh->ob, '=');
        ob_u64(&sh->ob, codes[i]);
        if (codes[i] != 0ULL) {
            ob_char(&sh->ob, '(');
            ob_errno_name(&sh->ob, (int64_t)codes[i]);
            ob_char(&sh->ob, ')');
        }
    }
    ob_char(&sh->ob, '\n');
    ob_flush(&sh->ob);
}

uint64_t ixos_shell_main(void *region_base, uint64_t fs_req, uint64_t fs_resp, uint64_t account) {
    (void)region_base;

    struct shell_state *sh = (struct shell_state *)ixos_slab_alloc(4);
    if (!sh) return 1;
    sh->fs_req     = fs_req;
    sh->fs_resp    = fs_resp;
    sh->account    = account;
    sh->session_rw = 1;
    sh->scope[0]   = '\0';
    sh->ob.len     = 0;
    sh->lr.pos     = 0; sh->lr.end = 0; sh->lr.eof = 0;

    /* Bootstrap our unprivileged Catalog/Store SIP over typed channels (zero ambient global!). */
    int64_t creq  = ixos_open_chan(IXOS_SELF_SIP, CATALOG_REQ_TYPE, 8);
    int64_t cresp = ixos_open_chan(IXOS_SELF_SIP, CATALOG_RESP_TYPE, 8);
    if (creq < 0 || cresp < 0) { (void)ixos_slab_free(sh); return 2; }

    struct ixos_spawn_arg csa[2];
    csa[0].kind = IXOS_SPAWN_ARG_CHAN_RECV; csa[0].arg0 = (uint64_t)creq;  csa[0].offset = 0; csa[0].cls = 0;
    csa[1].kind = IXOS_SPAWN_ARG_CHAN_SEND; csa[1].arg0 = (uint64_t)cresp; csa[1].offset = 0; csa[1].cls = 0;
    for (int i = 0; i < 4; i++) {
        csa[0].type_addr[i] = CATALOG_REQ_TYPE[i];
        csa[1].type_addr[i] = CATALOG_RESP_TYPE[i];
    }
    if (ixos_spawn_typed(account, CATALOG_ADDR, csa, 2) < 0) {
        (void)ixos_slab_free(sh);
        return 3;
    }
    sh->cat_req  = (uint64_t)creq;
    sh->cat_resp = (uint64_t)cresp;

    ob_str(&sh->ob, "IxOS Capability Shell ready — type 'help', 'caps', 'ls', 'apps', or 'quit'\n");
    ob_flush(&sh->ob);

    char line[512];
    char raw_line[512];
    for (;;) {
        ob_str(&sh->ob, "ixos [");
        ob_scope(&sh->ob, sh->scope);
        ob_str(&sh->ob, sh->session_rw ? ":rw]> " : ":ro]> ");
        ob_flush(&sh->ob);

        if (!read_line(&sh->lr, line, sizeof(line))) {
            ob_str(&sh->ob, "\n");
            ob_flush(&sh->ob);
            break;
        }
        str_copy(raw_line, sizeof(raw_line), line);

        char *toks[12];
        uint64_t ntok = split_tokens(line, toks);
        if (ntok == 0) continue;
        const char *cmd = toks[0];

        if (str_eq(cmd, "quit") || str_eq(cmd, "exit")) {
            break;
        } else if (str_eq(cmd, "help")) {
            cmd_help(&sh->ob);
        } else if (str_eq(cmd, "where")) {
            ob_str(&sh->ob, "  ");
            ob_scope(&sh->ob, sh->scope);
            ob_str(&sh->ob, sh->session_rw ? " (rw)\n" : " (ro)\n");
            ob_flush(&sh->ob);
        } else if (str_eq(cmd, "lock")) {
            sh->session_rw = 0;
            ob_str(&sh->ob, "  session attenuated to read-only (ro) for all subsequent writes & runs\n");
            ob_flush(&sh->ob);
        } else if (str_eq(cmd, "caps")) {
            ob_str(&sh->ob, "  Capabilities held by this Shell session:\n");
            ob_str(&sh->ob, "    fs.dir   = ");
            ob_scope(&sh->ob, sh->scope);
            ob_str(&sh->ob, sh->session_rw ? " (rw) " : " (ro) ");
            ob_str(&sh->ob, "chans=(");
            ob_u64(&sh->ob, sh->fs_req);
            ob_str(&sh->ob, ",");
            ob_u64(&sh->ob, sh->fs_resp);
            ob_str(&sh->ob, ") proto=IxCC.FsReq/FsResp\n");
            ob_str(&sh->ob, "    catalog  = chans=(");
            ob_u64(&sh->ob, sh->cat_req);
            ob_str(&sh->ob, ",");
            ob_u64(&sh->ob, sh->cat_resp);
            ob_str(&sh->ob, ") Store+Discovery SIP\n");
            ob_str(&sh->ob, "    account  = ");
            ob_u64(&sh->ob, sh->account);
            ob_str(&sh->ob, "\n");
            ob_flush(&sh->ob);
        } else if (str_eq(cmd, "ls")) {
            char path[256];
            if (!join_scope_path(sh->scope, (ntok >= 2) ? toks[1] : ".", path)) {
                ob_str(&sh->ob, "  error: invalid path\n");
                ob_flush(&sh->ob);
                continue;
            }
            struct ixos_fs_resp_view r;
            uint64_t aid = 0;
            if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_READDIR,
                                    path, "", 0, 0, 0, 0, 0, &r, &aid) == 0) {
                if (r.status == 0) print_readdir_table(&sh->ob, &r.data);
                else {
                    ob_str(&sh->ob, "  ls failed: ");
                    ob_errno_name(&sh->ob, r.status);
                    ob_str(&sh->ob, "\n");
                    ob_flush(&sh->ob);
                }
                (void)ixos_drop_arena(aid);
            }
        } else if (str_eq(cmd, "enter")) {
            if (ntok < 2) {
                ob_str(&sh->ob, "  usage: enter <dir>\n");
                ob_flush(&sh->ob);
                continue;
            }
            char next_path[256];
            if (!join_scope_path(sh->scope, toks[1], next_path)) {
                ob_str(&sh->ob, "  error: invalid path\n");
                ob_flush(&sh->ob);
                continue;
            }
            struct ixos_fs_resp_view r;
            uint64_t aid = 0;
            if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_STAT,
                                    next_path, "", 0, 0, 0, 0, 0, &r, &aid) == 0) {
                if (r.status != 0) {
                    ob_str(&sh->ob, "  enter failed: ");
                    ob_errno_name(&sh->ob, r.status);
                    ob_str(&sh->ob, "\n");
                } else if (r.kind != IXOS_FS_KIND_DIR) {
                    ob_str(&sh->ob, "  enter failed: ENOTDIR\n");
                } else {
                    if (next_path[0] == '.' && next_path[1] == '\0') sh->scope[0] = '\0';
                    else str_copy(sh->scope, sizeof(sh->scope), next_path);
                    ob_str(&sh->ob, "  scope -> ");
                    ob_scope(&sh->ob, sh->scope);
                    ob_str(&sh->ob, "\n");
                }
                ob_flush(&sh->ob);
                (void)ixos_drop_arena(aid);
            }
        } else if (str_eq(cmd, "up")) {
            uint64_t sl = str_len(sh->scope);
            if (sl > 0) {
                int64_t last_slash = -1;
                for (uint64_t i = 0; i < sl; i++) {
                    if (sh->scope[i] == '/') last_slash = (int64_t)i;
                }
                if (last_slash < 0) sh->scope[0] = '\0';
                else sh->scope[last_slash] = '\0';
            }
            ob_str(&sh->ob, "  scope -> ");
            ob_scope(&sh->ob, sh->scope);
            ob_str(&sh->ob, "\n");
            ob_flush(&sh->ob);
        } else if (str_eq(cmd, "root")) {
            sh->scope[0] = '\0';
            ob_str(&sh->ob, "  scope -> /\n");
            ob_flush(&sh->ob);
        } else if (str_eq(cmd, "read")) {
            if (ntok < 2) { ob_str(&sh->ob, "  usage: read <file>\n"); ob_flush(&sh->ob); continue; }
            char path[256];
            if (!join_scope_path(sh->scope, toks[1], path)) { ob_str(&sh->ob, "  invalid path\n"); ob_flush(&sh->ob); continue; }
            uint64_t off = 0, chunks = 0, first_slab = 0, total_sz = 0;
            uint8_t last_byte = '\n';
            int read_err = 0;
            for (;;) {
                struct ixos_fs_resp_view r;
                uint64_t aid = 0;
                if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_READ,
                                        path, "", off, IXOS_FS_MAX_DATA, 0, 0, 0, &r, &aid) != 0) {
                    read_err = 1;
                    break;
                }
                if (r.status != 0) {
                    ob_str(&sh->ob, "  read failed: ");
                    ob_errno_name(&sh->ob, r.status);
                    ob_str(&sh->ob, "\n");
                    ob_flush(&sh->ob);
                    (void)ixos_drop_arena(aid);
                    read_err = 1;
                    break;
                }
                if (chunks == 0) { first_slab = r.raw_root; total_sz = r.file_size; }
                chunks++;
                for (uint64_t i = 0; i < r.data.len; i++) {
                    uint8_t b = ixos_ixcc_byte_at(&r.data, i);
                    ob_char(&sh->ob, (char)b);
                    last_byte = b;
                }
                uint64_t got = r.data.len;
                (void)ixos_drop_arena(aid);
                off += got;
                if (got == 0ULL || off >= total_sz || chunks >= 64ULL) break;
            }
            if (!read_err) {
                if (off == 0ULL || last_byte != '\n') ob_char(&sh->ob, '\n');
                ob_str(&sh->ob, "  [PF_R slab=0x");
                ob_hex64(&sh->ob, first_slab);
                ob_str(&sh->ob, " size=");
                ob_u64(&sh->ob, off);
                ob_str(&sh->ob, "B");
                if (chunks > 1ULL) {
                    ob_str(&sh->ob, " chunks=");
                    ob_u64(&sh->ob, chunks);
                }
                ob_str(&sh->ob, "]\n");
                ob_flush(&sh->ob);
            }
        } else if (str_eq(cmd, "write")) {
            if (!sh->session_rw) {
                ob_str(&sh->ob, "  write denied: shell session is locked read-only\n");
                ob_flush(&sh->ob);
                continue;
            }
            char *fname = 0, *text = 0;
            if (!split_write_cmd(raw_line, &fname, &text)) {
                ob_str(&sh->ob, "  usage: write <file> <text...>\n");
                ob_flush(&sh->ob);
                continue;
            }
            char path[256];
            if (!join_scope_path(sh->scope, fname, path)) { ob_str(&sh->ob, "  invalid path\n"); ob_flush(&sh->ob); continue; }
            uint64_t tlen = str_len(text);
            struct ixos_fs_resp_view r;
            uint64_t aid = 0;
            if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_WRITE,
                                    path, "", 0, 0, IXOS_FS_O_ATOMIC, text, tlen, &r, &aid) == 0) {
                if (r.status != 0) {
                    ob_str(&sh->ob, "  write failed: ");
                    ob_errno_name(&sh->ob, r.status);
                    ob_str(&sh->ob, "\n");
                } else {
                    ob_str(&sh->ob, "  wrote ");
                    ob_u64(&sh->ob, r.file_size);
                    ob_str(&sh->ob, "B atomically to /");
                    ob_str(&sh->ob, path);
                    ob_str(&sh->ob, "\n");
                }
                ob_flush(&sh->ob);
                (void)ixos_drop_arena(aid);
            }
        } else if (str_eq(cmd, "mkdir")) {
            if (!sh->session_rw) { ob_str(&sh->ob, "  mkdir denied: read-only session\n"); ob_flush(&sh->ob); continue; }
            if (ntok < 2) { ob_str(&sh->ob, "  usage: mkdir <dir>\n"); ob_flush(&sh->ob); continue; }
            char path[256];
            if (!join_scope_path(sh->scope, toks[1], path)) { ob_str(&sh->ob, "  invalid path\n"); ob_flush(&sh->ob); continue; }
            struct ixos_fs_resp_view r;
            uint64_t aid = 0;
            if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_MKDIR,
                                    path, "", 0, 0, 0, 0, 0, &r, &aid) == 0) {
                if (r.status == 0) { ob_str(&sh->ob, "  created /"); ob_str(&sh->ob, path); ob_str(&sh->ob, "/\n"); }
                else { ob_str(&sh->ob, "  mkdir failed: "); ob_errno_name(&sh->ob, r.status); ob_str(&sh->ob, "\n"); }
                ob_flush(&sh->ob);
                (void)ixos_drop_arena(aid);
            }
        } else if (str_eq(cmd, "rm") || str_eq(cmd, "rmdir")) {
            if (!sh->session_rw) { ob_str(&sh->ob, "  remove denied: read-only session\n"); ob_flush(&sh->ob); continue; }
            if (ntok < 2) { ob_str(&sh->ob, "  usage: rm <file> | rmdir <dir>\n"); ob_flush(&sh->ob); continue; }
            char path[256];
            if (!join_scope_path(sh->scope, toks[1], path)) { ob_str(&sh->ob, "  invalid path\n"); ob_flush(&sh->ob); continue; }
            uint64_t is_dir = str_eq(cmd, "rmdir") ? 1ULL : 0ULL;
            struct ixos_fs_resp_view r;
            uint64_t aid = 0;
            if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_UNLINK,
                                    path, "", 0, 0, is_dir, 0, 0, &r, &aid) == 0) {
                if (r.status == 0) { ob_str(&sh->ob, "  removed /"); ob_str(&sh->ob, path); ob_str(&sh->ob, "\n"); }
                else { ob_str(&sh->ob, "  remove failed: "); ob_errno_name(&sh->ob, r.status); ob_str(&sh->ob, "\n"); }
                ob_flush(&sh->ob);
                (void)ixos_drop_arena(aid);
            }
        } else if (str_eq(cmd, "mv")) {
            if (!sh->session_rw) { ob_str(&sh->ob, "  mv denied: read-only session\n"); ob_flush(&sh->ob); continue; }
            if (ntok < 3) { ob_str(&sh->ob, "  usage: mv <old> <new>\n"); ob_flush(&sh->ob); continue; }
            char p1[256], p2[256];
            if (!join_scope_path(sh->scope, toks[1], p1) || !join_scope_path(sh->scope, toks[2], p2)) {
                ob_str(&sh->ob, "  invalid path\n"); ob_flush(&sh->ob); continue;
            }
            struct ixos_fs_resp_view r;
            uint64_t aid = 0;
            if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_RENAME,
                                    p1, p2, 0, 0, 0, 0, 0, &r, &aid) == 0) {
                if (r.status == 0) { ob_str(&sh->ob, "  moved /"); ob_str(&sh->ob, p1); ob_str(&sh->ob, " -> /"); ob_str(&sh->ob, p2); ob_str(&sh->ob, "\n"); }
                else { ob_str(&sh->ob, "  mv failed: "); ob_errno_name(&sh->ob, r.status); ob_str(&sh->ob, "\n"); }
                ob_flush(&sh->ob);
                (void)ixos_drop_arena(aid);
            }
        } else if (str_eq(cmd, "info")) {
            char path[256];
            if (!join_scope_path(sh->scope, (ntok >= 2) ? toks[1] : ".", path)) {
                ob_str(&sh->ob, "  invalid path\n"); ob_flush(&sh->ob); continue;
            }
            struct ixos_fs_resp_view r;
            uint64_t aid = 0;
            if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_STAT,
                                    path, "", 0, 0, 0, 0, 0, &r, &aid) == 0) {
                if (r.status != 0) {
                    ob_str(&sh->ob, "  info failed: "); ob_errno_name(&sh->ob, r.status); ob_str(&sh->ob, "\n");
                } else {
                    ob_str(&sh->ob, "  path=/"); ob_str(&sh->ob, path);
                    ob_str(&sh->ob, (r.kind == IXOS_FS_KIND_DIR) ? " kind=dir size=" : " kind=file size=");
                    ob_u64(&sh->ob, r.file_size);
                    ob_str(&sh->ob, "B\n");
                }
                ob_flush(&sh->ob);
                (void)ixos_drop_arena(aid);
            }
        } else if (str_eq(cmd, "analyze")) {
            if (ntok < 2) { ob_str(&sh->ob, "  usage: analyze <file>\n"); ob_flush(&sh->ob); continue; }
            char path[256];
            if (!join_scope_path(sh->scope, toks[1], path)) { ob_str(&sh->ob, "  invalid path\n"); ob_flush(&sh->ob); continue; }
            if (ensure_loaded(sh, IX_ANALYZE_ADDR, "ix-analyze", "ix_analyze.ixsip") < 0) {
                ob_str(&sh->ob, "  error: could not load ix-analyze from Store\n");
                ob_flush(&sh->ob);
                continue;
            }
            struct ixos_fs_resp_view r;
            uint64_t aid = 0;
            if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_READ,
                                    path, "", 0, IXOS_FS_MAX_DATA, 0, 0, 0, &r, &aid) == 0) {
                if (r.status != 0) {
                    ob_str(&sh->ob, "  analyze read failed: ");
                    ob_errno_name(&sh->ob, r.status);
                    ob_str(&sh->ob, "\n");
                    ob_flush(&sh->ob);
                } else {
                    /* Pass EXACT PF_R page-cache arena ZERO-COPY to 100% pure Ix `analyzeResp`! */
                    struct ixos_spawn_arg arg;
                    arg.kind   = IXOS_SPAWN_ARG_FROZEN;
                    arg.arg0   = aid;
                    arg.offset = IXOS_IXCC_ROOT_OFFSET;
                    arg.cls    = 0;
                    for (int i = 0; i < 4; i++) arg.type_addr[i] = IXOS_FS_RESP_TYPE[i];

                    struct ixos_msg res;
                    res.kind = 0; res.value = 0; res.handle = 0;
                    if (ixos_call_typed(sh->account, IX_ANALYZE_ADDR, &arg, 1,
                                        NAT_WORD_TYPE, 0, &res) == 0 &&
                        res.kind == IXOS_MSG_INLINE_WORD) {
                        uint64_t packed = res.value;
                        uint64_t bsum   = packed & 0xFFFFFFULL;
                        uint64_t bytes  = (packed >> 24) & 0xFFFFULL;
                        uint64_t words  = (packed >> 40) & 0xFFFULL;
                        uint64_t lines  = (packed >> 52) & 0x3FFULL;
                        ob_str(&sh->ob, "  [ix:pure] /");
                        ob_str(&sh->ob, path);
                        ob_str(&sh->ob, " (zero-copy PF_R slab=0x");
                        ob_hex64(&sh->ob, r.raw_root);
                        ob_str(&sh->ob, "): bytes=");
                        ob_u64(&sh->ob, bytes);
                        ob_str(&sh->ob, " words=");
                        ob_u64(&sh->ob, words);
                        ob_str(&sh->ob, " lines=");
                        ob_u64(&sh->ob, lines);
                        ob_str(&sh->ob, " sum=");
                        ob_u64(&sh->ob, bsum);
                        ob_str(&sh->ob, "\n");
                    } else {
                        ob_str(&sh->ob, "  error: pure Ix analyzeResp call failed\n");
                    }
                    ob_flush(&sh->ob);
                }
                (void)ixos_drop_arena(aid);
            }
        } else if (str_eq(cmd, "apps")) {
            struct catalog_resp *r = query_catalog(sh, CAT_OP_LIST, "", "");
            if (r) { print_catalog_entries(&sh->ob, r); (void)ixos_slab_free(r); }
        } else if (str_eq(cmd, "find")) {
            const char *kw = (ntok >= 2) ? toks[1] : "";
            struct catalog_resp *r = query_catalog(sh, CAT_OP_SEARCH, kw, "");
            if (r) { print_catalog_entries(&sh->ob, r); (void)ixos_slab_free(r); }
        } else if (str_eq(cmd, "inspect")) {
            if (ntok < 2) { ob_str(&sh->ob, "  usage: inspect <name>\n"); ob_flush(&sh->ob); continue; }
            struct catalog_resp *r = query_catalog(sh, CAT_OP_RESOLVE, toks[1], "");
            if (r) {
                if (r->status == 0 && r->count == 1) {
                    const struct catalog_entry *e = &r->entries[0];
                    ob_str(&sh->ob, "  name   = "); ob_str(&sh->ob, e->name); ob_str(&sh->ob, "\n");
                    ob_str(&sh->ob, "  target = "); ob_digest_full(&sh->ob, e->target_addr); ob_str(&sh->ob, "\n");
                    ob_str(&sh->ob, "  caps   = ");
                    if (e->cap_kind == CAP_FS_ACTOR)            ob_str(&sh->ob, "DirCap (FsReq/FsResp)\n");
                    else if (e->cap_kind == CAP_FS_PURE)        ob_str(&sh->ob, "PF_R FsResp (pure)\n");
                    else if (e->cap_kind == CAP_STREAM_SRC)     ob_str(&sh->ob, "DirCap(ro) -> StreamOut (StreamMsg)\n");
                    else if (e->cap_kind == CAP_STREAM_XFORM)   ob_str(&sh->ob, "StreamIn -> StreamOut (StreamMsg)\n");
                    else if (e->cap_kind == CAP_STREAM_WC)      ob_str(&sh->ob, "StreamIn -> TextStats (StreamMsg)\n");
                    else if (e->cap_kind == CAP_STREAM_FS_SINK) ob_str(&sh->ob, "StreamIn -> DirCap (StreamMsg/FsReq)\n");
                    else                                        ob_str(&sh->ob, "none (compute-only)\n");
                    ob_str(&sh->ob, "  status = ");
                    if (e->code_id >= 0) { ob_str(&sh->ob, "loaded (code="); ob_u64(&sh->ob, (uint64_t)e->code_id); ob_str(&sh->ob, ")\n"); }
                    else if (e->store_file[0] != '\0') { ob_str(&sh->ob, "in-store ("); ob_str(&sh->ob, e->store_file); ob_str(&sh->ob, ")\n"); }
                    else ob_str(&sh->ob, "not loaded\n");
                } else {
                    ob_str(&sh->ob, "  not found: "); ob_str(&sh->ob, toks[1]); ob_str(&sh->ob, "\n");
                }
                ob_flush(&sh->ob);
                (void)ixos_slab_free(r);
            }
        } else if (str_eq(cmd, "load")) {
            if (ntok < 2) { ob_str(&sh->ob, "  usage: load <name>\n"); ob_flush(&sh->ob); continue; }
            struct catalog_resp *r = query_catalog(sh, CAT_OP_RESOLVE, toks[1], "");
            if (r) {
                if (r->status == 0 && r->count == 1) {
                    int64_t cid = ensure_loaded(sh, r->entries[0].target_addr,
                                                r->entries[0].name, r->entries[0].store_file);
                    if (cid >= 0) {
                        ob_str(&sh->ob, "  ready '"); ob_str(&sh->ob, r->entries[0].name);
                        ob_str(&sh->ob, "' (code="); ob_u64(&sh->ob, (uint64_t)cid); ob_str(&sh->ob, ")\n");
                    } else {
                        ob_str(&sh->ob, "  load failed for '"); ob_str(&sh->ob, toks[1]); ob_str(&sh->ob, "'\n");
                    }
                } else {
                    ob_str(&sh->ob, "  unknown app '"); ob_str(&sh->ob, toks[1]); ob_str(&sh->ob, "'\n");
                }
                ob_flush(&sh->ob);
                (void)ixos_slab_free(r);
            }
        } else if (str_eq(cmd, "alias")) {
            if (ntok < 3) { ob_str(&sh->ob, "  usage: alias <new> <existing>\n"); ob_flush(&sh->ob); continue; }
            struct catalog_resp *r = query_catalog(sh, CAT_OP_ALIAS, toks[1], toks[2]);
            if (r) {
                if (r->status == 0 && r->count == 1) {
                    ob_str(&sh->ob, "  aliased '"); ob_str(&sh->ob, toks[1]);
                    ob_str(&sh->ob, "' -> "); ob_digest_short(&sh->ob, r->entries[0].target_addr); ob_str(&sh->ob, "\n");
                } else {
                    ob_str(&sh->ob, "  alias failed: "); ob_str(&sh->ob, r->note); ob_str(&sh->ob, "\n");
                }
                ob_flush(&sh->ob);
                (void)ixos_slab_free(r);
            }
        } else if (str_eq(cmd, "run")) {
            cmd_run(sh, toks, ntok);
        } else if (str_eq(cmd, "pipe")) {
            cmd_pipe(sh, toks, ntok);
        } else if (str_eq(cmd, "kill")) {
            uint64_t sid = 0;
            if (ntok < 2 || !parse_u64(toks[1], &sid)) {
                ob_str(&sh->ob, "  usage: kill <sipId>\n");
            } else if (ixos_kill(sid) == 0) {
                ob_str(&sh->ob, "  killed sip="); ob_u64(&sh->ob, sid); ob_str(&sh->ob, "\n");
            } else {
                ob_str(&sh->ob, "  kill failed for sip="); ob_u64(&sh->ob, sid); ob_str(&sh->ob, "\n");
            }
            ob_flush(&sh->ob);
        } else if (str_eq(cmd, "wait")) {
            for (int w = 0; w < 20; w++) {
                volatile uint64_t spin = 0;
                for (uint64_t k = 0; k < 150000; k++) spin += k;
                ixos_yield();
            }
        } else {
            ob_str(&sh->ob, "  unknown command '");
            ob_str(&sh->ob, cmd);
            ob_str(&sh->ob, "' — type 'help' or 'run ");
            ob_str(&sh->ob, cmd);
            ob_str(&sh->ob, "'\n");
            ob_flush(&sh->ob);
        }
    }

    /* Cleanly shut down Catalog/Store SIP and Linux FS Driver SIP (0 leaked slabs!). */
    struct catalog_resp *bye = query_catalog(sh, CAT_OP_QUIT, "", "");
    if (bye) (void)ixos_slab_free(bye);

    struct ixos_fs_resp_view qresp;
    uint64_t qaid = 0;
    if (ixos_fs_call_native(sh->fs_req, sh->fs_resp, IXOS_FS_REQ_QUIT, "", "",
                            0, 0, 0, 0, 0, &qresp, &qaid) == 0) {
        (void)ixos_drop_arena(qaid);
    }

    ob_str(&sh->ob, "IxOS Capability Shell exited cleanly.\n");
    ob_flush(&sh->ob);
    (void)ixos_slab_free(sh);
    return 0;
}

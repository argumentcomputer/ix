/*
 * Interactive IxOS Shell + Content-Addressed Catalog SIP Demo (`shell_demo_sip.c`).
 *
 * Demonstrates how process discovery by human name works in IxOS without putting `$PATH`
 * or string names inside the verified Monitor Core:
 *
 *   1. `catalog` (unprivileged SIP):
 *        - Holds a searchable directory mapping human names/tags/descriptions -> 256-bit Ixon
 *          `targetAddr` hashes (plus dynamic user aliases via `alias <new> <existing>`).
 *        - Receives zero-copy frozen queries (`IXOS_MSG_FROZEN`, `PF_R`) from `shell` on
 *          `req_chan`, checks live load status against the Monitor with `ixos_lookup_entry`,
 *          and replies with a zero-copy unique slab (`IXOS_MSG_OWNED`) on `resp_chan`.
 *   2. `shell` (unprivileged SIP):
 *        - Reads user commands from stdin (`ixos_io(IXOS_IO_READ)` with cooperative `ixos_yield`
 *          on `-EAGAIN` so waiting for human input never starves a core).
 *        - Resolves names through `catalog` over typed zero-copy IPC (or accepts a raw 64-hex
 *          `targetAddr`), verifies availability via `ixos_lookup_entry`, and spawns child SIPs
 *          directly via `ixos_spawn(account, targetAddr, a0, a1, a2)`.
 */

#include "ixos_abi.h"

/* Typed IPC channel digests for Shell <-> Catalog communication. */
static const uint64_t CATALOG_REQ_TYPE[4] = {
    0x000000000000c001ULL, 0ULL, 0ULL, 0x0000000000000001ULL
};
static const uint64_t CATALOG_RESP_TYPE[4] = {
    0x000000000000c002ULL, 0ULL, 0ULL, 0x0000000000000002ULL
};

#define CAT_OP_LIST        1ULL
#define CAT_OP_SEARCH      2ULL
#define CAT_OP_RESOLVE     3ULL
#define CAT_OP_ALIAS       4ULL
#define CAT_OP_QUIT        5ULL
#define CAT_OP_FETCH_IMAGE 6ULL

#define STORE_BLOB_MAGIC 0x53544F5245424C4BULL

struct store_image_blob {
    uint64_t magic;
    uint64_t byte_len;
    int64_t  status;
    uint8_t  bytes[65500];
};

#define MAX_CATALOG_ENTRIES 32
#define MAX_REPLY_ENTRIES   16

struct catalog_entry {
    char     name[32];
    char     tags[64];
    char     summary[96];
    char     store_file[32];
    uint64_t target_addr[4];
    int64_t  code_id; /* >= 0 if loaded in Monitor Function Registry, < 0 if not loaded */
};

struct catalog_req {
    uint64_t op;
    char     arg1[64];
    char     arg2[64];
};

struct catalog_resp {
    int64_t              status; /* 0 = ok, -2 = not found, -1 = error */
    uint64_t             count;
    char                 note[96];
    struct catalog_entry entries[MAX_REPLY_ENTRIES];
};

/* ---------- Minimal Freestanding String & Formatting Helpers ---------- */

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
    static const char hex[16] = "0123456789abcdef";
    for (int i = 0; i < 16; i++) {
        ob_char(ob, hex[(v >> (60 - 4 * i)) & 0xFULL]);
    }
}

static void ob_digest_short(struct out_buf *ob, const uint64_t d[4]) {
    static const char hex[16] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) {
        ob_char(ob, hex[(d[0] >> (60 - 4 * i)) & 0xFULL]);
    }
    ob_str(ob, "..");
    for (int i = 12; i < 16; i++) {
        ob_char(ob, hex[(d[3] >> (60 - 4 * i)) & 0xFULL]);
    }
}

static void ob_digest_full(struct out_buf *ob, const uint64_t d[4]) {
    ob_hex64(ob, d[0]);
    ob_hex64(ob, d[1]);
    ob_hex64(ob, d[2]);
    ob_hex64(ob, d[3]);
}

static void str_copy(char *dst, uint64_t cap, const char *src) {
    uint64_t i = 0;
    while (i + 1 < cap && src[i] != '\0') {
        dst[i] = src[i];
        i++;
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
    static const char hex[16] = "0123456789abcdef";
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
    dst->code_id = src->code_id;
}

/* ============================================================================
 * 1. CATALOG + STORE SIP (Unprivileged Name/Tag Discovery & Image Store)
 * ============================================================================ */

static void seed_entry(struct catalog_entry *e, const char *name, const char *tags,
                       const char *summary, const char *store_file,
                       uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3) {
    str_copy(e->name, sizeof(e->name), name);
    str_copy(e->tags, sizeof(e->tags), tags);
    str_copy(e->summary, sizeof(e->summary), summary);
    str_copy(e->store_file, sizeof(e->store_file), store_file ? store_file : "");
    e->target_addr[0] = w0;
    e->target_addr[1] = w1;
    e->target_addr[2] = w2;
    e->target_addr[3] = w3;
    e->code_id = -2;
}

uint64_t catalog(void *region_base, uint64_t req_chan, uint64_t resp_chan, uint64_t account) {
    (void)region_base;
    (void)account;

    /* Store the catalog table inside a private 64 KiB slab. */
    struct catalog_entry *table = (struct catalog_entry *)ixos_slab_alloc(4);
    if (!table) return 1;

    uint64_t n_entries = 0;
    seed_entry(&table[n_entries++], "hello", "demo slab intro",
               "Allocate, read back, and free a 64 KiB slab", "",
               0x1111111111111111ULL, 0x1111111111111111ULL,
               0x1111111111111111ULL, 0x1111111111111111ULL);
    seed_entry(&table[n_entries++], "fib", "math compute fibonacci",
               "Compute Fibonacci(n) natively (arg: n)", "",
               0x3333333333333333ULL, 0x3333333333333333ULL,
               0x3333333333333333ULL, 0x3333333333330001ULL);
    seed_entry(&table[n_entries++], "primes", "math compute sieve",
               "Count primes <= limit cooperatively (arg: limit)", "",
               0x3333333333333333ULL, 0x3333333333333333ULL,
               0x3333333333333333ULL, 0x3333333333330002ULL);
    seed_entry(&table[n_entries++], "countdown", "sched multicore timer",
               "Multi-core cooperative countdown (args: id ticks)", "",
               0x3333333333333333ULL, 0x3333333333333333ULL,
               0x3333333333333333ULL, 0x3333333333330003ULL);
    seed_entry(&table[n_entries++], "sleeper", "sched daemon kill",
               "Background worker holding a slab until killed", "",
               0x3333333333333333ULL, 0x3333333333333333ULL,
               0x3333333333333333ULL, 0x3333333333330004ULL);
    seed_entry(&table[n_entries++], "leanfib", "lean ixcc math certified store",
               "Grounded IxCC-compiled Lean StepMachine fib(n) (on-demand load!)", "lean_fib.ixsip",
               0x5555555555555555ULL, 0x5555555555555555ULL,
               0x5555555555555555ULL, 0x5555555555550001ULL);
    seed_entry(&table[n_entries++], "unloaded", "demo missing test",
               "Catalog entry NOT loaded and NOT in Store (tests miss)", "",
               0x9999999999999999ULL, 0x9999999999999999ULL,
               0x9999999999999999ULL, 0x9999999999999999ULL);

    for (;;) {
        struct ixos_msg msg;
        msg.kind = 0; msg.value = 0; msg.handle = 0;
        if (ixos_ipc_recv(req_chan, 4, &msg) != 0) break;
        if (msg.kind != IXOS_MSG_FROZEN) break;

        const struct catalog_req *req = (const struct catalog_req *)(uintptr_t)msg.value;

        /* Special Store SIP path: fetch `.ixsip` bytes from `--store-dir` into a 64 KiB slab! */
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

        /* Build zero-copy owned response slab. */
        struct catalog_resp *resp = (struct catalog_resp *)ixos_slab_alloc(4);
        if (!resp) {
            (void)ixos_drop_arena(msg.handle);
            break;
        }
        resp->status = 0;
        resp->count = 0;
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
            /* 1. Exact name match first. */
            int64_t found = -1;
            for (uint64_t i = 0; i < n_entries; i++) {
                if (str_eq(table[i].name, req->arg1)) {
                    found = (int64_t)i;
                    break;
                }
            }
            /* 2. Fallback: unique case-insensitive prefix match! */
            if (found < 0 && req->arg1[0] != '\0') {
                uint64_t hits = 0;
                int64_t last_hit = -1;
                for (uint64_t i = 0; i < n_entries; i++) {
                    if (str_starts_with_ci(table[i].name, req->arg1)) {
                        hits++;
                        last_hit = (int64_t)i;
                    }
                }
                if (hits == 1) {
                    found = last_hit;
                } else if (hits > 1) {
                    resp->status = -3;
                    str_copy(resp->note, sizeof(resp->note), "ambiguous prefix; try 'search'");
                }
            }
            if (found >= 0) {
                table[found].code_id = ixos_lookup_entry(table[found].target_addr);
                copy_entry(&resp->entries[0], &table[found]);
                resp->count = 1;
                resp->status = 0;
            } else if (resp->status == 0) {
                resp->status = -2;
                str_copy(resp->note, sizeof(resp->note), "no catalog entry matches that name");
            }
        } else if (req->op == CAT_OP_ALIAS) {
            int64_t src_idx = -1;
            for (uint64_t i = 0; i < n_entries; i++) {
                if (str_eq(table[i].name, req->arg2)) {
                    src_idx = (int64_t)i;
                    break;
                }
            }
            if (src_idx < 0) {
                resp->status = -2;
                str_copy(resp->note, sizeof(resp->note), "source program not found in catalog");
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

        /* Release caller's frozen query arena before replying. */
        (void)ixos_drop_arena(msg.handle);

        /* Transfer reply slab zero-copy (`IXOS_MSG_OWNED`) to Shell. */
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
 * 2. SHELL SIP (Unprivileged Interactive / Scriptable User Shell)
 * ============================================================================ */

static struct catalog_resp *query_catalog(uint64_t req_chan, uint64_t resp_chan,
                                          uint64_t op, const char *a1, const char *a2) {
    struct catalog_req *q = (struct catalog_req *)ixos_slab_alloc(4);
    if (!q) return 0;
    q->op = op;
    str_copy(q->arg1, sizeof(q->arg1), a1 ? a1 : "");
    str_copy(q->arg2, sizeof(q->arg2), a2 ? a2 : "");

    int64_t aid = ixos_freeze_arena(q, CATALOG_REQ_TYPE);
    if (aid < 0) {
        (void)ixos_slab_free(q);
        return 0;
    }
    if (ixos_ipc_send(req_chan, IXOS_MSG_FROZEN, (uint64_t)aid, 0, CATALOG_REQ_TYPE) != 0) {
        (void)ixos_drop_arena((uint64_t)aid);
        return 0;
    }
    (void)ixos_drop_arena((uint64_t)aid);

    struct ixos_msg reply;
    reply.kind = 0; reply.value = 0; reply.handle = 0;
    if (ixos_ipc_recv(resp_chan, 4, &reply) != 0 || reply.kind != IXOS_MSG_OWNED) {
        return 0;
    }
    return (struct catalog_resp *)(uintptr_t)reply.value;
}

static void print_entries(struct out_buf *ob, const struct catalog_resp *resp) {
    if (resp->count == 0) {
        ob_str(ob, "  (no matches)\n");
        ob_flush(ob);
        return;
    }
    for (uint64_t i = 0; i < resp->count; i++) {
        const struct catalog_entry *e = &resp->entries[i];
        ob_str(ob, "  ");
        ob_str(ob, e->name);
        uint64_t nlen = str_len(e->name);
        while (nlen < 12) { ob_char(ob, ' '); nlen++; }
        ob_digest_short(ob, e->target_addr);
        if (e->code_id >= 0) {
            ob_str(ob, " [loaded code=");
            ob_u64(ob, (uint64_t)e->code_id);
            ob_str(ob, "]  ");
        } else {
            ob_str(ob, " [not loaded]    ");
        }
        ob_str(ob, e->summary);
        ob_str(ob, "  (tags: ");
        ob_str(ob, e->tags);
        ob_str(ob, ")\n");
    }
    ob_flush(ob);
}

struct line_reader {
    char     buf[1024];
    uint64_t pos;
    uint64_t end;
    int      eof;
};

static int read_line(struct line_reader *lr, char *out, uint64_t cap) {
    uint64_t olen = 0;
    for (;;) {
        while (lr->pos < lr->end) {
            char c = lr->buf[lr->pos++];
            if (c == '\r') continue;
            if (c == '\n') {
                out[olen] = '\0';
                return 1;
            }
            if (olen + 1 < cap) out[olen++] = c;
        }
        if (lr->eof) {
            if (olen > 0) {
                out[olen] = '\0';
                return 1;
            }
            return 0;
        }
        int64_t n = ixos_io(IXOS_IO_READ, 0, lr->buf, sizeof(lr->buf));
        if (n == -11) { /* -EAGAIN: yield cooperatively so cores stay free! */
            ixos_yield();
            continue;
        }
        if (n <= 0) {
            lr->eof = 1;
            if (olen > 0) {
                out[olen] = '\0';
                return 1;
            }
            return 0;
        }
        lr->pos = 0;
        lr->end = (uint64_t)n;
    }
}

static uint64_t split_tokens(char *line, char *toks[8]) {
    uint64_t n = 0;
    char *p = line;
    while (*p != '\0' && n < 8) {
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '\0') break;
        toks[n++] = p;
        while (*p != '\0' && *p != ' ' && *p != '\t') p++;
        if (*p != '\0') *p++ = '\0';
    }
    return n;
}

uint64_t shell(void *region_base, uint64_t req_chan, uint64_t resp_chan, uint64_t account) {
    (void)region_base;
    struct out_buf ob;
    ob.len = 0;
    struct line_reader lr;
    lr.pos = 0; lr.end = 0; lr.eof = 0;

    ob_str(&ob, "IxOS Shell SIP ready (type 'help', 'ls', 'search <kw>', '<prog> [args]', or 'quit')\n");
    ob_flush(&ob);

    char line[256];
    for (;;) {
        ob_str(&ob, "ixos> ");
        ob_flush(&ob);

        if (!read_line(&lr, line, sizeof(line))) {
            ob_str(&ob, "\n");
            ob_flush(&ob);
            break;
        }

        char *toks[8];
        uint64_t ntok = split_tokens(line, toks);
        if (ntok == 0) continue;

        const char *cmd = toks[0];
        if (str_eq(cmd, "quit") || str_eq(cmd, "exit")) {
            break;
        } else if (str_eq(cmd, "help")) {
            ob_str(&ob,
                "Commands (all name search runs via zero-copy IPC to the Catalog SIP):\n"
                "  ls                      List all catalog programs and live Monitor load status\n"
                "  search <keyword>        Search catalog by name, tag, summary, or hash prefix\n"
                "  which <name>            Resolve a name/prefix -> 256-bit Ixon targetAddr\n"
                "  alias <new> <existing>  Register a user-local alias in the Catalog SIP\n"
                "  kill <sipId>            Terminate a running SIP via ixos_kill\n"
                "  wait                    Yield cooperatively so spawned SIPs flush output\n"
                "  <name|hash64> [a0..a2]  Resolve name, check Monitor Registry, and spawn SIP\n"
                "  quit                    Shut down Shell + Catalog SIPs cleanly\n");
            ob_flush(&ob);
        } else if (str_eq(cmd, "ls")) {
            struct catalog_resp *r = query_catalog(req_chan, resp_chan, CAT_OP_LIST, "", "");
            if (!r) {
                ob_str(&ob, "error: catalog IPC failed\n");
                ob_flush(&ob);
            } else {
                print_entries(&ob, r);
                (void)ixos_slab_free(r);
            }
        } else if (str_eq(cmd, "search")) {
            const char *kw = (ntok >= 2) ? toks[1] : "";
            struct catalog_resp *r = query_catalog(req_chan, resp_chan, CAT_OP_SEARCH, kw, "");
            if (!r) {
                ob_str(&ob, "error: catalog IPC failed\n");
                ob_flush(&ob);
            } else {
                print_entries(&ob, r);
                (void)ixos_slab_free(r);
            }
        } else if (str_eq(cmd, "which")) {
            if (ntok < 2) {
                ob_str(&ob, "usage: which <name>\n");
                ob_flush(&ob);
            } else {
                struct catalog_resp *r = query_catalog(req_chan, resp_chan, CAT_OP_RESOLVE, toks[1], "");
                if (!r) {
                    ob_str(&ob, "error: catalog IPC failed\n");
                    ob_flush(&ob);
                } else {
                    if (r->status == 0 && r->count == 1) {
                        const struct catalog_entry *e = &r->entries[0];
                        ob_str(&ob, "  ");
                        ob_str(&ob, e->name);
                        ob_str(&ob, " -> ");
                        ob_digest_full(&ob, e->target_addr);
                        if (e->code_id >= 0) {
                            ob_str(&ob, " (loaded, codeId=");
                            ob_u64(&ob, (uint64_t)e->code_id);
                            ob_str(&ob, ")\n");
                        } else {
                            ob_str(&ob, " (NOT loaded in Monitor)\n");
                        }
                    } else {
                        ob_str(&ob, "  not found: ");
                        ob_str(&ob, toks[1]);
                        if (r->note[0] != '\0') {
                            ob_str(&ob, " (");
                            ob_str(&ob, r->note);
                            ob_str(&ob, ")");
                        }
                        ob_str(&ob, "\n");
                    }
                    ob_flush(&ob);
                    (void)ixos_slab_free(r);
                }
            }
        } else if (str_eq(cmd, "alias")) {
            if (ntok < 3) {
                ob_str(&ob, "usage: alias <new_name> <existing_name>\n");
                ob_flush(&ob);
            } else {
                struct catalog_resp *r = query_catalog(req_chan, resp_chan, CAT_OP_ALIAS, toks[1], toks[2]);
                if (!r) {
                    ob_str(&ob, "error: catalog IPC failed\n");
                    ob_flush(&ob);
                } else {
                    if (r->status == 0 && r->count == 1) {
                        ob_str(&ob, "  aliased '");
                        ob_str(&ob, toks[1]);
                        ob_str(&ob, "' -> ");
                        ob_digest_short(&ob, r->entries[0].target_addr);
                        ob_str(&ob, "\n");
                    } else {
                        ob_str(&ob, "  alias failed: ");
                        ob_str(&ob, r->note);
                        ob_str(&ob, "\n");
                    }
                    ob_flush(&ob);
                    (void)ixos_slab_free(r);
                }
            }
        } else if (str_eq(cmd, "kill")) {
            uint64_t sid = 0;
            if (ntok < 2 || !parse_u64(toks[1], &sid)) {
                ob_str(&ob, "usage: kill <sipId>\n");
            } else if (ixos_kill(sid) == 0) {
                ob_str(&ob, "  killed sip=");
                ob_u64(&ob, sid);
                ob_str(&ob, "\n");
            } else {
                ob_str(&ob, "  kill failed for sip=");
                ob_u64(&ob, sid);
                ob_str(&ob, "\n");
            }
            ob_flush(&ob);
        } else if (str_eq(cmd, "wait")) {
            for (int w = 0; w < 20; w++) {
                volatile uint64_t spin = 0;
                for (uint64_t k = 0; k < 200000; k++) spin += k;
                ixos_yield();
            }
        } else {
            /* Resolve command (either raw 64-hex targetAddr OR Catalog lookup by name/prefix). */
            uint64_t target[4];
            char resolved_name[32];
            char store_file[32];
            store_file[0] = '\0';
            int have_target = 0;

            if (parse_digest_hex(cmd, target)) {
                str_copy(resolved_name, sizeof(resolved_name), "<hash>");
                have_target = 1;
            } else {
                struct catalog_resp *r = query_catalog(req_chan, resp_chan, CAT_OP_RESOLVE, cmd, "");
                if (!r) {
                    ob_str(&ob, "error: catalog IPC failed\n");
                    ob_flush(&ob);
                } else {
                    if (r->status == 0 && r->count == 1) {
                        for (int i = 0; i < 4; i++) target[i] = r->entries[0].target_addr[i];
                        str_copy(resolved_name, sizeof(resolved_name), r->entries[0].name);
                        str_copy(store_file, sizeof(store_file), r->entries[0].store_file);
                        have_target = 1;
                    } else {
                        ob_str(&ob, "  unknown command '");
                        ob_str(&ob, cmd);
                        ob_str(&ob, "'");
                        if (r->note[0] != '\0') {
                            ob_str(&ob, " (");
                            ob_str(&ob, r->note);
                            ob_str(&ob, ")");
                        }
                        ob_str(&ob, "\n");
                        ob_flush(&ob);
                    }
                    (void)ixos_slab_free(r);
                }
            }

            if (have_target) {
                /* Verify the target is loaded in the Monitor's Function Registry! */
                int64_t cid = ixos_lookup_entry(target);
                if (cid < 0 && store_file[0] != '\0') {
                    /* Dynamic on-demand load: fetch `.ixsip` from Store SIP over zero-copy IPC
                       and admit directly via `ixos_load_code`! */
                    ob_str(&ob, "  '");
                    ob_str(&ob, resolved_name);
                    ob_str(&ob, "' not loaded yet — fetching '");
                    ob_str(&ob, store_file);
                    ob_str(&ob, "' from Store SIP...\n");
                    ob_flush(&ob);

                    struct store_image_blob *blob =
                        (struct store_image_blob *)query_catalog(req_chan, resp_chan,
                                                                 CAT_OP_FETCH_IMAGE, store_file, "");
                    if (blob) {
                        if (blob->magic == STORE_BLOB_MAGIC && blob->status == 0 && blob->byte_len > 0) {
                            int64_t loaded_cid = ixos_load_code(blob->bytes, blob->byte_len);
                            if (loaded_cid >= 0) {
                                ob_str(&ob, "  dynamically loaded '");
                                ob_str(&ob, resolved_name);
                                ob_str(&ob, "' (");
                                ob_u64(&ob, blob->byte_len);
                                ob_str(&ob, "B) via ixos_load_code -> code=");
                                ob_u64(&ob, (uint64_t)loaded_cid);
                                ob_str(&ob, "\n");
                                ob_flush(&ob);
                                cid = ixos_lookup_entry(target);
                            }
                        }
                        (void)ixos_slab_free(blob);
                    }
                }
                if (cid < 0) {
                    ob_str(&ob, "  '");
                    ob_str(&ob, resolved_name);
                    ob_str(&ob, "' resolved to ");
                    ob_digest_short(&ob, target);
                    ob_str(&ob, ", but is NOT loaded in the Monitor or Store\n");
                    ob_flush(&ob);
                } else {
                    uint64_t a0 = 0, a1 = 0, a2 = 0;
                    if (ntok >= 2) (void)parse_u64(toks[1], &a0);
                    if (ntok >= 3) (void)parse_u64(toks[2], &a1);
                    if (ntok >= 4) (void)parse_u64(toks[3], &a2);

                    int64_t child = ixos_spawn(account, target, a0, a1, a2);
                    if (child < 0) {
                        ob_str(&ob, "  spawn failed for '");
                        ob_str(&ob, resolved_name);
                        ob_str(&ob, "'\n");
                    } else {
                        ob_str(&ob, "  spawned '");
                        ob_str(&ob, resolved_name);
                        ob_str(&ob, "' (code=");
                        ob_u64(&ob, (uint64_t)cid);
                        ob_str(&ob, ") -> sip=");
                        ob_u64(&ob, (uint64_t)child);
                        ob_str(&ob, "\n");
                    }
                    ob_flush(&ob);
                    ixos_yield();
                }
            }
        }
    }

    /* Ask Catalog SIP to exit cleanly too so zero slabs remain allocated! */
    struct catalog_resp *bye = query_catalog(req_chan, resp_chan, CAT_OP_QUIT, "", "");
    if (bye) (void)ixos_slab_free(bye);

    ob_str(&ob, "IxOS Shell SIP exiting cleanly.\n");
    ob_flush(&ob);
    return 0;
}

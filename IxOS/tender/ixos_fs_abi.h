#ifndef IXOS_FS_ABI_H
#define IXOS_FS_ABI_H

/*
 * Canonical Native-Ix (`IxCC`) Content-Addressed IxOS Filesystem Protocol (`ixos_fs_abi.h`)
 *
 * Shared by ALL FS SIP implementations (Stage 1 Linux `--mount` FS SIP, in-memory/overlay
 * Mock FS SIP, or Stage 3 VirtIO-blk FS SIP), C client/shell SIPs, AND 100% pure Ix SIPs
 * compiled with `ix` -> `ixcc --ixos`!
 *
 * Wire format is the EXACT native `IxCC` counted-cell heap ABI (root cell at slab offset
 * `640`, `String`/`ByteArray` fields inside exported inductives as `0x7F01` boxed byte arrays
 * with `scan = 0xFF`, `size` at `+8`, `cap = classWords - 3` at `+16`, tagged byte words
 * `(b << 1) | 1` at `+24 + 8*i`; decoders also accept packed `0x7F02` byte arrays; `UInt64`
 * `< 2^63` fields as tagged immediates `(v << 1) | 1`; `rc = 0x80000000` on `PF_R` frozen
 * slabs):
 *
 *   inductive FsReq where
 *     | stat       (path : String)                                            -- tag 0
 *     | read       (path : String) (offset len : UInt64)                      -- tag 1
 *     | write      (path : String) (offset flags : UInt64) (data : ByteArray) -- tag 2
 *     | readdir    (path : String)                                            -- tag 3
 *     | mkdir      (path : String)                                            -- tag 4
 *     | unlink     (path : String) (isDir : UInt64)                           -- tag 5
 *     | rename     (oldPath newPath : String)                                 -- tag 6
 *     | mintSubdir (path : String) (writable : UInt64)                        -- tag 7
 *     | quit       (code : UInt64)                                            -- tag 8
 *
 *   inductive FsResp where
 *     | okStat   (kind size mtime : UInt64)                                   -- tag 0
 *     | okBytes  (size mtime : UInt64) (data : ByteArray)                     -- tag 1
 *     | okWrite  (written : UInt64)                                           -- tag 2
 *     | okUnit   (code : UInt64)                                              -- tag 3
 *     | okSubdir (subReqCid subRespCid : UInt64)                              -- tag 4
 *     | err      (errno : UInt64)                                             -- tag 5
 *
 * Pinned by their REAL α-invariant 256-bit Ixon v5 `typeAddr` hashes computed by `ix`!
 */

#include "ixos_abi.h"

/* Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `FsReq`:
 *   1cfa2f781a7bf19205370d8303a0c0794306d6294b9cc4ee8e58e2b487d65935 */
static const uint64_t IXOS_FS_REQ_TYPE[4] = {
    0x1cfa2f781a7bf192ULL, 0x05370d8303a0c079ULL,
    0x4306d6294b9cc4eeULL, 0x8e58e2b487d65935ULL
};

/* Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `FsResp`:
 *   46155eca05af60ed123f23ddddcd2762abcf0decfb826702b028a62dbfc42cf4 */
static const uint64_t IXOS_FS_RESP_TYPE[4] = {
    0x46155eca05af60edULL, 0x123f23ddddcd2762ULL,
    0xabcf0decfb826702ULL, 0xb028a62dbfc42cf4ULL
};

/* Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Stream.StreamMsg`:
 *   c65c047146d953c843359237a630fad3e3d8f21b65641f64efb4ee26fd04b024 */
static const uint64_t IXOS_STREAM_MSG_TYPE[4] = {
    0xc65c047146d953c8ULL, 0x43359237a630fad3ULL,
    0xe3d8f21b65641f64ULL, 0xefb4ee26fd04b024ULL
};

/* Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.StreamConfig`:
 *   6deaf21b6a778d7dfc76b0002d2241b9431dba8fad511b727e90712a1be81285 */
static const uint64_t IXOS_STREAM_CONFIG_TYPE[4] = {
    0x6deaf21b6a778d7dULL, 0xfc76b0002d2241b9ULL,
    0x431dba8fad511b72ULL, 0x7e90712a1be81285ULL
};

/* Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.CatalogReq`:
 *   17dea7a719efe59f0c0d43de131b88eb2d2432b4918639984ecfd88aa3245a0b */
static const uint64_t IXOS_CATALOG_REQ_TYPE[4] = {
    0x17dea7a719efe59fULL, 0x0c0d43de131b88ebULL,
    0x2d2432b491863998ULL, 0x4ecfd88aa3245a0bULL
};

/* Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.CatalogResp`:
 *   a3bd6ee09ce5ae1b045bbe03e3c1a0babcdc7fbb1d3da231a128a563d19510f6 */
static const uint64_t IXOS_CATALOG_RESP_TYPE[4] = {
    0xa3bd6ee09ce5ae1bULL, 0x045bbe03e3c1a0baULL,
    0xbcdc7fbb1d3da231ULL, 0xa128a563d19510f6ULL
};

/* Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.StoreReq`:
 *   dc39e0be1c95e421346fad0773c5f65330a23184f2e3c8dc5d1868f697d0bc97 */
static const uint64_t IXOS_STORE_REQ_TYPE[4] = {
    0xdc39e0be1c95e421ULL, 0x346fad0773c5f653ULL,
    0x30a23184f2e3c8dcULL, 0x5d1868f697d0bc97ULL
};

/* Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.StoreResp`:
 *   17d4e4d54f073d68f446eec2685c1f753af9d887fe0c1cb9893c526ab884b66e */
static const uint64_t IXOS_STORE_RESP_TYPE[4] = {
    0x17d4e4d54f073d68ULL, 0xf446eec2685c1f75ULL,
    0x3af9d887fe0c1cb9ULL, 0x893c526ab884b66eULL
};

#define IXOS_IXCC_ROOT_OFFSET  640ULL
#define IXOS_IXCC_SLAB_BYTES   65536ULL
#define IXOS_IXCC_TAG_BOXED    0x7F01ULL
#define IXOS_IXCC_TAG_PACKED   0x7F02ULL
#define IXOS_IXCC_IMMORTAL_RC  0x80000000U

/* Max single-slab `0x7F01` `ByteArray` chunk (`cls = 57` -> 4096 words -> 4093 elements). */
#define IXOS_FS_MAX_DATA       4093ULL

/* Native `FsReq` constructor tags (0..8). */
#define IXOS_FS_REQ_STAT        0ULL
#define IXOS_FS_REQ_READ        1ULL
#define IXOS_FS_REQ_WRITE       2ULL
#define IXOS_FS_REQ_READDIR     3ULL
#define IXOS_FS_REQ_MKDIR       4ULL
#define IXOS_FS_REQ_UNLINK      5ULL
#define IXOS_FS_REQ_RENAME      6ULL
#define IXOS_FS_REQ_MINT_SUBDIR 7ULL
#define IXOS_FS_REQ_QUIT        8ULL

/* Native `FsResp` constructor tags (0..5). */
#define IXOS_FS_RESP_OK_STAT    0ULL
#define IXOS_FS_RESP_OK_BYTES   1ULL
#define IXOS_FS_RESP_OK_WRITE   2ULL
#define IXOS_FS_RESP_OK_UNIT    3ULL
#define IXOS_FS_RESP_OK_SUBDIR  4ULL
#define IXOS_FS_RESP_ERR        5ULL

static inline uint64_t ixos_ixcc_tag_u64(uint64_t v) {
    return ((v & 0x7FFFFFFFFFFFFFFFULL) << 1) | 1ULL;
}

static inline uint64_t ixos_ixcc_untag_u64(uint64_t w) {
    return w >> 1;
}

static inline uint64_t ixos_ixcc_class_words(uint64_t c) {
    if (c == 0ULL || c > 57ULL) return 0ULL;
    if (c <= 32ULL) return c;
    if (c <= 56ULL) {
        uint64_t shift = (c - 33ULL) >> 2;
        uint64_t base  = 32ULL + 8ULL * (((c - 33ULL) & 3ULL) + 1ULL);
        return base << shift;
    }
    return 4096ULL;
}

static inline uint64_t ixos_ixcc_class_for_words(uint64_t words) {
    if (words < 1ULL) words = 1ULL;
    if (words <= 32ULL) return words;
    for (uint64_t c = 33ULL; c <= 57ULL; c++) {
        if (ixos_ixcc_class_words(c) >= words) return c;
    }
    return 0ULL;
}

static inline uint64_t ixos_fs_cstrlen(const char *s) {
    uint64_t n = 0;
    if (!s) return 0;
    while (s[n] != '\0') n++;
    return n;
}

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

struct ixos_ixcc_builder {
    uint8_t *slab;
    uint64_t bump;
    uint64_t limit;
    uint32_t rc;
};

static inline void ixos_ixcc_builder_init(struct ixos_ixcc_builder *b, void *slab, int frozen) {
    uint8_t *s = (uint8_t *)slab;
    uint64_t base = (uint64_t)(uintptr_t)s;
    uint64_t *ctx = (uint64_t *)(s + 64ULL);
    ctx[-6] = IXOS_IXCC_SLAB_BYTES;
    ctx[-5] = base + IXOS_IXCC_ROOT_OFFSET;
    ctx[-4] = base + IXOS_IXCC_SLAB_BYTES;
    ctx[-3] = base;
    b->slab  = s;
    b->bump  = base + IXOS_IXCC_ROOT_OFFSET;
    b->limit = base + IXOS_IXCC_SLAB_BYTES;
    b->rc    = frozen ? IXOS_IXCC_IMMORTAL_RC : 0U;
}

static inline void ixos_ixcc_builder_commit(struct ixos_ixcc_builder *b) {
    uint64_t *ctx = (uint64_t *)(b->slab + 64ULL);
    ctx[-5] = b->bump;
}

static inline uint64_t *ixos_ixcc_alloc_ctor(struct ixos_ixcc_builder *b,
                                             uint16_t tag, uint8_t scan) {
    uint64_t cls = (uint64_t)scan + 1ULL;
    uint64_t bytes = cls * 8ULL;
    if (b->bump + bytes > b->limit) return 0;
    uint64_t *cell = (uint64_t *)(uintptr_t)b->bump;
    b->bump += bytes;
    cell[0] = (uint64_t)scan | (cls << 8) | ((uint64_t)tag << 16) | ((uint64_t)b->rc << 32);
    return cell;
}

/* Allocate a native `IxCC` `0x7F01` (`scan = 0xFF`) `ByteArray`/`String` cell. */
static inline uint64_t ixos_ixcc_alloc_bytes(struct ixos_ixcc_builder *b,
                                             const void *src, uint64_t len) {
    if (len > IXOS_FS_MAX_DATA) len = IXOS_FS_MAX_DATA;
    uint64_t cls = ixos_ixcc_class_for_words(3ULL + len);
    if (cls < 3ULL) cls = 3ULL;
    uint64_t cwords = ixos_ixcc_class_words(cls);
    uint64_t cbytes = 8ULL * cwords;
    if (cbytes == 0ULL || b->bump + cbytes > b->limit) return 0ULL;
    uint64_t addr = b->bump;
    b->bump += cbytes;
    uint64_t *cell = (uint64_t *)(uintptr_t)addr;
    cell[0] = 0xFFULL | (cls << 8) | (IXOS_IXCC_TAG_BOXED << 16) | ((uint64_t)b->rc << 32);
    cell[1] = len;
    cell[2] = cwords - 3ULL;
    if (src && len > 0ULL) {
        const uint8_t *s = (const uint8_t *)src;
        for (uint64_t i = 0; i < len; i++) {
            cell[3ULL + i] = ((uint64_t)s[i] << 1) | 1ULL;
        }
    }
    return addr;
}

static inline uint64_t ixos_ixcc_alloc_cstr(struct ixos_ixcc_builder *b, const char *s) {
    return ixos_ixcc_alloc_bytes(b, s, ixos_fs_cstrlen(s));
}

/* ==================== Native `IxCC` Decoders (Accepts `0x7F01` & `0x7F02`) ==================== */

struct ixos_ixcc_bytes_ref {
    uint64_t       len;
    int            is_boxed;     /* 1 = 0x7F01 tagged u64 words, 0 = 0x7F02 packed bytes */
    const uint64_t *boxed_words; /* valid when is_boxed == 1 */
    const uint8_t  *packed_data; /* valid when is_boxed == 0 */
};

static inline uint8_t ixos_ixcc_byte_at(const struct ixos_ixcc_bytes_ref *br, uint64_t i) {
    if (br->is_boxed) return (uint8_t)((br->boxed_words[i] >> 1) & 0xFFULL);
    return br->packed_data[i];
}

static inline void ixos_ixcc_bytes_copy_out(const struct ixos_ixcc_bytes_ref *br,
                                            uint8_t *dst, uint64_t max_len) {
    uint64_t n = (br->len < max_len) ? br->len : max_len;
    for (uint64_t i = 0; i < n; i++) dst[i] = ixos_ixcc_byte_at(br, i);
}

static inline int ixos_ixcc_read_bytes_ref(uint64_t word, struct ixos_ixcc_bytes_ref *out) {
    out->len = 0; out->is_boxed = 0; out->boxed_words = 0; out->packed_data = 0;
    if (word == 1ULL) return 1; /* canonical IxCC empty Array/ByteArray/String immediate (ctor0 0) */
    if (word == 0ULL || (word & 7ULL) != 0ULL) return 0;
    uint64_t hdr  = *(const uint64_t *)(uintptr_t)word;
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    uint64_t sz   = *(const uint64_t *)(uintptr_t)(word + 8ULL);
    uint64_t cap  = *(const uint64_t *)(uintptr_t)(word + 16ULL);
    if (sz > cap || sz > IXOS_FS_MAX_DATA) return 0;
    if (scan == 0xFFULL && tag == IXOS_IXCC_TAG_BOXED) {
        out->len         = sz;
        out->is_boxed    = 1;
        out->boxed_words = (const uint64_t *)(uintptr_t)(word + 24ULL);
        return 1;
    }
    if (scan == 0ULL && tag == IXOS_IXCC_TAG_PACKED) {
        out->len         = sz;
        out->is_boxed    = 0;
        out->packed_data = (const uint8_t *)(uintptr_t)(word + 24ULL);
        return 1;
    }
    return 0;
}

static inline int ixos_ixcc_read_cstr(uint64_t word, char *dst, uint64_t dst_cap) {
    struct ixos_ixcc_bytes_ref br;
    if (!ixos_ixcc_read_bytes_ref(word, &br)) return 0;
    if (br.len + 1ULL > dst_cap) return 0;
    for (uint64_t i = 0; i < br.len; i++) {
        uint8_t b = ixos_ixcc_byte_at(&br, i);
        if (b == 0) return 0; /* fail closed on embedded NUL in path strings */
        dst[i] = (char)b;
    }
    dst[br.len] = '\0';
    return 1;
}

struct ixos_fs_req_view {
    uint64_t                   op;
    uint64_t                   offset;
    uint64_t                   length;
    uint64_t                   flags;
    struct ixos_ixcc_bytes_ref data;
    char                       path[256];
    char                       path2[256];
};

static inline int ixos_fs_decode_req(uint64_t root_word, struct ixos_fs_req_view *out) {
    out->op = 999ULL;
    out->offset = 0; out->length = 0; out->flags = 0;
    out->data.len = 0; out->data.is_boxed = 0;
    out->data.boxed_words = 0; out->data.packed_data = 0;
    out->path[0] = '\0'; out->path2[0] = '\0';
    if (root_word == 0ULL || (root_word & 7ULL) != 0ULL) return 0;

    const uint64_t *c = (const uint64_t *)(uintptr_t)root_word;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    out->op = tag;

    if (tag == IXOS_FS_REQ_STAT || tag == IXOS_FS_REQ_READDIR || tag == IXOS_FS_REQ_MKDIR) {
        if (scan != 1ULL) return 0;
        return ixos_ixcc_read_cstr(c[1], out->path, sizeof(out->path));
    } else if (tag == IXOS_FS_REQ_READ) {
        if (scan != 3ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL) return 0;
        if (!ixos_ixcc_read_cstr(c[1], out->path, sizeof(out->path))) return 0;
        out->offset = ixos_ixcc_untag_u64(c[2]);
        out->length = ixos_ixcc_untag_u64(c[3]);
        return 1;
    } else if (tag == IXOS_FS_REQ_WRITE) {
        if (scan != 4ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL) return 0;
        if (!ixos_ixcc_read_cstr(c[1], out->path, sizeof(out->path))) return 0;
        out->offset = ixos_ixcc_untag_u64(c[2]);
        out->flags  = ixos_ixcc_untag_u64(c[3]);
        return ixos_ixcc_read_bytes_ref(c[4], &out->data);
    } else if (tag == IXOS_FS_REQ_UNLINK || tag == IXOS_FS_REQ_MINT_SUBDIR) {
        if (scan != 2ULL || (c[2] & 1ULL) == 0ULL) return 0;
        if (!ixos_ixcc_read_cstr(c[1], out->path, sizeof(out->path))) return 0;
        out->flags = ixos_ixcc_untag_u64(c[2]);
        return 1;
    } else if (tag == IXOS_FS_REQ_RENAME) {
        if (scan != 2ULL) return 0;
        if (!ixos_ixcc_read_cstr(c[1], out->path, sizeof(out->path))) return 0;
        return ixos_ixcc_read_cstr(c[2], out->path2, sizeof(out->path2));
    } else if (tag == IXOS_FS_REQ_QUIT) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->flags = ixos_ixcc_untag_u64(c[1]);
        return 1;
    }
    return 0;
}

struct ixos_fs_resp_view {
    uint64_t                   tag;
    int64_t                    status;       /* 0 on ok*, -errno on err */
    uint64_t                   kind;         /* IXOS_FS_KIND_FILE / DIR */
    uint64_t                   file_size;    /* stat size / okBytes size / okWrite written */
    uint64_t                   mtime_ns;
    struct ixos_ixcc_bytes_ref data;
    uint64_t                   sub_req_cid;
    uint64_t                   sub_resp_cid;
    uint64_t                   raw_root;     /* physical address of `FsResp` cell inside `PF_R` slab */
};

static inline int ixos_fs_decode_resp(uint64_t root_word, struct ixos_fs_resp_view *out) {
    out->tag = 999ULL; out->status = -5;
    out->kind = 0; out->file_size = 0; out->mtime_ns = 0;
    out->data.len = 0; out->data.is_boxed = 0;
    out->data.boxed_words = 0; out->data.packed_data = 0;
    out->sub_req_cid = 0; out->sub_resp_cid = 0;
    out->raw_root = root_word;
    if (root_word == 0ULL || (root_word & 7ULL) != 0ULL) return 0;

    const uint64_t *c = (const uint64_t *)(uintptr_t)root_word;
    uint64_t hdr  = c[0];
    uint64_t scan = hdr & 0xFFULL;
    uint64_t tag  = (hdr >> 16) & 0xFFFFULL;
    out->tag = tag;

    if (tag == IXOS_FS_RESP_OK_STAT) {
        if (scan != 3ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL || (c[3] & 1ULL) == 0ULL)
            return 0;
        out->status    = 0;
        out->kind      = ixos_ixcc_untag_u64(c[1]);
        out->file_size = ixos_ixcc_untag_u64(c[2]);
        out->mtime_ns  = ixos_ixcc_untag_u64(c[3]);
        return 1;
    } else if (tag == IXOS_FS_RESP_OK_BYTES) {
        if (scan != 3ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        if (!ixos_ixcc_read_bytes_ref(c[3], &out->data)) return 0;
        out->status    = 0;
        out->kind      = IXOS_FS_KIND_FILE;
        out->file_size = ixos_ixcc_untag_u64(c[1]);
        out->mtime_ns  = ixos_ixcc_untag_u64(c[2]);
        return 1;
    } else if (tag == IXOS_FS_RESP_OK_WRITE) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->status    = 0;
        out->file_size = ixos_ixcc_untag_u64(c[1]);
        return 1;
    } else if (tag == IXOS_FS_RESP_OK_UNIT) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        out->status = 0;
        return 1;
    } else if (tag == IXOS_FS_RESP_OK_SUBDIR) {
        if (scan != 2ULL || (c[1] & 1ULL) == 0ULL || (c[2] & 1ULL) == 0ULL) return 0;
        out->status       = 0;
        out->sub_req_cid  = ixos_ixcc_untag_u64(c[1]);
        out->sub_resp_cid = ixos_ixcc_untag_u64(c[2]);
        return 1;
    } else if (tag == IXOS_FS_RESP_ERR) {
        if (scan != 1ULL || (c[1] & 1ULL) == 0ULL) return 0;
        uint64_t e = ixos_ixcc_untag_u64(c[1]);
        out->status = (e == 0ULL) ? -1 : -(int64_t)e;
        return 1;
    }
    return 0;
}

/* ==================== Client RPC Helper (Native `IxCC` ABI) ==================== */

static inline int64_t ixos_fs_call_native(uint64_t req_cid, uint64_t resp_cid,
                                          uint64_t op, const char *path, const char *path2,
                                          uint64_t offset, uint64_t length, uint64_t flags,
                                          const void *wdata, uint64_t wlen,
                                          struct ixos_fs_resp_view *out_resp,
                                          uint64_t *out_aid) {
    void *slab = ixos_slab_alloc(4);
    if (!slab) return -12; /* -ENOMEM */
    struct ixos_ixcc_builder b;
    ixos_ixcc_builder_init(&b, slab, 0 /* mutable OWNED */);

    int ok = 0;
    if (op == IXOS_FS_REQ_STAT || op == IXOS_FS_REQ_READDIR || op == IXOS_FS_REQ_MKDIR) {
        uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)op, 1);
        uint64_t  ps   = ixos_ixcc_alloc_cstr(&b, path ? path : "");
        if (root && ps) { root[1] = ps; ok = 1; }
    } else if (op == IXOS_FS_REQ_READ) {
        uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_REQ_READ, 3);
        uint64_t  ps   = ixos_ixcc_alloc_cstr(&b, path ? path : "");
        if (root && ps) {
            root[1] = ps;
            root[2] = ixos_ixcc_tag_u64(offset);
            root[3] = ixos_ixcc_tag_u64(length);
            ok = 1;
        }
    } else if (op == IXOS_FS_REQ_WRITE) {
        uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_REQ_WRITE, 4);
        uint64_t  ps   = ixos_ixcc_alloc_cstr(&b, path ? path : "");
        uint64_t  bs   = ixos_ixcc_alloc_bytes(&b, wdata, wlen);
        if (root && ps && bs) {
            root[1] = ps;
            root[2] = ixos_ixcc_tag_u64(offset);
            root[3] = ixos_ixcc_tag_u64(flags);
            root[4] = bs;
            ok = 1;
        }
    } else if (op == IXOS_FS_REQ_UNLINK || op == IXOS_FS_REQ_MINT_SUBDIR) {
        uint64_t *root = ixos_ixcc_alloc_ctor(&b, (uint16_t)op, 2);
        uint64_t  ps   = ixos_ixcc_alloc_cstr(&b, path ? path : "");
        if (root && ps) {
            root[1] = ps;
            root[2] = ixos_ixcc_tag_u64(flags);
            ok = 1;
        }
    } else if (op == IXOS_FS_REQ_RENAME) {
        uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_REQ_RENAME, 2);
        uint64_t  p1   = ixos_ixcc_alloc_cstr(&b, path ? path : "");
        uint64_t  p2   = ixos_ixcc_alloc_cstr(&b, path2 ? path2 : "");
        if (root && p1 && p2) { root[1] = p1; root[2] = p2; ok = 1; }
    } else if (op == IXOS_FS_REQ_QUIT) {
        uint64_t *root = ixos_ixcc_alloc_ctor(&b, IXOS_FS_REQ_QUIT, 1);
        if (root) { root[1] = ixos_ixcc_tag_u64(flags); ok = 1; }
    }
    if (!ok) {
        (void)ixos_slab_free(slab);
        return -22;
    }
    ixos_ixcc_builder_commit(&b);

    int64_t rc = ixos_ipc_send(req_cid, IXOS_MSG_OWNED,
                               (uint64_t)(uintptr_t)slab, IXOS_IXCC_ROOT_OFFSET,
                               IXOS_FS_REQ_TYPE);
    if (rc != 0) {
        (void)ixos_slab_free(slab);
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
    if (!ixos_fs_decode_resp(m.value, out_resp)) {
        (void)ixos_drop_arena(m.handle);
        return -5;
    }
    *out_aid = m.handle;
    return 0;
}

#endif /* IXOS_FS_ABI_H */

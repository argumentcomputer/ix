/*
 * Streaming `.ixe` (Ixon v4/v5) and `CFK1`/`CFKC`/`IXK1`/`IXKC` batch loader.
 *
 * Implements the exact Ixon v4/v5 `.ixe` binary framing from `Ix/Ixon.lean`
 * and `IxCK/Ixon/Codec.lean` (`TagN(0)` and `TagN(4)` codecs, header,
 * strictly-ascending address checks, §1 blobs, §2 consts, §3 anon_hints,
 * §4 names, §5 named, §6 comms, optional §7 `0xE8 0x10` circuit_meta, EOF).
 */

#define _GNU_SOURCE
#include "ixe_loader.h"

#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

/* ---- Little-endian load/store helpers ---- */

static uint32_t load_le32(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
         ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static void store_le32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xFFu);
  p[1] = (uint8_t)((v >> 8) & 0xFFu);
  p[2] = (uint8_t)((v >> 16) & 0xFFu);
  p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

/* ---- Immortal IxCC Array UInt32 allocation ---- */

uint64_t *cf_alloc_immortal_u32_cell(const uint8_t *raw, size_t byte_len, int packed_w32) {
  if (byte_len > 0u && !raw) {
    fprintf(stderr, "cf_alloc_immortal_u32_cell: NULL raw with byte_len=%zu\n", byte_len);
    return NULL;
  }
  if (byte_len > SIZE_MAX - 3u) {
    fprintf(stderr, "cf_alloc_immortal_u32_cell: byte_len overflow (%zu)\n", byte_len);
    return NULL;
  }
  size_t n_words = (byte_len + 3u) / 4u;
  uint64_t *cell = NULL;
  if (packed_w32) {
    if (n_words > (SIZE_MAX - 3u * sizeof(uint64_t) - 63u) / sizeof(uint32_t)) {
      fprintf(stderr, "cf_alloc_immortal_u32_cell: packed cell size overflow (n_words=%zu)\n",
              n_words);
      return NULL;
    }
    size_t payload_bytes = n_words * sizeof(uint32_t);
    size_t total_bytes = (3u * sizeof(uint64_t) + payload_bytes + 63u) & ~(size_t)63u;
    cell = aligned_alloc(64, total_bytes);
    if (!cell) {
      perror("aligned_alloc packed u32 cell");
      return NULL;
    }
    cell[0] = IXCC_HDR_IMMORTAL_U32_ARR;
    cell[1] = (uint64_t)n_words;
    cell[2] = (uint64_t)n_words;
    uint32_t *dst = (uint32_t *)(cell + 3);
    if (n_words > 0) {
      dst[n_words - 1] = 0;
      if (byte_len > 0) {
        memcpy(dst, raw, byte_len);
      }
    }
  } else {
    if (n_words > (SIZE_MAX - 63u) / sizeof(uint64_t) - 3u) {
      fprintf(stderr, "cf_alloc_immortal_u32_cell: boxed cell size overflow (n_words=%zu)\n",
              n_words);
      return NULL;
    }
    size_t total_bytes = ((3u + n_words) * sizeof(uint64_t) + 63u) & ~(size_t)63u;
    cell = aligned_alloc(64, total_bytes);
    if (!cell) {
      perror("aligned_alloc boxed u32 cell");
      return NULL;
    }
    cell[0] = IXCC_HDR_IMMORTAL_BOXED_ARR;
    cell[1] = (uint64_t)n_words;
    cell[2] = (uint64_t)n_words;
    size_t full_words = byte_len / 4u;
    for (size_t i = 0; i < full_words; i++) {
      uint32_t w = load_le32(raw + i * 4u);
      cell[3u + i] = ((uint64_t)w << 1) | 1ULL;
    }
    if (full_words < n_words) {
      size_t off = full_words * 4u;
      uint32_t w = 0;
      if (off + 0u < byte_len) w |= (uint32_t)raw[off + 0u];
      if (off + 1u < byte_len) w |= (uint32_t)raw[off + 1u] << 8;
      if (off + 2u < byte_len) w |= (uint32_t)raw[off + 2u] << 16;
      cell[3u + full_words] = ((uint64_t)w << 1) | 1ULL;
    }
  }
  return cell;
}

/* ---- Cursor + Ixon TagN decoder (matches `IxCK/Ixon/Codec.lean`) ---- */

typedef struct {
  const uint8_t *data;
  size_t         size;
  size_t         pos;
} byte_cursor;

static int cur_read_u8(byte_cursor *c, uint8_t *out) {
  if (c->pos >= c->size) return -1;
  *out = c->data[c->pos++];
  return 0;
}

static int cur_skip(byte_cursor *c, uint64_t n) {
  if (n > (uint64_t)(c->size - c->pos)) return -1;
  c->pos += (size_t)n;
  return 0;
}

static int cur_read_bytes(byte_cursor *c, uint8_t *dst, size_t n) {
  if (n > c->size - c->pos) return -1;
  if (n > 0) memcpy(dst, c->data + c->pos, n);
  c->pos += n;
  return 0;
}

static int cur_read_le_trimmed(byte_cursor *c, size_t nbytes, uint64_t *out) {
  if (nbytes > c->size - c->pos) return -1;
  uint64_t v = 0;
  for (size_t i = 0; i < nbytes; i++) {
    v |= ((uint64_t)c->data[c->pos + i]) << (8u * i);
  }
  c->pos += nbytes;
  *out = v;
  return 0;
}

/* Exact TagN decoder for `f` in {0, 2, 4} matching `IxCK/Ixon/Codec.lean:171-260`. */
static int cur_read_tagn(byte_cursor *c, unsigned f, uint8_t *flag_out, uint64_t *val_out) {
  uint8_t b = 0;
  if (cur_read_u8(c, &b) != 0) return -1;

  unsigned shift = 8u - f;
  uint8_t flag = (f == 0u) ? 0u : (uint8_t)(b >> shift);
  uint64_t p = (f == 0u) ? (uint64_t)b : (uint64_t)(b & ((1u << shift) - 1u));

  uint64_t lead = 1ULL << (shift - 1u);
  uint64_t mbit = 1ULL << (shift - 2u);
  uint64_t end1 = lead;
  uint64_t end2 = end1 + (mbit << 8);
  uint64_t end3 = end2 + (1ULL << 16);
  uint64_t end4 = end3 + (1ULL << 24);
  uint64_t end5 = end4 + (1ULL << 32);

  if (flag_out) *flag_out = flag;

  if (p < lead) {
    *val_out = p;
    return 0;
  }
  uint64_t rem1 = p - lead;
  if (rem1 < mbit) {
    uint8_t lo = 0;
    if (cur_read_u8(c, &lo) != 0) return -1;
    *val_out = end1 + (rem1 << 8) + (uint64_t)lo;
    return 0;
  }
  uint64_t code = rem1 - mbit;
  uint64_t x = 0;
  if (code == 0) {
    if (cur_read_le_trimmed(c, 2, &x) != 0) return -1;
    *val_out = end2 + x;
    return 0;
  } else if (code == 1) {
    if (cur_read_le_trimmed(c, 3, &x) != 0) return -1;
    *val_out = end3 + x;
    return 0;
  } else if (code == 2) {
    if (cur_read_le_trimmed(c, 4, &x) != 0) return -1;
    *val_out = end4 + x;
    return 0;
  } else if (code == 3) {
    if (cur_read_le_trimmed(c, 8, &x) != 0) return -1;
    if (x > UINT64_MAX - end5) return -1;
    *val_out = end5 + x;
    return 0;
  }
  return -1;
}

/* ---- `.ixe` section parser (zero-copy over mmap buffer) ---- */

typedef struct {
  size_t   addr_off;
  size_t   body_off;
  uint32_t body_len;
} ixe_rec_span;

typedef struct {
  ixe_summary   summary;
  size_t        binding_off;
  ixe_rec_span *blobs;
  size_t        blobs_count;
  ixe_rec_span *consts;
  size_t        consts_count;
} ixe_parsed;

static void ixe_parsed_free(ixe_parsed *p) {
  free(p->blobs);
  free(p->consts);
  p->blobs = NULL;
  p->consts = NULL;
  p->blobs_count = 0;
  p->consts_count = 0;
}

static int parse_ixe_buffer(const uint8_t *buf, size_t size, const char *path,
                            int collect_spans, ixe_parsed *out) {
  memset(out, 0, sizeof(*out));
  out->summary.file_bytes = (uint64_t)size;

  byte_cursor cur = { buf, size, 0 };
  uint8_t flag = 0;
  uint64_t version = 0;
  if (cur_read_tagn(&cur, 4, &flag, &version) != 0) {
    fprintf(stderr, "%s: truncated .ixe header tag\n", path);
    return -1;
  }
  if (flag != 0xEu || (version != 4ULL && version != 5ULL)) {
    fprintf(stderr, "%s: invalid .ixe envelope header (flag=0x%x version=%" PRIu64 ")\n",
            path, (unsigned)flag, version);
    return -1;
  }
  out->summary.version = version;

  if (cur_read_bytes(&cur, out->summary.stored_root, IXE_ADDR_BYTES) != 0) {
    fprintf(stderr, "%s: truncated .ixe storedRoot\n", path);
    return -1;
  }

  uint8_t main_tag = 0;
  if (cur_read_u8(&cur, &main_tag) != 0) {
    fprintf(stderr, "%s: truncated .ixe main tag\n", path);
    return -1;
  }
  if (main_tag == 0u) {
    out->summary.has_main = 0;
  } else if (main_tag == 1u) {
    out->summary.has_main = 1;
    if (cur_read_bytes(&cur, out->summary.main_addr, IXE_ADDR_BYTES) != 0) {
      fprintf(stderr, "%s: truncated .ixe main address\n", path);
      return -1;
    }
  } else {
    fprintf(stderr, "%s: invalid .ixe main tag %u\n", path, (unsigned)main_tag);
    return -1;
  }

  uint64_t num_assumptions = 0;
  if (cur_read_tagn(&cur, 0, NULL, &num_assumptions) != 0) {
    fprintf(stderr, "%s: truncated .ixe assumptions count\n", path);
    return -1;
  }
  out->summary.num_assumptions = num_assumptions;
  const uint8_t *prev_addr = NULL;
  for (uint64_t i = 0; i < num_assumptions; i++) {
    if (IXE_ADDR_BYTES > cur.size - cur.pos) {
      fprintf(stderr, "%s: truncated .ixe assumption %" PRIu64 "\n", path, i);
      return -1;
    }
    const uint8_t *addr = cur.data + cur.pos;
    if (prev_addr && memcmp(prev_addr, addr, IXE_ADDR_BYTES) >= 0) {
      fprintf(stderr, "%s: .ixe assumptions not strictly ascending at %" PRIu64 "\n", path, i);
      return -1;
    }
    prev_addr = addr;
    cur.pos += IXE_ADDR_BYTES;
  }

  if (version == 5ULL) {
    out->summary.has_binding = 1;
    if (cur_read_bytes(&cur, out->summary.binding_addr, IXE_ADDR_BYTES) != 0) {
      fprintf(stderr, "%s: truncated .ixe v5 binding address\n", path);
      return -1;
    }
    uint64_t blen = 0;
    if (cur_read_tagn(&cur, 0, NULL, &blen) != 0) {
      fprintf(stderr, "%s: truncated .ixe v5 binding length\n", path);
      return -1;
    }
    out->binding_off = cur.pos;
    out->summary.binding_bytes = blen;
    if (cur_skip(&cur, blen) != 0) {
      fprintf(stderr, "%s: truncated .ixe v5 binding payload (%" PRIu64 " bytes)\n", path, blen);
      return -1;
    }
  }

  /* §1 Blobs */
  uint64_t num_blobs = 0;
  if (cur_read_tagn(&cur, 0, NULL, &num_blobs) != 0) {
    fprintf(stderr, "%s: truncated §1 blobs count\n", path);
    return -1;
  }
  out->summary.num_blobs = num_blobs;
  if (collect_spans && num_blobs > 0) {
    if (num_blobs > (uint64_t)(SIZE_MAX / sizeof(ixe_rec_span))) {
      fprintf(stderr, "%s: §1 blobs count overflow\n", path);
      return -1;
    }
    out->blobs = malloc((size_t)num_blobs * sizeof(ixe_rec_span));
    if (!out->blobs) {
      perror("malloc ixe blob spans");
      return -1;
    }
    out->blobs_count = (size_t)num_blobs;
  }
  prev_addr = NULL;
  for (uint64_t i = 0; i < num_blobs; i++) {
    if (IXE_ADDR_BYTES > cur.size - cur.pos) {
      fprintf(stderr, "%s: truncated §1 blob addr %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    size_t addr_off = cur.pos;
    const uint8_t *addr = cur.data + addr_off;
    if (prev_addr && memcmp(prev_addr, addr, IXE_ADDR_BYTES) >= 0) {
      fprintf(stderr, "%s: §1 blobs not strictly ascending at %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    prev_addr = addr;
    cur.pos += IXE_ADDR_BYTES;

    uint64_t blen = 0;
    if (cur_read_tagn(&cur, 0, NULL, &blen) != 0) {
      fprintf(stderr, "%s: truncated §1 blob len %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    size_t body_off = cur.pos;
    if (cur_skip(&cur, blen) != 0) {
      fprintf(stderr, "%s: truncated §1 blob body %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    out->summary.total_blob_bytes += blen;
    if (collect_spans) {
      if (blen > UINT32_MAX) {
        fprintf(stderr, "%s: §1 blob %" PRIu64 " exceeds 4 GiB\n", path, i);
        ixe_parsed_free(out);
        return -1;
      }
      out->blobs[i].addr_off = addr_off;
      out->blobs[i].body_off = body_off;
      out->blobs[i].body_len = (uint32_t)blen;
    }
  }

  /* §2 Consts */
  uint64_t num_consts = 0;
  if (cur_read_tagn(&cur, 0, NULL, &num_consts) != 0) {
    fprintf(stderr, "%s: truncated §2 consts count\n", path);
    ixe_parsed_free(out);
    return -1;
  }
  out->summary.num_consts = num_consts;
  if (collect_spans && num_consts > 0) {
    if (num_consts > (uint64_t)(SIZE_MAX / sizeof(ixe_rec_span))) {
      fprintf(stderr, "%s: §2 consts count overflow\n", path);
      ixe_parsed_free(out);
      return -1;
    }
    out->consts = malloc((size_t)num_consts * sizeof(ixe_rec_span));
    if (!out->consts) {
      perror("malloc ixe const spans");
      ixe_parsed_free(out);
      return -1;
    }
    out->consts_count = (size_t)num_consts;
  }
  prev_addr = NULL;
  for (uint64_t i = 0; i < num_consts; i++) {
    if (IXE_ADDR_BYTES > cur.size - cur.pos) {
      fprintf(stderr, "%s: truncated §2 const addr %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    size_t addr_off = cur.pos;
    const uint8_t *addr = cur.data + addr_off;
    if (prev_addr && memcmp(prev_addr, addr, IXE_ADDR_BYTES) >= 0) {
      fprintf(stderr, "%s: §2 consts not strictly ascending at %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    prev_addr = addr;
    cur.pos += IXE_ADDR_BYTES;

    uint64_t clen = 0;
    if (cur_read_tagn(&cur, 0, NULL, &clen) != 0) {
      fprintf(stderr, "%s: truncated §2 const len %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    size_t body_off = cur.pos;
    if (cur_skip(&cur, clen) != 0) {
      fprintf(stderr, "%s: truncated §2 const body %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    out->summary.total_const_bytes += clen;
    if (collect_spans) {
      if (clen > UINT32_MAX) {
        fprintf(stderr, "%s: §2 const %" PRIu64 " exceeds 4 GiB\n", path, i);
        ixe_parsed_free(out);
        return -1;
      }
      out->consts[i].addr_off = addr_off;
      out->consts[i].body_off = body_off;
      out->consts[i].body_len = (uint32_t)clen;
    }
  }

  /* §3 anon_hints */
  uint64_t num_hints = 0;
  if (cur_read_tagn(&cur, 0, NULL, &num_hints) != 0) {
    fprintf(stderr, "%s: truncated §3 anon_hints count\n", path);
    ixe_parsed_free(out);
    return -1;
  }
  if (num_hints > num_consts) {
    fprintf(stderr, "%s: §3 hint count %" PRIu64 " exceeds const count %" PRIu64 "\n",
            path, num_hints, num_consts);
    ixe_parsed_free(out);
    return -1;
  }
  out->summary.num_anon_hints = num_hints;
  uint64_t hint_cursor = 0;
  for (uint64_t i = 0; i < num_hints; i++) {
    uint64_t delta = 0;
    uint64_t fused = 0;
    if (cur_read_tagn(&cur, 0, NULL, &delta) != 0 ||
        cur_read_tagn(&cur, 0, NULL, &fused) != 0) {
      fprintf(stderr, "%s: truncated §3 hint %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    if (delta == 0 || delta - 1ULL > num_consts - hint_cursor ||
        hint_cursor + delta - 1ULL >= num_consts) {
      fprintf(stderr, "%s: §3 hint %" PRIu64 " index out of range\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    hint_cursor = hint_cursor + delta;
  }

  /* §4 Names */
  uint64_t num_names = 0;
  if (cur_read_tagn(&cur, 0, NULL, &num_names) != 0) {
    fprintf(stderr, "%s: truncated §4 names count\n", path);
    ixe_parsed_free(out);
    return -1;
  }
  out->summary.num_names = num_names;
  for (uint64_t i = 0; i < num_names; i++) {
    if (cur_skip(&cur, IXE_ADDR_BYTES) != 0) {
      fprintf(stderr, "%s: truncated §4 name addr %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    uint8_t ntag = 0;
    if (cur_read_u8(&cur, &ntag) != 0) {
      fprintf(stderr, "%s: truncated §4 name tag %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    if (ntag == 0u) {
      /* anonymous */
    } else if (ntag == 1u || ntag == 2u) {
      uint64_t nlen = 0;
      if (cur_skip(&cur, IXE_ADDR_BYTES) != 0 ||
          cur_read_tagn(&cur, 0, NULL, &nlen) != 0 ||
          cur_skip(&cur, nlen) != 0) {
        fprintf(stderr, "%s: truncated §4 name component %" PRIu64 "\n", path, i);
        ixe_parsed_free(out);
        return -1;
      }
    } else {
      fprintf(stderr, "%s: invalid §4 name tag %u at %" PRIu64 "\n", path, (unsigned)ntag, i);
      ixe_parsed_free(out);
      return -1;
    }
  }

  /* §5 Named */
  uint64_t num_named = 0;
  if (cur_read_tagn(&cur, 0, NULL, &num_named) != 0) {
    fprintf(stderr, "%s: truncated §5 named count\n", path);
    ixe_parsed_free(out);
    return -1;
  }
  out->summary.num_named = num_named;
  for (uint64_t i = 0; i < num_named; i++) {
    uint64_t name_idx = 0, const_rank = 0, opt_hint = 0, meta_len = 0;
    if (cur_read_tagn(&cur, 0, NULL, &name_idx) != 0 ||
        cur_read_tagn(&cur, 0, NULL, &const_rank) != 0 ||
        cur_read_tagn(&cur, 0, NULL, &opt_hint) != 0 ||
        cur_read_tagn(&cur, 0, NULL, &meta_len) != 0 ||
        cur_skip(&cur, meta_len) != 0) {
      fprintf(stderr, "%s: truncated §5 named entry %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    if (name_idx >= num_names || const_rank >= num_consts) {
      fprintf(stderr, "%s: §5 named entry %" PRIu64 " out of range (name=%" PRIu64 "/%" PRIu64
                      " const=%" PRIu64 "/%" PRIu64 ")\n",
              path, i, name_idx, num_names, const_rank, num_consts);
      ixe_parsed_free(out);
      return -1;
    }
  }

  /* §6 Comms: each entry is addr (64) + secret (64) + payload (64) = 192 bytes */
  uint64_t num_comms = 0;
  if (cur_read_tagn(&cur, 0, NULL, &num_comms) != 0) {
    fprintf(stderr, "%s: truncated §6 comms count\n", path);
    ixe_parsed_free(out);
    return -1;
  }
  out->summary.num_comms = num_comms;
  prev_addr = NULL;
  for (uint64_t i = 0; i < num_comms; i++) {
    if (3u * IXE_ADDR_BYTES > cur.size - cur.pos) {
      fprintf(stderr, "%s: truncated §6 comm %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    const uint8_t *addr = cur.data + cur.pos;
    if (prev_addr && memcmp(prev_addr, addr, IXE_ADDR_BYTES) >= 0) {
      fprintf(stderr, "%s: §6 comms not strictly ascending at %" PRIu64 "\n", path, i);
      ixe_parsed_free(out);
      return -1;
    }
    prev_addr = addr;
    cur.pos += 3u * IXE_ADDR_BYTES;
  }

  /* Optional §7 CircuitMeta (`0xE8 0x10` + TagN(0) payload_len + payload) */
  if (cur.size - cur.pos >= 2u &&
      cur.data[cur.pos] == 0xE8u && cur.data[cur.pos + 1u] == 0x10u) {
    uint8_t cm_flag = 0;
    uint64_t cm_ver = 0;
    uint64_t cm_len = 0;
    if (cur_read_tagn(&cur, 4, &cm_flag, &cm_ver) != 0 ||
        cur_read_tagn(&cur, 0, NULL, &cm_len) != 0 ||
        cur_skip(&cur, cm_len) != 0) {
      fprintf(stderr, "%s: truncated §7 circuit_meta\n", path);
      ixe_parsed_free(out);
      return -1;
    }
    out->summary.has_circuit_meta = 1;
    out->summary.circuit_meta_bytes = cm_len;
  }

  if (cur.pos != cur.size) {
    fprintf(stderr, "%s: %zu trailing bytes after final .ixe section\n",
            path, cur.size - cur.pos);
    ixe_parsed_free(out);
    return -1;
  }
  return 0;
}

static int mmap_readonly_fd(int fd, const char *path, const uint8_t **out_buf, size_t *out_size) {
  struct stat st;
  if (fstat(fd, &st) != 0) {
    fprintf(stderr, "fstat %s: %s\n", path, strerror(errno));
    return -1;
  }
  if (!S_ISREG(st.st_mode)) {
    fprintf(stderr, "%s: not a regular file\n", path);
    return -1;
  }
  if (st.st_size < 8) {
    fprintf(stderr, "%s: file too small (%lld bytes)\n", path, (long long)st.st_size);
    return -1;
  }
  if ((uint64_t)st.st_size > (uint64_t)SIZE_MAX) {
    fprintf(stderr, "%s: file too large (%lld bytes)\n", path, (long long)st.st_size);
    return -1;
  }
  size_t fsz = (size_t)st.st_size;
  void *p = mmap(NULL, fsz, PROT_READ, MAP_PRIVATE, fd, 0);
  if (p == MAP_FAILED) {
    fprintf(stderr, "mmap %s: %s\n", path, strerror(errno));
    return -1;
  }
  *out_buf = (const uint8_t *)p;
  *out_size = fsz;
  return 0;
}

static int mmap_readonly_file(const char *path, const uint8_t **out_buf, size_t *out_size) {
  int fd = open(path, O_RDONLY);
  if (fd < 0) {
    fprintf(stderr, "cannot open %s: %s\n", path, strerror(errno));
    return -1;
  }
  int rc = mmap_readonly_fd(fd, path, out_buf, out_size);
  close(fd);
  return rc;
}

int ixe_inspect_file(const char *path, ixe_summary *out) {
  const uint8_t *buf = NULL;
  size_t size = 0;
  if (mmap_readonly_file(path, &buf, &size) != 0) return -1;
  ixe_parsed parsed;
  int rc = parse_ixe_buffer(buf, size, path, 0, &parsed);
  if (rc == 0 && out) {
    *out = parsed.summary;
  }
  ixe_parsed_free(&parsed);
  munmap((void *)(uintptr_t)buf, size);
  return rc;
}

/* ---- Chunk container construction helpers ---- */

static int append_chunk(cf_chunk_list *list, size_t *cap, cf_chunk ch) {
  if (list->count == *cap) {
    size_t new_cap = 0;
    if (*cap == 0) {
      new_cap = 16u;
    } else if (*cap > SIZE_MAX / (2u * sizeof(cf_chunk))) {
      fprintf(stderr, "chunk list capacity overflow\n");
      return -1;
    } else {
      new_cap = *cap * 2u;
    }
    cf_chunk *next = realloc(list->items, new_cap * sizeof(cf_chunk));
    if (!next) {
      perror("realloc chunk list");
      return -1;
    }
    list->items = next;
    *cap = new_cap;
  }
  if ((uint64_t)ch.byte_len > UINT64_MAX - list->total_bytes ||
      (uint64_t)ch.decl_count > UINT64_MAX - list->total_decls ||
      (uint64_t)ch.task_count > UINT64_MAX - list->total_tasks) {
    fprintf(stderr, "chunk list aggregate counter overflow\n");
    return -1;
  }
  list->items[list->count++] = ch;
  list->total_bytes += (uint64_t)ch.byte_len;
  list->total_decls += (uint64_t)ch.decl_count;
  list->total_tasks += (uint64_t)ch.task_count;
  return 0;
}

static int make_chunk_from_raw(const uint8_t *raw, size_t byte_len, int packed_w32,
                               const char *path, cf_chunk *out) {
  if (byte_len < 8u || byte_len > CF_MAX_CHUNK_RAW_BYTES) {
    fprintf(stderr, "%s: invalid chunk byte_len=%zu (allowed 8..%" PRIu64 ")\n",
            path, byte_len, (uint64_t)CF_MAX_CHUNK_RAW_BYTES);
    return -1;
  }
  uint32_t magic = load_le32(raw);
  uint32_t decl_count = 0;
  uint32_t task_count = 0;
  if (magic == CFK1_MAGIC) {
    if (byte_len < 24u || (byte_len % 4u) != 0u) {
      fprintf(stderr, "%s: truncated or unaligned CFK1 chunk (%zu bytes)\n", path, byte_len);
      return -1;
    }
    decl_count = load_le32(raw + 4);
    task_count = load_le32(raw + 8);
    uint32_t num_levels = load_le32(raw + 12);
    size_t n_words = byte_len / 4u;
    if ((size_t)num_levels > n_words - 4u) {
      fprintf(stderr, "%s: corrupt CFK1 num_levels=%u exceeds %zu words\n",
              path, num_levels, n_words);
      return -1;
    }
  } else if (magic == IXK1_MAGIC) {
    decl_count = load_le32(raw + 4);
    task_count = decl_count;
  } else {
    fprintf(stderr, "%s: unsupported chunk magic %#010x (expected CFK1 or IXK1)\n",
            path, magic);
    return -1;
  }
  uint64_t *cell = cf_alloc_immortal_u32_cell(raw, byte_len, packed_w32);
  if (!cell) return -1;
  out->cell = cell;
  out->byte_len = byte_len;
  out->decl_count = decl_count;
  out->task_count = task_count;
  return 0;
}

/* Pack a slice of `.ixe` records (blobs or consts) into one bounded `IXEB` chunk:
 *   [0..3]   "IXEB" (0x42455849)
 *   [4..7]   flags (IXEB_FLAG_*)
 *   [8..11]  record_count
 *   [12..15] task_count (consts count in this batch; 0 for blob-only/binding batches)
 *   followed by `record_count` entries of:
 *     addr[64] || uint32_le payload_len || payload[payload_len]
 */
static int emit_ixeb_batch(const uint8_t *file_buf, uint32_t flags,
                           const ixe_rec_span *spans, size_t lo, size_t hi,
                           int include_binding, const uint8_t *binding_addr,
                           const uint8_t *binding_bytes, size_t binding_len,
                           int packed_w32, cf_chunk_list *list, size_t *cap) {
  size_t rec_count = hi - lo + (include_binding ? 1u : 0u);
  size_t total_len = 16u;
  if (include_binding) {
    total_len += (IXE_ADDR_BYTES + 4u) + binding_len;
  }
  for (size_t i = lo; i < hi; i++) {
    total_len += (IXE_ADDR_BYTES + 4u) + (size_t)spans[i].body_len;
  }
  if (total_len > CF_MAX_CHUNK_RAW_BYTES) {
    fprintf(stderr, "IXEB batch length %zu exceeds cap %" PRIu64 "\n",
            total_len, (uint64_t)CF_MAX_CHUNK_RAW_BYTES);
    return -1;
  }
  uint8_t *buf = malloc(total_len);
  if (!buf) {
    perror("malloc IXEB batch");
    return -1;
  }
  uint32_t tasks = (flags & IXEB_FLAG_CONSTS) ? (uint32_t)(hi - lo) : 0u;
  store_le32(buf + 0, IXEB_MAGIC);
  store_le32(buf + 4, flags);
  store_le32(buf + 8, (uint32_t)rec_count);
  store_le32(buf + 12, tasks);
  size_t pos = 16u;
  if (include_binding) {
    memcpy(buf + pos, binding_addr, IXE_ADDR_BYTES);
    pos += IXE_ADDR_BYTES;
    store_le32(buf + pos, (uint32_t)binding_len);
    pos += 4u;
    if (binding_len > 0) {
      memcpy(buf + pos, binding_bytes, binding_len);
      pos += binding_len;
    }
  }
  for (size_t i = lo; i < hi; i++) {
    memcpy(buf + pos, file_buf + spans[i].addr_off, IXE_ADDR_BYTES);
    pos += IXE_ADDR_BYTES;
    store_le32(buf + pos, spans[i].body_len);
    pos += 4u;
    if (spans[i].body_len > 0) {
      memcpy(buf + pos, file_buf + spans[i].body_off, spans[i].body_len);
      pos += spans[i].body_len;
    }
  }
  uint64_t *cell = cf_alloc_immortal_u32_cell(buf, pos, packed_w32);
  free(buf);
  if (!cell) return -1;

  cf_chunk ch;
  ch.cell = cell;
  ch.byte_len = pos;
  ch.decl_count = tasks;
  ch.task_count = tasks;
  if (append_chunk(list, cap, ch) != 0) {
    free(cell);
    return -1;
  }
  return 0;
}

static int load_ixe_as_batches(const uint8_t *buf, size_t size, const char *path,
                               int packed_w32, size_t max_chunk_bytes,
                               uint64_t max_chunks, cf_chunk_list *out) {
  if (max_chunk_bytes < (64u << 10)) max_chunk_bytes = 64u << 10;
  if (max_chunk_bytes > CF_MAX_CHUNK_RAW_BYTES) max_chunk_bytes = CF_MAX_CHUNK_RAW_BYTES;

  ixe_parsed parsed;
  if (parse_ixe_buffer(buf, size, path, 1, &parsed) != 0) {
    return -1;
  }
  out->format = CF_FMT_IXE;
  out->file_bytes = (uint64_t)size;
  out->ixe = parsed.summary;
  size_t cap = 0;

  /* Emit role-binding header batch (if v5) */
  if (parsed.summary.has_binding) {
    if (max_chunks == 0 || out->count < (size_t)max_chunks) {
      if (parsed.summary.binding_bytes > CF_MAX_CHUNK_RAW_BYTES - (16u + IXE_ADDR_BYTES + 4u)) {
        fprintf(stderr, "%s: v5 role binding too large (%" PRIu64 " bytes)\n",
                path, parsed.summary.binding_bytes);
        ixe_parsed_free(&parsed);
        return -1;
      }
      if (emit_ixeb_batch(buf, IXEB_FLAG_BINDING, NULL, 0, 0,
                          1, parsed.summary.binding_addr,
                          buf + parsed.binding_off, (size_t)parsed.summary.binding_bytes,
                          packed_w32, out, &cap) != 0) {
        ixe_parsed_free(&parsed);
        return -1;
      }
    }
  }

  /* Emit bounded §1 blob batches */
  size_t i = 0;
  while (i < parsed.blobs_count && (max_chunks == 0 || out->count < (size_t)max_chunks)) {
    size_t lo = i;
    size_t acc = 16u;
    while (i < parsed.blobs_count) {
      size_t need = (IXE_ADDR_BYTES + 4u) + (size_t)parsed.blobs[i].body_len;
      if (i > lo && acc + need > max_chunk_bytes) break;
      acc += need;
      i++;
    }
    if (emit_ixeb_batch(buf, IXEB_FLAG_BLOBS, parsed.blobs, lo, i,
                        0, NULL, NULL, 0, packed_w32, out, &cap) != 0) {
      ixe_parsed_free(&parsed);
      return -1;
    }
  }

  /* Emit bounded §2 const batches */
  i = 0;
  while (i < parsed.consts_count && (max_chunks == 0 || out->count < (size_t)max_chunks)) {
    size_t lo = i;
    size_t acc = 16u;
    while (i < parsed.consts_count) {
      size_t need = (IXE_ADDR_BYTES + 4u) + (size_t)parsed.consts[i].body_len;
      if (i > lo && acc + need > max_chunk_bytes) break;
      acc += need;
      i++;
    }
    if (emit_ixeb_batch(buf, IXEB_FLAG_CONSTS, parsed.consts, lo, i,
                        0, NULL, NULL, 0, packed_w32, out, &cap) != 0) {
      ixe_parsed_free(&parsed);
      return -1;
    }
  }

  ixe_parsed_free(&parsed);
  return 0;
}

static int read_exact_fp(FILE *fp, uint8_t *dst, size_t n, const char *path) {
  size_t got = fread(dst, 1, n, fp);
  if (got != n) {
    fprintf(stderr, "%s: unexpected EOF (wanted %zu, got %zu)\n", path, n, got);
    return -1;
  }
  return 0;
}

static int pread_exact_fd(int fd, uint8_t *dst, size_t n, off_t off, const char *path) {
  size_t done = 0;
  while (done < n) {
    ssize_t got = pread(fd, dst + done, n - done, off + (off_t)done);
    if (got < 0) {
      if (errno == EINTR) continue;
      fprintf(stderr, "pread %s: %s\n", path, strerror(errno));
      return -1;
    }
    if (got == 0) {
      fprintf(stderr, "%s: unexpected EOF (wanted %zu, got %zu)\n", path, n, done);
      return -1;
    }
    done += (size_t)got;
  }
  return 0;
}

int cf_load_chunks_file(const char *path, int packed_w32, size_t max_chunk_bytes,
                        uint64_t max_chunks, cf_chunk_list *out) {
  memset(out, 0, sizeof(*out));
  int fd = open(path, O_RDONLY);
  if (fd < 0) {
    fprintf(stderr, "cannot open %s: %s\n", path, strerror(errno));
    return -1;
  }
  struct stat st;
  if (fstat(fd, &st) != 0) {
    fprintf(stderr, "fstat %s: %s\n", path, strerror(errno));
    close(fd);
    return -1;
  }
  if (!S_ISREG(st.st_mode)) {
    fprintf(stderr, "%s: not a regular file\n", path);
    close(fd);
    return -1;
  }
  if (st.st_size < 8) {
    fprintf(stderr, "%s: file too small (%lld bytes)\n", path, (long long)st.st_size);
    close(fd);
    return -1;
  }
  if ((uint64_t)st.st_size > (uint64_t)SIZE_MAX) {
    fprintf(stderr, "%s: file too large (%lld bytes)\n", path, (long long)st.st_size);
    close(fd);
    return -1;
  }
  size_t fsz = (size_t)st.st_size;

  uint8_t hdr[8];
  if (pread_exact_fd(fd, hdr, 8, 0, path) != 0) {
    close(fd);
    return -1;
  }
  uint32_t magic = load_le32(hdr);

  /* Detect `.ixe` v4/v5 first byte (`0xE4` for v4, `0xE5` for v5). */
  if (magic != CFK1_MAGIC && magic != CFKC_MAGIC &&
      magic != IXK1_MAGIC && magic != IXKC_MAGIC &&
      (hdr[0] == 0xE4u || hdr[0] == 0xE5u)) {
    const uint8_t *buf = NULL;
    size_t size = 0;
    int mrc = mmap_readonly_fd(fd, path, &buf, &size);
    close(fd);
    if (mrc != 0) return -1;
    int rc = load_ixe_as_batches(buf, size, path, packed_w32, max_chunk_bytes, max_chunks, out);
    munmap((void *)(uintptr_t)buf, size);
    if (rc != 0) cf_free_chunk_list(out);
    return rc;
  }

  if (magic == CFK1_MAGIC || magic == IXK1_MAGIC) {
    out->format = (magic == CFK1_MAGIC) ? CF_FMT_CFK1 : CF_FMT_IXK1;
    const uint8_t *buf = NULL;
    size_t size = 0;
    int mrc = mmap_readonly_fd(fd, path, &buf, &size);
    close(fd);
    if (mrc != 0) return -1;
    out->file_bytes = (uint64_t)size;
    size_t cap = 0;
    cf_chunk ch;
    if (make_chunk_from_raw(buf, size, packed_w32, path, &ch) != 0) {
      munmap((void *)(uintptr_t)buf, size);
      return -1;
    }
    munmap((void *)(uintptr_t)buf, size);
    if (append_chunk(out, &cap, ch) != 0) {
      free(ch.cell);
      return -1;
    }
    return 0;
  }

  if (magic == CFKC_MAGIC || magic == IXKC_MAGIC) {
    out->format = (magic == CFKC_MAGIC) ? CF_FMT_CFKC : CF_FMT_IXKC;
    out->file_bytes = (uint64_t)fsz;
    if (lseek(fd, 8, SEEK_SET) != 8) {
      fprintf(stderr, "lseek %s: %s\n", path, strerror(errno));
      close(fd);
      return -1;
    }
    FILE *fp = fdopen(fd, "rb");
    if (!fp) {
      fprintf(stderr, "fdopen %s: %s\n", path, strerror(errno));
      close(fd);
      return -1;
    }
    uint32_t n_chunks = load_le32(hdr + 4);
    uint32_t limit = n_chunks;
    if (max_chunks > 0 && max_chunks < (uint64_t)limit) {
      limit = (uint32_t)max_chunks;
    }
    size_t cap = 0u;
    size_t scratch_cap = 4u << 20;
    uint8_t *scratch = malloc(scratch_cap);
    if (!scratch) {
      perror("malloc chunk scratch");
      fclose(fp);
      cf_free_chunk_list(out);
      return -1;
    }
    for (uint32_t i = 0; i < limit; i++) {
      uint8_t lb[4];
      if (read_exact_fp(fp, lb, 4, path) != 0) {
        free(scratch);
        fclose(fp);
        cf_free_chunk_list(out);
        return -1;
      }
      uint32_t clen = load_le32(lb);
      if (clen < 8u || (uint64_t)clen > CF_MAX_CHUNK_RAW_BYTES) {
        fprintf(stderr, "%s: chunk %u bad length %u\n", path, i, clen);
        free(scratch);
        fclose(fp);
        cf_free_chunk_list(out);
        return -1;
      }
      if ((size_t)clen > scratch_cap) {
        while (scratch_cap < (size_t)clen) scratch_cap *= 2u;
        uint8_t *next = realloc(scratch, scratch_cap);
        if (!next) {
          perror("realloc chunk scratch");
          free(scratch);
          fclose(fp);
          cf_free_chunk_list(out);
          return -1;
        }
        scratch = next;
      }
      if (read_exact_fp(fp, scratch, (size_t)clen, path) != 0) {
        free(scratch);
        fclose(fp);
        cf_free_chunk_list(out);
        return -1;
      }
      cf_chunk ch;
      if (make_chunk_from_raw(scratch, (size_t)clen, packed_w32, path, &ch) != 0) {
        free(scratch);
        fclose(fp);
        cf_free_chunk_list(out);
        return -1;
      }
      if (append_chunk(out, &cap, ch) != 0) {
        free(ch.cell);
        free(scratch);
        fclose(fp);
        cf_free_chunk_list(out);
        return -1;
      }
    }
    if (max_chunks == 0 || (uint64_t)n_chunks <= max_chunks) {
      uint8_t extra = 0;
      if (fread(&extra, 1, 1, fp) != 0) {
        fprintf(stderr, "%s: trailing bytes after final chunk in %s container\n",
                path, cf_format_name(out->format));
        free(scratch);
        fclose(fp);
        cf_free_chunk_list(out);
        return -1;
      }
      if (ferror(fp)) {
        fprintf(stderr, "%s: read error checking EOF: %s\n", path, strerror(errno));
        free(scratch);
        fclose(fp);
        cf_free_chunk_list(out);
        return -1;
      }
    }
    free(scratch);
    fclose(fp);
    return 0;
  }

  fprintf(stderr, "%s: unknown magic %#010x (expected CFK1, CFKC, IXK1, IXKC, or .ixe v4/v5)\n",
          path, magic);
  close(fd);
  return -1;
}

void cf_free_chunk_list(cf_chunk_list *list) {
  if (!list) return;
  for (size_t i = 0; i < list->count; i++) {
    free(list->items[i].cell);
  }
  free(list->items);
  memset(list, 0, sizeof(*list));
}

/* Genuine full `CFK1` fixtures for `--verify-mprotect` (matching
 * `Ix.Kernel.cfSelfTestChunk` in `NativeABI.lean` word-for-word, 64 B B2M16 addrs):
 *   valid != 0 (52 words / 208 bytes): mode=2 polyId (∀ A : Prop, A → A := λ A x, x)
 *   valid == 0 (34 words / 136 bytes): mode=1 ill-typed Prop : Prop := Prop */
cf_chunk cf_make_builtin_verify_chunk(int valid, int packed_w32) {
  static const uint32_t k_valid_words[52] = {
      CFK1_MAGIC, 1u, 1u, 1u, 0u, 7u,
      2u, 0u, 0u, 0u, 0u, 1u, 6u, 1u,
      2u, 0u, 6u, 0u, 3u, 0u, 5u, 1u,
      1u, 0u, 5u, 0u, 5u, 0u, 0u, 0u,
      2u, 0u, 0u, 0u, 0u, 0u, 0u, 0u,
      0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u,
      0u, 0u, 0u, 4u, 6u, 1u
  };
  static const uint32_t k_invalid_words[34] = {
      CFK1_MAGIC, 1u, 1u, 1u, 0u, 1u,
      2u, 0u, 0u, 0u, 1u, 0u, 0u,
      0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u,
      0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u,
      0u, 0u, 1u, 0u, 0u
  };
  const uint32_t *words = valid ? k_valid_words : k_invalid_words;
  size_t nwords = valid ? 52u : 34u;
  uint8_t buf[52u * 4u];
  for (size_t i = 0; i < nwords; i++) {
    store_le32(buf + i * 4u, words[i]);
  }
  cf_chunk ch;
  ch.cell = cf_alloc_immortal_u32_cell(buf, nwords * 4u, packed_w32);
  if (!ch.cell) {
    fprintf(stderr, "cf_make_builtin_verify_chunk: out of memory\n");
    exit(2);
  }
  ch.byte_len = nwords * 4u;
  ch.decl_count = 1u;
  ch.task_count = 1u;
  return ch;
}

const char *cf_format_name(cf_file_format fmt) {
  switch (fmt) {
    case CF_FMT_CFK1: return "CFK1";
    case CF_FMT_CFKC: return "CFKC";
    case CF_FMT_IXK1: return "IXK1";
    case CF_FMT_IXKC: return "IXKC";
    case CF_FMT_IXE:  return "IXE";
    default:          return "UNKNOWN";
  }
}

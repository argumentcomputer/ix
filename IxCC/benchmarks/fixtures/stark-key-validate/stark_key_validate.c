/*
 * K4 / Self-Hosted `stark-key-validate`: pure C99 (CompCert-compatible) twin
 * of StarkKeyValidate.lean (modeled directly on Ix/Cert/MultiStark/StarkKey.lean).
 *
 * Implements pure-C99 Protocol `v6` Multi-STARK verifying-key decoding,
 * structural DAG + degree + lookup-prefix + Stage2 reachability + security-floor
 * + blowup-budget + preprocessed-trailer validation, two-pass BLAKE3
 * `derive_key("multi-stark/v6/vk")` verification, and raw BLAKE3 content digest
 * over the exact deterministic synthetic VK stream (with deterministic zero-leak
 * heap cleanup).
 *
 * Build: ccomp -O -fstruct-passing stark_key_validate.c -o stark_key_validate
 *        cc -O2 stark_key_validate.c -o stark_key_validate
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* 1. BLAKE3 (hashBytes + deriveKeyBytes) */

static const uint32_t B3_IV[8] = {
  0x6A09E667U, 0xBB67AE85U, 0x3C6EF372U, 0xA54FF53AU,
  0x510E527FU, 0x9B05688CU, 0x1F83D9ABU, 0x5BE0CD19U
};

static const uint8_t B3_SCHED[7][16] = {
  { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 },
  { 2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8 },
  { 3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1 },
  { 10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6 },
  { 12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4 },
  { 9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7 },
  { 11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13 }
};

enum {
  FLAG_CHUNK_START = 1U,
  FLAG_CHUNK_END = 2U,
  FLAG_PARENT = 4U,
  FLAG_ROOT = 8U,
  FLAG_DERIVE_KEY_CONTEXT = 32U,
  FLAG_DERIVE_KEY_MATERIAL = 64U
};

static const uint8_t VK_CTX_BYTES[17] = {
  0x6d, 0x75, 0x6c, 0x74, 0x69, 0x2d, 0x73, 0x74, 0x61, 0x72, 0x6b,
  0x2f, 0x76, 0x36, 0x2f, 0x76, 0x6b
};

static uint32_t rotr32(uint32_t w, unsigned c) {
  return (w >> c) | (w << (32U - c));
}

static void b3_g(uint32_t st[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
  uint32_t va = st[a], vb = st[b], vc = st[c], vd = st[d];
  va = va + vb + mx;
  vd = rotr32(vd ^ va, 16);
  vc = vc + vd;
  vb = rotr32(vb ^ vc, 12);
  va = va + vb + my;
  vd = rotr32(vd ^ va, 8);
  vc = vc + vd;
  vb = rotr32(vb ^ vc, 7);
  st[a] = va; st[b] = vb; st[c] = vc; st[d] = vd;
}

static void b3_compress(const uint32_t cv[8], const uint32_t msg[16], uint64_t counter,
                        uint32_t block_len, uint32_t flags, uint32_t out[8]) {
  uint32_t st[16];
  for (int i = 0; i < 8; i++) st[i] = cv[i];
  st[8] = B3_IV[0]; st[9] = B3_IV[1]; st[10] = B3_IV[2]; st[11] = B3_IV[3];
  st[12] = (uint32_t)counter;
  st[13] = (uint32_t)(counter >> 32);
  st[14] = block_len;
  st[15] = flags;
  for (int r = 0; r < 7; r++) {
    const uint8_t *s = B3_SCHED[r];
    b3_g(st, 0, 4, 8, 12, msg[s[0]], msg[s[1]]);
    b3_g(st, 1, 5, 9, 13, msg[s[2]], msg[s[3]]);
    b3_g(st, 2, 6, 10, 14, msg[s[4]], msg[s[5]]);
    b3_g(st, 3, 7, 11, 15, msg[s[6]], msg[s[7]]);
    b3_g(st, 0, 5, 10, 15, msg[s[8]], msg[s[9]]);
    b3_g(st, 1, 6, 11, 12, msg[s[10]], msg[s[11]]);
    b3_g(st, 2, 7, 8, 13, msg[s[12]], msg[s[13]]);
    b3_g(st, 3, 4, 9, 14, msg[s[14]], msg[s[15]]);
  }
  for (int i = 0; i < 8; i++) out[i] = st[i] ^ st[i + 8];
}

static void b3_block_words(const uint8_t *buf, size_t offset, size_t len, uint32_t out[16]) {
  for (size_t w = 0; w < 16; w++) {
    size_t base = w * 4;
    uint32_t b0 = (base + 0 < len) ? (uint32_t)buf[offset + base + 0] : 0U;
    uint32_t b1 = (base + 1 < len) ? (uint32_t)buf[offset + base + 1] : 0U;
    uint32_t b2 = (base + 2 < len) ? (uint32_t)buf[offset + base + 2] : 0U;
    uint32_t b3 = (base + 3 < len) ? (uint32_t)buf[offset + base + 3] : 0U;
    out[w] = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
  }
}

typedef struct {
  uint32_t cv[8];
  uint32_t block[16];
  uint32_t block_len;
  uint64_t counter;
  uint32_t flags;
} B3Output;

static B3Output b3_chunk_output(const uint32_t key[8], uint32_t flags, const uint8_t *buf,
                                size_t offset, size_t len, uint64_t counter) {
  uint32_t cv[8];
  memcpy(cv, key, sizeof(cv));
  bool is_start = true;
  while (len > 64) {
    uint32_t blk[16];
    b3_block_words(buf, offset, 64, blk);
    uint32_t next[8];
    b3_compress(cv, blk, counter, 64, flags | (is_start ? FLAG_CHUNK_START : 0U), next);
    memcpy(cv, next, sizeof(cv));
    offset += 64;
    len -= 64;
    is_start = false;
  }
  B3Output out;
  memcpy(out.cv, cv, sizeof(cv));
  b3_block_words(buf, offset, len, out.block);
  out.block_len = (uint32_t)len;
  out.counter = counter;
  out.flags = flags | (is_start ? FLAG_CHUNK_START : 0U) | FLAG_CHUNK_END;
  return out;
}

static size_t largest_pow2_lt(size_t n) {
  size_t p = 1;
  while (p * 2 < n) p *= 2;
  return p;
}

static B3Output b3_subtree(const uint32_t key[8], uint32_t flags, const uint8_t *buf,
                           size_t offset, size_t len, uint64_t counter) {
  if (len <= 1024) {
    return b3_chunk_output(key, flags, buf, offset, len, counter);
  }
  size_t split = largest_pow2_lt(len);
  B3Output left = b3_subtree(key, flags, buf, offset, split, counter);
  B3Output right = b3_subtree(key, flags, buf, offset + split, len - split, counter + (uint64_t)(split / 1024));
  uint32_t lcv[8], rcv[8];
  b3_compress(left.cv, left.block, left.counter, left.block_len, left.flags, lcv);
  b3_compress(right.cv, right.block, right.counter, right.block_len, right.flags, rcv);
  B3Output out;
  memcpy(out.cv, key, sizeof(out.cv));
  for (int i = 0; i < 8; i++) {
    out.block[i] = lcv[i];
    out.block[8 + i] = rcv[i];
  }
  out.block_len = 64;
  out.counter = 0;
  out.flags = flags | FLAG_PARENT;
  return out;
}

static void b3_digest_cv(const uint32_t key[8], uint32_t flags, const uint8_t *buf, size_t len,
                         uint32_t out_cv[8]) {
  B3Output out = b3_subtree(key, flags, buf, 0, len, 0);
  b3_compress(out.cv, out.block, 0, out.block_len, out.flags | FLAG_ROOT, out_cv);
}

static void cv_to_bytes(const uint32_t cv[8], uint8_t out[32]) {
  for (int i = 0; i < 8; i++) {
    uint32_t w = cv[i];
    out[4 * i + 0] = (uint8_t)(w & 0xFFU);
    out[4 * i + 1] = (uint8_t)((w >> 8) & 0xFFU);
    out[4 * i + 2] = (uint8_t)((w >> 16) & 0xFFU);
    out[4 * i + 3] = (uint8_t)((w >> 24) & 0xFFU);
  }
}

static void b3_hash_bytes(const uint8_t *buf, size_t len, uint8_t out[32]) {
  uint32_t cv[8];
  b3_digest_cv(B3_IV, 0, buf, len, cv);
  cv_to_bytes(cv, out);
}

static void b3_derive_key_bytes(const uint8_t *ctx, size_t ctx_len,
                                const uint8_t *buf, size_t len, uint8_t out[32]) {
  uint32_t ctx_cv[8], mat_cv[8];
  b3_digest_cv(B3_IV, FLAG_DERIVE_KEY_CONTEXT, ctx, ctx_len, ctx_cv);
  b3_digest_cv(ctx_cv, FLAG_DERIVE_KEY_MATERIAL, buf, len, mat_cv);
  cv_to_bytes(mat_cv, out);
}

/* 2. Dynamic byte buffer helper */

typedef struct {
  uint8_t *data;
  size_t len;
  size_t cap;
} ByteBuf;

static void buf_init(ByteBuf *b, size_t cap) {
  b->data = (uint8_t *)malloc(cap);
  if (!b->data) abort();
  b->len = 0;
  b->cap = cap;
}

static void buf_reserve(ByteBuf *b, size_t add) {
  if (b->len + add <= b->cap) return;
  size_t ncap = b->cap ? b->cap : 256;
  while (ncap < b->len + add) ncap *= 2;
  uint8_t *nd = (uint8_t *)realloc(b->data, ncap);
  if (!nd) abort();
  b->data = nd;
  b->cap = ncap;
}

static void buf_push_u8(ByteBuf *b, uint8_t v) {
  buf_reserve(b, 1);
  b->data[b->len++] = v;
}

static void buf_push_u16le(ByteBuf *b, uint32_t v) {
  buf_reserve(b, 2);
  b->data[b->len++] = (uint8_t)(v & 0xFFU);
  b->data[b->len++] = (uint8_t)((v >> 8) & 0xFFU);
}

static void buf_push_u32le(ByteBuf *b, uint32_t v) {
  buf_reserve(b, 4);
  b->data[b->len++] = (uint8_t)(v & 0xFFU);
  b->data[b->len++] = (uint8_t)((v >> 8) & 0xFFU);
  b->data[b->len++] = (uint8_t)((v >> 16) & 0xFFU);
  b->data[b->len++] = (uint8_t)((v >> 24) & 0xFFU);
}

static void buf_push_u64le(ByteBuf *b, uint64_t v) {
  buf_push_u32le(b, (uint32_t)(v & 0xFFFFFFFFULL));
  buf_push_u32le(b, (uint32_t)(v >> 32));
}

static void buf_push_bytes(ByteBuf *b, const uint8_t *src, size_t n) {
  buf_reserve(b, n);
  memcpy(b->data + b->len, src, n);
  b->len += n;
}

static void buf_free(ByteBuf *b) {
  free(b->data);
  b->data = NULL;
  b->len = 0;
  b->cap = 0;
}

/* 3. Protocol v6 AST */

enum {
  MAX_LOOKUP_GROUP = 8,
  LOOKUP_NUM_PUBLICS = 12,
  MAX_PROOF_OF_WORK_BITS = 32,
  NO_PREP_INDEX = 0xFFFF
};

enum {
  SRC_PREPROCESSED = 0,
  SRC_MAIN = 1,
  SRC_STAGE2 = 2
};

enum {
  NODE_CONST = 0,
  NODE_VAR = 1,
  NODE_PUBLIC = 2,
  NODE_FIRST_ROW = 3,
  NODE_LAST_ROW = 4,
  NODE_TRANSITION = 5,
  NODE_ADD = 6,
  NODE_SUB = 7,
  NODE_MUL = 8,
  NODE_NEG = 9
};

typedef struct {
  uint8_t kind;
  uint8_t src;
  uint8_t off;
  uint32_t a; /* lo / col / idx / a */
  uint32_t b; /* hi / b */
} GraphNode;

typedef struct {
  uint32_t multiplicity;
  uint32_t *args;
  uint32_t num_args;
} CompiledLookup;

typedef struct {
  uint32_t main_width;
  uint32_t prep_width;
  uint32_t prep_height;
  uint32_t max_constraint_degree;
  uint32_t lookup_group_size;
  uint32_t lookup_prefix_len;
  GraphNode *nodes;
  uint32_t num_nodes;
  uint32_t *zeros;
  uint32_t num_zeros;
  CompiledLookup *lookups;
  uint32_t num_lookups;
} SysCircuit;

typedef struct {
  uint32_t log_blowup;
  uint32_t cap_height;
  uint32_t log_final_poly_len;
  uint32_t max_log_arity;
  uint32_t num_queries;
  uint32_t commit_pow_bits;
  uint32_t query_pow_bits;
} StarkParams;

typedef struct {
  uint8_t vk_digest[32];
  StarkParams params;
  SysCircuit *circuits;
  uint32_t num_circuits;
  bool has_prep_commit;
  uint32_t prep_cap_len;
  uint8_t *prep_cap_roots;
  int32_t *prep_indices; /* -1 for none */
} StarkSystem;

static void free_circuit(SysCircuit *c) {
  free(c->nodes);
  free(c->zeros);
  if (c->lookups) {
    for (uint32_t i = 0; i < c->num_lookups; i++) free(c->lookups[i].args);
    free(c->lookups);
  }
}

static void free_system(StarkSystem *sys) {
  if (sys->circuits) {
    for (uint32_t i = 0; i < sys->num_circuits; i++) free_circuit(&sys->circuits[i]);
    free(sys->circuits);
  }
  free(sys->prep_cap_roots);
  free(sys->prep_indices);
}

static uint32_t nat_log2(uint32_t n) {
  uint32_t acc = 0;
  while (n > 1) { n >>= 1; acc++; }
  return acc;
}

static bool is_pow2(uint32_t n) {
  return n > 0 && (n & (n - 1)) == 0;
}

static uint32_t circuit_logup_group_count(const SysCircuit *c) {
  uint32_t k = c->lookup_group_size == 0 ? 1 : c->lookup_group_size;
  return (c->num_lookups + k - 1) / k;
}

static uint32_t circuit_stage2_width(const SysCircuit *c) {
  uint32_t gc = circuit_logup_group_count(c);
  return (gc == 0 ? 1 : gc) * 3;
}

static uint32_t circuit_constraint_count(const SysCircuit *c) {
  uint32_t gc = circuit_logup_group_count(c);
  return c->num_zeros + (gc == 0 ? 1 : gc) * 3;
}

static bool respects_blowup_budget(uint32_t log_blowup, const SysCircuit *c) {
  uint32_t m = c->max_constraint_degree < 2 ? 2 : c->max_constraint_degree;
  uint32_t n = m - 1;
  return n <= 1 || nat_log2(n - 1) < log_blowup;
}

static bool node_is_lookup_plain(const GraphNode *nd) {
  switch (nd->kind) {
    case NODE_CONST:
    case NODE_ADD:
    case NODE_SUB:
    case NODE_MUL:
    case NODE_NEG:
      return true;
    case NODE_VAR:
      return nd->src != SRC_STAGE2;
    default:
      return false;
  }
}

static bool node_children_lt(const GraphNode *nd, uint32_t idx) {
  switch (nd->kind) {
    case NODE_ADD:
    case NODE_SUB:
    case NODE_MUL:
      return nd->a < idx && nd->b < idx;
    case NODE_NEG:
      return nd->a < idx;
    default:
      return true;
  }
}

/* 4. Wire Decoder */

typedef struct {
  const uint8_t *data;
  size_t len;
  size_t pos;
} Cursor;

static bool cur_u8(Cursor *c, uint8_t *out) {
  if (c->pos >= c->len) return false;
  *out = c->data[c->pos++];
  return true;
}

static bool cur_u16le(Cursor *c, uint32_t *out) {
  if (c->pos + 2 > c->len) return false;
  *out = (uint32_t)c->data[c->pos] | ((uint32_t)c->data[c->pos + 1] << 8);
  c->pos += 2;
  return true;
}

static bool cur_u32le(Cursor *c, uint32_t *out) {
  if (c->pos + 4 > c->len) return false;
  *out = (uint32_t)c->data[c->pos] |
         ((uint32_t)c->data[c->pos + 1] << 8) |
         ((uint32_t)c->data[c->pos + 2] << 16) |
         ((uint32_t)c->data[c->pos + 3] << 24);
  c->pos += 4;
  return true;
}

static bool cur_bytes(Cursor *c, uint8_t *out, size_t n) {
  if (c->pos + n > c->len) return false;
  memcpy(out, c->data + c->pos, n);
  c->pos += n;
  return true;
}

static bool read_graph_node(Cursor *c, uint32_t idx, GraphNode *out) {
  uint8_t tag = 0;
  if (!cur_u8(c, &tag)) return false;
  memset(out, 0, sizeof(*out));
  if (tag == 0) {
    uint32_t v = 0;
    if (!cur_u16le(c, &v)) return false;
    out->kind = NODE_CONST;
    out->a = v;
    out->b = 0;
    return true;
  }
  if (tag == 1) {
    uint32_t lo = 0, hi = 0;
    if (!cur_u32le(c, &lo) || !cur_u32le(c, &hi)) return false;
    if (hi == 0 && lo <= 0xFFFFU) return false;
    if (hi == 0xFFFFFFFFU && lo >= 1U) return false;
    out->kind = NODE_CONST;
    out->a = lo;
    out->b = hi;
    return true;
  }
  if (tag == 2) {
    uint8_t pi = 0;
    if (!cur_u8(c, &pi)) return false;
    out->kind = NODE_PUBLIC;
    out->a = pi;
    return true;
  }
  if (tag == 3) { out->kind = NODE_FIRST_ROW; return true; }
  if (tag == 4) { out->kind = NODE_LAST_ROW; return true; }
  if (tag == 5) { out->kind = NODE_TRANSITION; return true; }
  if (tag >= 6 && tag <= 8) {
    uint32_t a = 0, b = 0;
    if (!cur_u16le(c, &a) || !cur_u16le(c, &b)) return false;
    if (a >= idx || b >= idx) return false;
    out->kind = (uint8_t)(NODE_ADD + (tag - 6));
    out->a = a;
    out->b = b;
    return true;
  }
  if (tag == 9) {
    uint32_t a = 0;
    if (!cur_u16le(c, &a) || a >= idx) return false;
    out->kind = NODE_NEG;
    out->a = a;
    return true;
  }
  if (tag >= 10 && tag <= 15) {
    uint32_t col = 0;
    if (!cur_u16le(c, &col)) return false;
    uint8_t code = (uint8_t)(tag - 10);
    out->kind = NODE_VAR;
    out->src = (uint8_t)(code / 2);
    out->off = (uint8_t)(code % 2);
    out->a = col;
    return true;
  }
  return false;
}

static bool read_circuit(Cursor *c, SysCircuit *out) {
  memset(out, 0, sizeof(*out));
  uint8_t lgs = 0;
  if (!cur_u16le(c, &out->main_width) ||
      !cur_u16le(c, &out->prep_width) ||
      !cur_u32le(c, &out->prep_height) ||
      !cur_u16le(c, &out->max_constraint_degree) ||
      !cur_u8(c, &lgs) ||
      !cur_u16le(c, &out->num_nodes) ||
      !cur_u16le(c, &out->lookup_prefix_len)) {
    return false;
  }
  out->lookup_group_size = lgs;
  if (out->lookup_prefix_len > out->num_nodes || out->num_nodes > c->len - c->pos) return false;
  if (out->num_nodes > 0) {
    out->nodes = (GraphNode *)calloc(out->num_nodes, sizeof(GraphNode));
    if (!out->nodes) abort();
    for (uint32_t i = 0; i < out->num_nodes; i++) {
      if (!read_graph_node(c, i, &out->nodes[i])) return false;
    }
  }
  if (!cur_u16le(c, &out->num_zeros) || out->num_zeros > c->len - c->pos) return false;
  if (out->num_zeros > 0) {
    out->zeros = (uint32_t *)calloc(out->num_zeros, sizeof(uint32_t));
    if (!out->zeros) abort();
    for (uint32_t i = 0; i < out->num_zeros; i++) {
      if (!cur_u16le(c, &out->zeros[i])) return false;
    }
  }
  if (!cur_u16le(c, &out->num_lookups) || out->num_lookups > c->len - c->pos) return false;
  if (out->num_lookups > 0) {
    out->lookups = (CompiledLookup *)calloc(out->num_lookups, sizeof(CompiledLookup));
    if (!out->lookups) abort();
    for (uint32_t i = 0; i < out->num_lookups; i++) {
      uint32_t mult = 0, argc = 0;
      if (!cur_u16le(c, &mult) || !cur_u16le(c, &argc) || argc > c->len - c->pos) return false;
      out->lookups[i].multiplicity = mult;
      out->lookups[i].num_args = argc;
      if (argc > 0) {
        out->lookups[i].args = (uint32_t *)calloc(argc, sizeof(uint32_t));
        if (!out->lookups[i].args) abort();
        for (uint32_t j = 0; j < argc; j++) {
          if (!cur_u16le(c, &out->lookups[i].args[j])) return false;
        }
      }
    }
  }
  return true;
}

static bool decode_raw(const uint8_t *data, size_t len, StarkSystem *sys) {
  memset(sys, 0, sizeof(*sys));
  Cursor cur = { data, len, 0 };
  uint32_t proto = 0, ext = 0, fri = 0;
  if (!cur_u16le(&cur, &proto) || proto != 6) return false;
  if (!cur_u16le(&cur, &ext) || ext != 3) return false;
  if (!cur_u16le(&cur, &fri) || fri != 1) return false;
  if (!cur_bytes(&cur, sys->vk_digest, 32)) return false;
  if (!cur_u16le(&cur, &sys->params.log_blowup) ||
      !cur_u16le(&cur, &sys->params.cap_height) ||
      !cur_u16le(&cur, &sys->params.log_final_poly_len) ||
      !cur_u16le(&cur, &sys->params.max_log_arity) ||
      !cur_u16le(&cur, &sys->params.num_queries) ||
      !cur_u16le(&cur, &sys->params.commit_pow_bits) ||
      !cur_u16le(&cur, &sys->params.query_pow_bits)) {
    return false;
  }
  if (!cur_u16le(&cur, &sys->num_circuits) || sys->num_circuits > cur.len - cur.pos) return false;
  if (sys->num_circuits > 0) {
    sys->circuits = (SysCircuit *)calloc(sys->num_circuits, sizeof(SysCircuit));
    if (!sys->circuits) abort();
    for (uint32_t i = 0; i < sys->num_circuits; i++) {
      if (!read_circuit(&cur, &sys->circuits[i])) return false;
    }
  }
  uint8_t opt = 0;
  if (!cur_u8(&cur, &opt)) return false;
  if (opt == 0) {
    sys->has_prep_commit = false;
  } else if (opt == 1) {
    uint32_t cap_len = 0;
    if (!cur_u16le(&cur, &cap_len) || !is_pow2(cap_len)) return false;
    if ((size_t)cap_len * 32 > cur.len - cur.pos) return false;
    sys->has_prep_commit = true;
    sys->prep_cap_len = cap_len;
    sys->prep_cap_roots = (uint8_t *)malloc((size_t)cap_len * 32);
    if (!sys->prep_cap_roots) abort();
    if (!cur_bytes(&cur, sys->prep_cap_roots, (size_t)cap_len * 32)) return false;
  } else {
    return false;
  }
  if (sys->num_circuits > 0) {
    sys->prep_indices = (int32_t *)malloc(sys->num_circuits * sizeof(int32_t));
    if (!sys->prep_indices) abort();
    for (uint32_t i = 0; i < sys->num_circuits; i++) {
      uint32_t idx = 0;
      if (!cur_u16le(&cur, &idx)) return false;
      sys->prep_indices[i] = (idx == NO_PREP_INDEX) ? -1 : (int32_t)idx;
    }
  }
  return cur.pos == cur.len;
}

/* 5. Structural, Security-Floor & Cryptographic Validation */

static bool check_security_floor(const StarkParams *p) {
  if (p->cap_height != 0 || p->log_final_poly_len != 0 || p->max_log_arity != 1) return false;
  if (p->log_blowup < 1 || p->log_blowup > 4) return false;
  if (p->commit_pow_bits > MAX_PROOF_OF_WORK_BITS || p->query_pow_bits > MAX_PROOF_OF_WORK_BITS) return false;
  uint32_t min_q = (p->log_blowup == 1) ? 128 : (p->log_blowup == 2) ? 64 : (p->log_blowup == 3) ? 43 : 32;
  return p->num_queries >= min_q && (p->num_queries * p->log_blowup + p->query_pow_bits) >= 128;
}

static bool sweep_degrees(const SysCircuit *c, uint32_t *degs) {
  for (uint32_t i = 0; i < c->num_nodes; i++) {
    const GraphNode *nd = &c->nodes[i];
    switch (nd->kind) {
      case NODE_CONST:
      case NODE_PUBLIC:
      case NODE_TRANSITION:
        degs[i] = 0;
        break;
      case NODE_VAR:
      case NODE_FIRST_ROW:
      case NODE_LAST_ROW:
        degs[i] = 1;
        break;
      case NODE_ADD:
      case NODE_SUB:
        if (nd->a >= i || nd->b >= i) return false;
        degs[i] = degs[nd->a] >= degs[nd->b] ? degs[nd->a] : degs[nd->b];
        break;
      case NODE_MUL: {
        if (nd->a >= i || nd->b >= i) return false;
        uint64_t sum = (uint64_t)degs[nd->a] + (uint64_t)degs[nd->b];
        if (sum > 0xFFFFFFFFULL) return false;
        degs[i] = (uint32_t)sum;
        break;
      }
      case NODE_NEG:
        if (nd->a >= i) return false;
        degs[i] = degs[nd->a];
        break;
      default:
        return false;
    }
  }
  return true;
}

static bool check_zeros_no_stage2(const SysCircuit *c) {
  uint8_t *reached = (uint8_t *)calloc(c->num_nodes ? c->num_nodes : 1, 1);
  if (!reached) abort();
  for (uint32_t i = 0; i < c->num_zeros; i++) {
    if (c->zeros[i] >= c->num_nodes) { free(reached); return false; }
    reached[c->zeros[i]] = 1;
  }
  for (uint32_t k = 0; k < c->num_nodes; k++) {
    uint32_t id = c->num_nodes - 1 - k;
    if (!reached[id]) continue;
    const GraphNode *nd = &c->nodes[id];
    if (nd->kind == NODE_VAR && nd->src == SRC_STAGE2) {
      free(reached);
      return false;
    }
    if (nd->kind == NODE_ADD || nd->kind == NODE_SUB || nd->kind == NODE_MUL) {
      if (nd->a < c->num_nodes) reached[nd->a] = 1;
      if (nd->b < c->num_nodes) reached[nd->b] = 1;
    } else if (nd->kind == NODE_NEG) {
      if (nd->a < c->num_nodes) reached[nd->a] = 1;
    }
  }
  free(reached);
  return true;
}

static uint32_t derive_lookup_degree(const uint32_t *degs, const SysCircuit *c) {
  uint32_t k = c->lookup_group_size == 0 ? 1 : c->lookup_group_size;
  uint32_t num_groups = (c->num_lookups + k - 1) / k;
  uint32_t lookup_deg = 1;
  uint32_t m_degs[MAX_LOOKUP_GROUP];
  for (uint32_t g = 0; g < num_groups; g++) {
    uint32_t start = g * k;
    uint32_t stop = start + k < c->num_lookups ? start + k : c->num_lookups;
    uint32_t sum = 0;
    for (uint32_t j = start; j < stop; j++) {
      const CompiledLookup *lk = &c->lookups[j];
      uint32_t md = 0;
      for (uint32_t ai = 0; ai < lk->num_args; ai++) {
        uint32_t d = degs[lk->args[ai]];
        if (d > md) md = d;
      }
      sum += md;
      m_degs[j - start] = md;
    }
    if (sum + 1 > lookup_deg) lookup_deg = sum + 1;
    for (uint32_t off = 0; off < stop - start; off++) {
      const CompiledLookup *lk = &c->lookups[start + off];
      uint32_t mt = degs[lk->multiplicity] + (sum - m_degs[off]);
      if (mt > lookup_deg) lookup_deg = mt;
    }
  }
  return lookup_deg;
}

static uint32_t validate_circuit(uint32_t log_blowup, const SysCircuit *c) {
  if (c->prep_height == 0) {
    if (c->prep_width != 0) return 2;
  } else {
    if (c->prep_width == 0 || !is_pow2(c->prep_height)) return 2;
  }
  if (c->lookup_group_size < 1 || c->lookup_group_size > MAX_LOOKUP_GROUP) return 2;
  if (c->lookup_prefix_len > c->num_nodes) return 2;
  for (uint32_t i = 0; i < c->num_nodes; i++) {
    if (!node_children_lt(&c->nodes[i], i)) return 3;
  }
  uint32_t *degs = (uint32_t *)calloc(c->num_nodes ? c->num_nodes : 1, sizeof(uint32_t));
  if (!degs) abort();
  if (!sweep_degrees(c, degs)) { free(degs); return 3; }
  uint32_t s2w = circuit_stage2_width(c);
  for (uint32_t i = 0; i < c->num_nodes; i++) {
    const GraphNode *nd = &c->nodes[i];
    if (nd->kind == NODE_PUBLIC && nd->a >= LOOKUP_NUM_PUBLICS) { free(degs); return 4; }
    if (nd->kind == NODE_VAR) {
      uint32_t w = (nd->src == SRC_PREPROCESSED) ? c->prep_width :
                   (nd->src == SRC_MAIN) ? c->main_width : s2w;
      if (nd->a >= w) { free(degs); return 4; }
    }
  }
  uint32_t user_max_deg = 0;
  for (uint32_t i = 0; i < c->num_zeros; i++) {
    uint32_t z = c->zeros[i];
    if (z >= c->num_nodes) { free(degs); return 4; }
    if (degs[z] > user_max_deg) user_max_deg = degs[z];
  }
  for (uint32_t i = 0; i < c->lookup_prefix_len; i++) {
    if (!node_is_lookup_plain(&c->nodes[i])) { free(degs); return 5; }
  }
  for (uint32_t i = 0; i < c->num_lookups; i++) {
    const CompiledLookup *lk = &c->lookups[i];
    if (lk->multiplicity >= c->lookup_prefix_len) { free(degs); return 5; }
    for (uint32_t ai = 0; ai < lk->num_args; ai++) {
      if (lk->args[ai] >= c->lookup_prefix_len) { free(degs); return 5; }
    }
  }
  if (!check_zeros_no_stage2(c)) { free(degs); return 6; }
  uint32_t lookup_deg = derive_lookup_degree(degs, c);
  free(degs);
  uint32_t expected_max_deg = user_max_deg >= lookup_deg ? user_max_deg : lookup_deg;
  if (expected_max_deg != c->max_constraint_degree) return 7;
  if (!respects_blowup_budget(log_blowup, c)) return 7;
  return 0;
}

static void vk_digest_preimage(const SysCircuit *circuits, uint32_t num_circuits, ByteBuf *buf) {
  buf_init(buf, 1024);
  buf_push_u64le(buf, 3);
  buf_push_u8(buf, 2);
  buf_push_u64le(buf, num_circuits);
  for (uint32_t ci = 0; ci < num_circuits; ci++) {
    const SysCircuit *c = &circuits[ci];
    uint32_t *degs = (uint32_t *)calloc(c->num_nodes ? c->num_nodes : 1, sizeof(uint32_t));
    if (!degs) abort();
    (void)sweep_degrees(c, degs);
    uint32_t user_max_deg = 0;
    for (uint32_t zi = 0; zi < c->num_zeros; zi++) {
      uint32_t z = c->zeros[zi];
      if (z < c->num_nodes && degs[z] > user_max_deg) user_max_deg = degs[z];
    }
    free(degs);
    buf_push_u64le(buf, c->main_width);
    buf_push_u64le(buf, c->prep_width);
    buf_push_u64le(buf, c->prep_height);
    buf_push_u64le(buf, c->num_lookups);
    buf_push_u64le(buf, circuit_stage2_width(c));
    buf_push_u64le(buf, LOOKUP_NUM_PUBLICS);
    buf_push_u64le(buf, c->lookup_group_size);
    buf_push_u64le(buf, circuit_constraint_count(c));
    buf_push_u64le(buf, c->max_constraint_degree);
    buf_push_u64le(buf, c->lookup_prefix_len);
    buf_push_u32le(buf, user_max_deg);
    buf_push_u64le(buf, c->num_nodes);
    for (uint32_t ni = 0; ni < c->num_nodes; ni++) {
      const GraphNode *nd = &c->nodes[ni];
      switch (nd->kind) {
        case NODE_CONST:
          buf_push_u8(buf, 0);
          buf_push_u32le(buf, nd->a);
          buf_push_u32le(buf, nd->b);
          break;
        case NODE_VAR:
          buf_push_u8(buf, 1);
          buf_push_u8(buf, nd->src);
          buf_push_u8(buf, nd->off);
          buf_push_u32le(buf, nd->a);
          break;
        case NODE_PUBLIC:
          buf_push_u8(buf, 2);
          buf_push_u32le(buf, nd->a);
          break;
        case NODE_FIRST_ROW: buf_push_u8(buf, 3); break;
        case NODE_LAST_ROW: buf_push_u8(buf, 4); break;
        case NODE_TRANSITION: buf_push_u8(buf, 5); break;
        case NODE_ADD:
        case NODE_SUB:
        case NODE_MUL:
          buf_push_u8(buf, (uint8_t)(6 + (nd->kind - NODE_ADD)));
          buf_push_u32le(buf, nd->a);
          buf_push_u32le(buf, nd->b);
          break;
        case NODE_NEG:
          buf_push_u8(buf, 9);
          buf_push_u32le(buf, nd->a);
          break;
      }
    }
    buf_push_u64le(buf, c->num_zeros);
    for (uint32_t zi = 0; zi < c->num_zeros; zi++) buf_push_u32le(buf, c->zeros[zi]);
    buf_push_u64le(buf, c->num_lookups);
    for (uint32_t li = 0; li < c->num_lookups; li++) {
      const CompiledLookup *lk = &c->lookups[li];
      buf_push_u32le(buf, lk->multiplicity);
      buf_push_u64le(buf, lk->num_args);
      for (uint32_t ai = 0; ai < lk->num_args; ai++) buf_push_u32le(buf, lk->args[ai]);
    }
  }
}

static bool check_preprocessed_trailer(const StarkSystem *sys) {
  uint32_t ranked = 0;
  uint32_t max_prep_log = 0;
  for (uint32_t ci = 0; ci < sys->num_circuits; ci++) {
    const SysCircuit *c = &sys->circuits[ci];
    bool has_prep = c->prep_height > 0;
    int32_t idx = sys->prep_indices[ci];
    if (idx < 0) {
      if (has_prep) return false;
    } else {
      if (!has_prep || (uint32_t)idx != ranked) return false;
      ranked++;
      uint32_t lg = nat_log2(c->prep_height);
      if (lg > max_prep_log) max_prep_log = lg;
    }
  }
  if (sys->has_prep_commit && ranked != 0) {
    if (!is_pow2(sys->prep_cap_len)) return false;
    uint32_t max_lde = max_prep_log + sys->params.log_blowup;
    uint32_t shift = sys->params.cap_height < max_lde ? sys->params.cap_height : max_lde;
    if (shift >= 32) return false;
    return sys->prep_cap_len == (1U << shift);
  }
  return !sys->has_prep_commit && ranked == 0;
}

static bool validate_v6(const uint8_t *raw, size_t len, uint32_t *out_val) {
  StarkSystem sys;
  if (!decode_raw(raw, len, &sys)) {
    free_system(&sys);
    *out_val = 1;
    return false;
  }
  if (!check_security_floor(&sys.params)) {
    free_system(&sys);
    *out_val = 2;
    return false;
  }
  for (uint32_t ci = 0; ci < sys.num_circuits; ci++) {
    uint32_t rc = validate_circuit(sys.params.log_blowup, &sys.circuits[ci]);
    if (rc != 0) {
      free_system(&sys);
      *out_val = rc;
      return false;
    }
  }
  if (!check_preprocessed_trailer(&sys)) {
    free_system(&sys);
    *out_val = 8;
    return false;
  }
  ByteBuf pre;
  vk_digest_preimage(sys.circuits, sys.num_circuits, &pre);
  uint8_t exp_digest[32];
  b3_derive_key_bytes(VK_CTX_BYTES, sizeof(VK_CTX_BYTES), pre.data, pre.len, exp_digest);
  buf_free(&pre);
  if (memcmp(exp_digest, sys.vk_digest, 32) != 0) {
    free_system(&sys);
    *out_val = 9;
    return false;
  }
  free_system(&sys);
  uint8_t content[32];
  b3_hash_bytes(raw, len, content);
  *out_val = (uint32_t)content[0] | ((uint32_t)content[1] << 8) |
             ((uint32_t)content[2] << 16) | ((uint32_t)content[3] << 24);
  return true;
}

/* 6. Deterministic Synthetic Protocol v6 VK Stream */

static void encode_node(ByteBuf *b, const GraphNode *nd) {
  switch (nd->kind) {
    case NODE_CONST:
      if (nd->b == 0 && nd->a <= 0xFFFFU) {
        buf_push_u8(b, 0);
        buf_push_u16le(b, nd->a);
      } else {
        buf_push_u8(b, 1);
        buf_push_u32le(b, nd->a);
        buf_push_u32le(b, nd->b);
      }
      break;
    case NODE_PUBLIC:
      buf_push_u8(b, 2);
      buf_push_u8(b, (uint8_t)nd->a);
      break;
    case NODE_FIRST_ROW: buf_push_u8(b, 3); break;
    case NODE_LAST_ROW: buf_push_u8(b, 4); break;
    case NODE_TRANSITION: buf_push_u8(b, 5); break;
    case NODE_ADD:
    case NODE_SUB:
    case NODE_MUL:
      buf_push_u8(b, (uint8_t)(6 + (nd->kind - NODE_ADD)));
      buf_push_u16le(b, nd->a);
      buf_push_u16le(b, nd->b);
      break;
    case NODE_NEG:
      buf_push_u8(b, 9);
      buf_push_u16le(b, nd->a);
      break;
    case NODE_VAR:
      buf_push_u8(b, (uint8_t)(10 + nd->src * 2 + nd->off));
      buf_push_u16le(b, nd->a);
      break;
  }
}

static void mk_circuit(uint32_t seed, uint32_t ci, uint32_t tamper_kind, SysCircuit *c) {
  memset(c, 0, sizeof(*c));
  c->main_width = 8 + (seed + ci) % 4;
  bool has_prep = (ci == 0);
  c->prep_width = has_prep ? 4 : 0;
  c->prep_height = has_prep ? 64 : 0;
  c->max_constraint_degree = 3;
  c->lookup_group_size = 2;
  c->lookup_prefix_len = 18;

  uint32_t extra = 8 + (seed + ci) % 5;
  c->num_nodes = 23 + extra * 4;
  c->nodes = (GraphNode *)calloc(c->num_nodes, sizeof(GraphNode));
  c->num_zeros = extra;
  c->zeros = (uint32_t *)calloc(extra, sizeof(uint32_t));
  if (!c->nodes || !c->zeros) abort();

  uint32_t p = 0;
  c->nodes[p++] = (GraphNode){ NODE_CONST, 0, 0, (seed * 17U + ci * 3U + 1U) % 65000U, 0 };
  uint32_t big_lo = 0x10001U + ((seed * 97U + ci * 13U) % 60000U);
  uint32_t big_hi = 0x12345600U + ((seed + ci) % 200U);
  if (tamper_kind == 3 && ci == 0) { big_lo = 1U; big_hi = 0xFFFFFFFFU; }
  c->nodes[p++] = (GraphNode){ NODE_CONST, 0, 0, big_lo, big_hi };
  for (uint32_t col = 0; col < 4; col++)
    c->nodes[p++] = (GraphNode){ NODE_VAR, SRC_MAIN, 0, col, 0 };
  for (uint32_t col = 0; col < 4; col++)
    c->nodes[p++] = (GraphNode){ NODE_VAR, SRC_MAIN, 1, col, 0 };
  if (has_prep) {
    c->nodes[p++] = (GraphNode){ NODE_VAR, SRC_PREPROCESSED, 0, 0, 0 };
    c->nodes[p++] = (GraphNode){ NODE_VAR, SRC_PREPROCESSED, 0, 1, 0 };
  } else {
    c->nodes[p++] = (GraphNode){ NODE_VAR, SRC_MAIN, 0, 4, 0 };
    c->nodes[p++] = (GraphNode){ NODE_VAR, SRC_MAIN, 0, 5, 0 };
  }
  c->nodes[p++] = (GraphNode){ NODE_ADD, 0, 0, 2, 3 };
  c->nodes[p++] = (GraphNode){ NODE_SUB, 0, 0, 4, 0 };
  c->nodes[p++] = (GraphNode){ NODE_ADD, 0, 0, 5, 1 };
  c->nodes[p++] = (GraphNode){ NODE_NEG, 0, 0, 12, 0 };
  c->nodes[p++] = (GraphNode){ NODE_ADD, 0, 0, 13, 10 };
  c->nodes[p++] = (GraphNode){ NODE_SUB, 0, 0, 14, 11 };

  c->nodes[p++] = (GraphNode){ NODE_PUBLIC, 0, 0, (seed + ci) % 12U, 0 };
  c->nodes[p++] = (GraphNode){ NODE_FIRST_ROW, 0, 0, 0, 0 };
  c->nodes[p++] = (GraphNode){ NODE_LAST_ROW, 0, 0, 0, 0 };
  c->nodes[p++] = (GraphNode){ NODE_TRANSITION, 0, 0, 0, 0 };
  c->nodes[p++] = (GraphNode){ NODE_VAR, SRC_STAGE2, 0, 0, 0 };

  for (uint32_t k = 0; k < extra; k++) {
    uint32_t base = p;
    uint32_t lhs = 2 + (k % 4);
    uint32_t rhs = 6 + (k % 4);
    uint32_t sel = (k % 3 == 0) ? 19 : (k % 3 == 1) ? 20 : 21;
    uint32_t a = (tamper_kind == 2 && ci == 0 && k == 0) ? 22 : lhs;
    c->nodes[p++] = (GraphNode){ NODE_SUB, 0, 0, a, rhs };
    c->nodes[p++] = (GraphNode){ NODE_MUL, 0, 0, base, 12 + (k % 4) };
    c->nodes[p++] = (GraphNode){ NODE_MUL, 0, 0, base + 1, sel };
    c->nodes[p++] = (GraphNode){ NODE_SUB, 0, 0, base + 2, 18 };
    c->zeros[k] = base + 3;
  }

  c->num_lookups = 3;
  c->lookups = (CompiledLookup *)calloc(3, sizeof(CompiledLookup));
  if (!c->lookups) abort();
  static const uint32_t l_mult[3] = { 0, 1, 0 };
  static const uint32_t l_args[3][2] = { { 12, 13 }, { 14, 15 }, { 16, 17 } };
  for (int i = 0; i < 3; i++) {
    c->lookups[i].multiplicity = l_mult[i];
    c->lookups[i].num_args = 2;
    c->lookups[i].args = (uint32_t *)malloc(2 * sizeof(uint32_t));
    if (!c->lookups[i].args) abort();
    c->lookups[i].args[0] = l_args[i][0];
    c->lookups[i].args[1] = l_args[i][1];
  }
}

static void mk_synthetic_vk(uint32_t idx, ByteBuf *out) {
  uint32_t tamper_kind = (idx % 5 == 4) ? ((idx / 5) % 4) + 1 : 0;
  SysCircuit circuits[3];
  for (uint32_t ci = 0; ci < 3; ci++) mk_circuit(idx, ci, tamper_kind, &circuits[ci]);

  ByteBuf pre;
  vk_digest_preimage(circuits, 3, &pre);
  uint8_t vk_digest[32];
  b3_derive_key_bytes(VK_CTX_BYTES, sizeof(VK_CTX_BYTES), pre.data, pre.len, vk_digest);
  buf_free(&pre);
  if (tamper_kind == 1) vk_digest[0] ^= 0x80U;

  buf_init(out, 1024);
  buf_push_u16le(out, 6);
  buf_push_u16le(out, 3);
  buf_push_u16le(out, 1);
  buf_push_bytes(out, vk_digest, 32);
  buf_push_u16le(out, 2);
  buf_push_u16le(out, 0);
  buf_push_u16le(out, 0);
  buf_push_u16le(out, 1);
  buf_push_u16le(out, 64);
  buf_push_u16le(out, 16);
  buf_push_u16le(out, 16);
  buf_push_u16le(out, 3);
  for (uint32_t ci = 0; ci < 3; ci++) {
    const SysCircuit *c = &circuits[ci];
    buf_push_u16le(out, c->main_width);
    buf_push_u16le(out, c->prep_width);
    buf_push_u32le(out, c->prep_height);
    buf_push_u16le(out, c->max_constraint_degree);
    buf_push_u8(out, (uint8_t)c->lookup_group_size);
    buf_push_u16le(out, c->num_nodes);
    buf_push_u16le(out, c->lookup_prefix_len);
    for (uint32_t ni = 0; ni < c->num_nodes; ni++) encode_node(out, &c->nodes[ni]);
    buf_push_u16le(out, c->num_zeros);
    for (uint32_t zi = 0; zi < c->num_zeros; zi++) buf_push_u16le(out, c->zeros[zi]);
    buf_push_u16le(out, c->num_lookups);
    for (uint32_t li = 0; li < c->num_lookups; li++) {
      const CompiledLookup *lk = &c->lookups[li];
      buf_push_u16le(out, lk->multiplicity);
      buf_push_u16le(out, lk->num_args);
      for (uint32_t ai = 0; ai < lk->num_args; ai++) buf_push_u16le(out, lk->args[ai]);
    }
    free_circuit(&circuits[ci]);
  }
  uint8_t cap_root[32];
  b3_hash_bytes(vk_digest, 32, cap_root);
  buf_push_u8(out, 1);
  buf_push_u16le(out, 1);
  buf_push_bytes(out, cap_root, 32);
  buf_push_u16le(out, 0);
  buf_push_u16le(out, NO_PREP_INDEX);
  buf_push_u16le(out, NO_PREP_INDEX);
  if (tamper_kind == 4) buf_push_u8(out, 0);
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: stark_key_validate N\n");
    return 1;
  }
  char *end = NULL;
  unsigned long long n = strtoull(argv[1], &end, 10);
  if (*end != '\0' || end == argv[1]) {
    fprintf(stderr, "usage: stark_key_validate N\n");
    return 1;
  }
  uint64_t count = n == 0 ? 1 : (uint64_t)n;
  uint64_t valid_count = 0;
  uint64_t acc = 0;
  for (uint64_t idx = 0; idx < count; idx++) {
    ByteBuf raw;
    mk_synthetic_vk((uint32_t)idx, &raw);
    uint32_t val = 0;
    bool ok = validate_v6(raw.data, raw.len, &val);
    buf_free(&raw);
    if (ok) valid_count++;
    acc = (acc * 131ULL + (uint64_t)val) % 1000000007ULL;
  }
  uint64_t ans = valid_count * UINT64_C(1000000007) + acc;
  printf("%" PRIu64 "\n", ans);
  return 0;
}

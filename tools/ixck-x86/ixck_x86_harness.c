/*
 * Option-A C11 + pthread host harness for IxCC-x86 compiled IxCK (`ixck_x86.o`).
 *
 * Architecture:
 *   Phase A (serial, single env region):
 *     1. Allocate `env_region` via mmap(MAP_NORESERVE) and call `cx_init`.
 *     2. Call `cx_ixck_x86_env_empty.placed` to obtain root `env_word`.
 *     3. Stream one or more bounded `IXK1` chunks (each <= 16 MiB raw, boxed into
 *        an immortal `Array UInt32` cell outside the region so single-cell size
 *        stays <= 32 MiB — 16x below the 512 MiB RC cell cap) into
 *        `cx_ixck_x86_env_add_batch.placed`.
 *     4. Walk all reachable heap cells from `env_word` inside `env_region` and
 *        immortalize each cell's RC field (`rc := INT32_MIN = 0x80000000`), then
 *        hardware-seal `env_region` via `mprotect(env_region, env_size, PROT_READ)`.
 *        Any accidental RC write by any worker immediately faults with SIGSEGV.
 *
 *   Phase B (W pthread workers, per-worker private regions):
 *     1. Each worker maps its own private `worker_region` (MAP_NORESERVE) and
 *        calls `cx_init` once.
 *     2. Workers dynamically claim `IXK1` check chunks (via atomic cursor) and
 *        call `cx_ixck_x86_check_batch.placed(worker_region, env_word, chunk_arr,
 *        byte_len_tagged, fuel_tagged)`.
 *     3. Measures wall-clock seconds, summed `CLOCK_THREAD_CPUTIME_ID` CPU-seconds
 *        across all workers, `getrusage(RUSAGE_SELF)` CPU-seconds and peak RSS,
 *        and per-declaration throughput / CPU-ms per checked decl.
 *
 * Build:
 *   cc -O3 -Wall -Wextra -Werror -pthread tools/ixck-x86/ixck_x86_harness.c ixck_x86.o -o ixck_x86_driver
 *
 * Usage:
 *   ./ixck_x86_driver --selftest <caseId>
 *   ./ixck_x86_driver --bench-selftest <reps> [-t <workers>]
 *   ./ixck_x86_driver --verify-mprotect [-t <workers>] [--reps <R>]
 *   ./ixck_x86_driver --env <file.ixk1|file.ixkc> [--check <file.ixk1|file.ixkc>]
 *                     [-t <workers>] [--reps <R>] [--fuel <F>]
 */

#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <time.h>

typedef struct {
  uint64_t status;
  uint64_t value;
} cx_result;

extern cx_result cx_init(void *region, uint64_t size, uint64_t stack_budget);
extern cx_result cx_drop(void *region, uint64_t word);

#ifdef IXCC_NAT_CELLS
extern cx_result cx_env_empty_placed(void *region, uint64_t cap_tagged)
    __asm__("cx_ixck_x86_env_empty.placed");
extern cx_result cx_env_add_batch_placed(void *region, uint64_t env_word,
                                         uint64_t words_arr, uint64_t byte_len_tagged)
    __asm__("cx_ixck_x86_env_add_batch.placed");
extern cx_result cx_check_batch_placed(void *region, uint64_t env_word,
                                       uint64_t words_arr, uint64_t byte_len_tagged,
                                       uint64_t fuel_tagged)
    __asm__("cx_ixck_x86_check_batch.placed");
extern cx_result cx_selftest_placed(void *region, uint64_t case_tagged)
    __asm__("cx_ixck_x86_selftest.placed");
#else
extern cx_result cx_env_empty_placed(void *region, uint64_t cap_tagged)
    __asm__("cx_ixck_x86_env_empty");
extern cx_result cx_env_add_batch_placed(void *region, uint64_t env_word,
                                         uint64_t words_arr, uint64_t byte_len_tagged)
    __asm__("cx_ixck_x86_env_add_batch");
extern cx_result cx_check_batch_placed(void *region, uint64_t env_word,
                                       uint64_t words_arr, uint64_t byte_len_tagged,
                                       uint64_t fuel_tagged)
    __asm__("cx_ixck_x86_check_batch");
extern cx_result cx_selftest_placed(void *region, uint64_t case_tagged)
    __asm__("cx_ixck_x86_selftest");
#endif

/* Context block offsets matching IxCC/Rt/Layout.lean (ctx = region + 64). */
#define CX_BUDGET_OFFSET (64 - 48)
#define CX_BUMP_OFFSET   (64 - 40)

/* Immortal RC Array headers matching `IxCC.Rt.Rc.Array.Kind.staticHeader`:
 *   boxed:       scan=0xFF, cls=0, tag=0x7F01, rc=INT32_MIN -> 0x800000007F0100FF
 *   packed .w32: scan=0x00, cls=0, tag=0x7F04, rc=INT32_MIN -> 0x800000007F040000
 */
#define IXCC_HDR_IMMORTAL_BOXED_ARR  0x800000007F0100FFULL
#define IXCC_HDR_IMMORTAL_U32_ARR    0x800000007F040000ULL
#define IXCC_RC_IMMORTAL_MASK        0x8000000000000000ULL

/* Wire format magics. */
#define IXK1_MAGIC 0x314B5849u /* "IXK1" */
#define IXKR_MAGIC 0x524B5849u /* "IXKR" (compact Phase-B cid-list chunk) */
#define IXKC_MAGIC 0x434B5849u /* "IXKC" (multi-chunk container) */

/* Safety cap: 64 MiB raw = 128 MiB boxed Array UInt32 cell (< 512 MiB IxCC cell cap). */
#define MAX_CHUNK_RAW_BYTES (64ULL << 20)

static inline uint64_t tag_nat(uint64_t n) {
  return (n << 1) | 1ULL;
}

#ifdef IXCC_NAT_CELLS
#define ARG_NAT(n) tag_nat(n)
#else
#define ARG_NAT(n) ((uint64_t)(n))
#endif

static uint64_t untag_nat_or_die(uint64_t w, const char *ctx) {
  if (w & 1ULL) {
    return w >> 1;
  }
  if (w == 0) {
    fprintf(stderr, "%s: expected immediate or BigNat cell, got NULL word\n", ctx);
    exit(4);
  }
  /* BigNat 1-limb cell (scan = 0, tag = 0x7F03, nlimbs = 1): check conservatively. */
  const uint64_t *cell = (const uint64_t *)(uintptr_t)w;
  uint64_t scan = cell[0] & 0xFFULL;
  uint64_t tag = (cell[0] >> 16) & 0xFFFFULL;
  uint64_t nlimbs = cell[1];
  if (scan == 0 && tag == 0x7F03ULL && nlimbs == 1) {
    return cell[3];
  }
  fprintf(stderr, "%s: expected immediate Nat, got word %#" PRIx64 " (scan=%" PRIu64 ", tag=%#" PRIx64 ", nlimbs=%" PRIu64 ")\n",
          ctx, w, scan, tag, nlimbs);
  exit(4);
}

static const char *status_name(uint64_t st) {
  static const char *names[] = {"ok", "heap exhausted", "stack exhausted", "natOverflow", "trap"};
  return st < 5 ? names[st] : "unknown";
}

static double now_mono_sec(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static double now_thread_cpu_sec(void) {
  struct timespec ts;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static uint64_t query_stack_budget(void) {
  struct rlimit lim;
  uint64_t budget = 4ULL << 30;
  if (getrlimit(RLIMIT_STACK, &lim) == 0 && lim.rlim_cur != RLIM_INFINITY) {
    uint64_t soft = (uint64_t)lim.rlim_cur;
    if (soft < (2ULL << 20)) {
      fprintf(stderr, "stack soft limit %" PRIu64 " < 2 MiB\n", soft);
      exit(2);
    }
    if (soft - (1ULL << 20) < budget) {
      budget = soft - (1ULL << 20);
    }
  }
  return budget;
}

static uint8_t *alloc_and_init_region(uint64_t size_bytes, uint64_t stack_budget) {
  uint8_t *region = mmap(NULL, size_bytes, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (region == MAP_FAILED) {
    perror("mmap region");
    exit(2);
  }
#ifdef MADV_HUGEPAGE
  (void)madvise(region, size_bytes, MADV_HUGEPAGE);
#endif
  memcpy(region + CX_BUDGET_OFFSET, &stack_budget, 8);
  cx_result r = cx_init(region, size_bytes, stack_budget);
  if (r.status != 0) {
    fprintf(stderr, "cx_init failed: status=%" PRIu64 " (%s)\n", r.status, status_name(r.status));
    exit(10 + (int)r.status);
  }
  return region;
}

static uint64_t read_region_bump(const uint8_t *region) {
  uint64_t bump = 0;
  memcpy(&bump, region + CX_BUMP_OFFSET, 8);
  return bump;
}

/*
 * Graph-walk immortalizer over live cells reachable from `root` inside `[lo, hi)`.
 * Sets `rc := INT32_MIN` (`0x80000000`) on every reachable heap cell so IxCC's
 * `inc`, `dec`, `Gen.decArr`, and `isUnique` treat the entire graph as read-only.
 */
static size_t ixcc_mark_immortal(uint64_t root, uint8_t *lo, uint8_t *hi) {
  if ((root & 1ULL) != 0 || root == 0) {
    return 0;
  }
  size_t cap = 65536;
  size_t sp = 0;
  uint64_t *stack = malloc(cap * sizeof(uint64_t));
  if (!stack) {
    perror("malloc immortalizer worklist");
    exit(2);
  }
  stack[sp++] = root;
  size_t marked = 0;

  while (sp > 0) {
    uint64_t w = stack[--sp];
    if ((w & 1ULL) != 0 || w == 0) continue;
    uint8_t *p = (uint8_t *)(uintptr_t)w;
    if (p < lo || p >= hi) continue;

    uint64_t *cell = (uint64_t *)(uintptr_t)w;
    uint64_t h = cell[0];
    if ((h & IXCC_RC_IMMORTAL_MASK) != 0) continue; /* already immortalized */

    cell[0] = (h & 0x00000000FFFFFFFFULL) | IXCC_RC_IMMORTAL_MASK;
    marked++;

    uint64_t scan = h & 0xFFULL;
    uint64_t count = 0;
    const uint64_t *children = NULL;
    if (scan == 0) {
      continue; /* leaf / packed array / BigNat limb cell */
    } else if (scan == 0xFFULL) {
      count = cell[1];
      children = cell + 3;
    } else {
      count = scan;
      children = cell + 1;
    }

    for (uint64_t i = 0; i < count; i++) {
      uint64_t child = children[i];
      if ((child & 1ULL) == 0 && child != 0) {
        if (sp == cap) {
          size_t new_cap = cap * 2;
          uint64_t *next = realloc(stack, new_cap * sizeof(uint64_t));
          if (!next) {
            perror("realloc immortalizer worklist");
            free(stack);
            exit(2);
          }
          stack = next;
          cap = new_cap;
        }
        stack[sp++] = child;
      }
    }
  }

  free(stack);
  return marked;
}

/*
 * Immortal boxed `Array UInt32` chunk buffer allocated outside the IxCC region.
 * Layout matches `IxCC.Rt.Rc.Array.Layout` (`scan=0xFF, tag=0x7F01, rc=INT32_MIN`).
 */
typedef struct {
  uint64_t *cell;
  size_t    byte_len;
  uint32_t  decl_count;
  uint64_t *ixkr_cell;
  size_t    ixkr_byte_len;
} ixk_chunk;

typedef struct {
  ixk_chunk *items;
  size_t     count;
  uint64_t   total_bytes;
  uint64_t   total_decls;
} ixk_chunk_list;

static uint32_t load_le32(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
         ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint16_t load_le16(const uint8_t *p) {
  return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}

static uint64_t *alloc_immortal_u32_cell(const uint8_t *raw, size_t byte_len, int packed_w32) {
  size_t n_words = (byte_len + 3) / 4;
  uint64_t *cell = NULL;
  if (packed_w32) {
    size_t payload_bytes = n_words * sizeof(uint32_t);
    size_t total_bytes = (3 * sizeof(uint64_t) + payload_bytes + 63) & ~63ULL;
    cell = aligned_alloc(64, total_bytes);
    if (!cell) { perror("aligned_alloc packed chunk cell"); exit(2); }
    cell[0] = IXCC_HDR_IMMORTAL_U32_ARR;
    cell[1] = (uint64_t)n_words;
    cell[2] = (uint64_t)n_words;
    uint32_t *dst = (uint32_t *)(cell + 3);
    if (n_words > 0) {
      dst[n_words - 1] = 0;
      memcpy(dst, raw, byte_len);
    }
  } else {
    size_t total_bytes = ((3 + n_words) * sizeof(uint64_t) + 63) & ~63ULL;
    cell = aligned_alloc(64, total_bytes);
    if (!cell) { perror("aligned_alloc boxed chunk cell"); exit(2); }
    cell[0] = IXCC_HDR_IMMORTAL_BOXED_ARR;
    cell[1] = (uint64_t)n_words;
    cell[2] = (uint64_t)n_words;
    for (size_t i = 0; i < n_words; i++) {
      size_t off = i * 4;
      uint32_t w = 0;
      if (off + 0 < byte_len) w |= (uint32_t)raw[off + 0];
      if (off + 1 < byte_len) w |= (uint32_t)raw[off + 1] << 8;
      if (off + 2 < byte_len) w |= (uint32_t)raw[off + 2] << 16;
      if (off + 3 < byte_len) w |= (uint32_t)raw[off + 3] << 24;
      cell[3 + i] = ((uint64_t)w << 1) | 1ULL;
    }
  }
  return cell;
}

/* Scan an IXK1 chunk once during file load to extract its exact declaration CIDs into a
 * compact IXKR ("IXKR", count, cid[0..count-1]) buffer so Phase B checks env.consts directly. */
static uint64_t *build_ixkr_from_ixk1(const uint8_t *raw, size_t len, int packed_w32,
                                      size_t *out_bytes) {
  if (len < 8u || load_le32(raw) != IXK1_MAGIC) return NULL;
  uint32_t ndecls = load_le32(raw + 4);
  if ((size_t)ndecls > (len - 8u) / 31u) return NULL;
  /* Since `ndecls <= (len - 8) / 31`, `(2 + ndecls) * 4 <= len <= SIZE_MAX`. */
  size_t ixkr_len = (2u + (size_t)ndecls) * 4u;
  uint8_t *buf = malloc(ixkr_len);
  if (!buf) { perror("malloc ixkr"); exit(2); }
  uint32_t hdr[2] = { IXKR_MAGIC, ndecls };
  memcpy(buf, hdr, 8);
  size_t p = 8;
  for (uint32_t d = 0; d < ndecls; d++) {
    if (31u > len - p) { free(buf); return NULL; }
    uint32_t cid = load_le32(raw + p + 1);
    memcpy(buf + 8 + (size_t)d * 4, &cid, 4);
    uint8_t flags = raw[p + 26];
    uint32_t lvl_cnt = load_le32(raw + p + 27);
    p += 31;
    if ((size_t)lvl_cnt > (len - p) / 9u) { free(buf); return NULL; }
    p += (size_t)lvl_cnt * 9u;
    if (4u > len - p) { free(buf); return NULL; }
    uint32_t expr_cnt = load_le32(raw + p);
    p += 4;
    for (uint32_t e = 0; e < expr_cnt; e++) {
      if (p >= len) { free(buf); return NULL; }
      uint8_t tag = raw[p++];
      if (tag == 0 || tag == 2) {
        if (4u > len - p) { free(buf); return NULL; }
        p += 4u;
      } else if (tag == 3) {
        if (5u > len - p) { free(buf); return NULL; }
        uint8_t nus = raw[p + 4];
        p += 5u;
        if ((size_t)nus > (len - p) / 4u) { free(buf); return NULL; }
        p += (size_t)nus * 4u;
      } else if (tag == 4) {
        if (8u > len - p) { free(buf); return NULL; }
        p += 8u;
      } else if (tag == 5 || tag == 6) {
        if (10u > len - p) { free(buf); return NULL; }
        p += 10u;
      } else if (tag == 7 || tag == 10) {
        if (12u > len - p) { free(buf); return NULL; }
        p += 12u;
      } else if (tag == 8) {
        if (2u > len - p) { free(buf); return NULL; }
        uint16_t k = load_le16(raw + p);
        p += 2u;
        if ((size_t)k > (len - p) / 4u) { free(buf); return NULL; }
        p += (size_t)k * 4u;
      } else if (tag == 9) {
        if (4u > len - p) { free(buf); return NULL; }
        uint32_t sl = load_le32(raw + p);
        p += 4u;
        if ((size_t)sl > len - p) { free(buf); return NULL; }
        p += (size_t)sl;
      } else { free(buf); return NULL; }
    }
    if (12u > len - p) { free(buf); return NULL; }
    uint32_t rule_cnt = load_le32(raw + p + 8);
    p += 12u;
    if ((size_t)rule_cnt > (len - p) / 17u) { free(buf); return NULL; }
    p += (size_t)rule_cnt * 17u;
    if (flags & 2u) {
      if (20u > len - p) { free(buf); return NULL; }
      uint32_t nf = load_le32(raw + p + 12);
      p += 20u;
      if ((size_t)nf > (len - p) / 4u) { free(buf); return NULL; }
      p += (size_t)nf * 4u;
    }
    if (flags & 16u) {
      if (8u > len - p) { free(buf); return NULL; }
      p += 8u;
    }
  }
  uint64_t *cell = alloc_immortal_u32_cell(buf, ixkr_len, packed_w32);
  free(buf);
  *out_bytes = ixkr_len;
  return cell;
}

static ixk_chunk make_immortal_chunk(const uint8_t *raw, size_t byte_len, int packed_w32) {
  if (byte_len < 8 || byte_len > MAX_CHUNK_RAW_BYTES) {
    fprintf(stderr, "invalid IXK1 chunk byte_len=%zu (must be 8..%" PRIu64 ")\n",
            byte_len, (uint64_t)MAX_CHUNK_RAW_BYTES);
    exit(2);
  }
  uint32_t magic = load_le32(raw);
  if (magic != IXK1_MAGIC) {
    fprintf(stderr, "bad IXK1 chunk magic: %#010x (expected %#010x)\n", magic, IXK1_MAGIC);
    exit(2);
  }
  uint32_t decl_count = load_le32(raw + 4);
  uint64_t *cell = alloc_immortal_u32_cell(raw, byte_len, packed_w32);
  size_t ixkr_len = 0;
  uint64_t *ixkr_cell = build_ixkr_from_ixk1(raw, byte_len, packed_w32, &ixkr_len);
  ixk_chunk out = { cell, byte_len, decl_count, ixkr_cell, ixkr_len };
  return out;
}

static void read_exact_fp(FILE *fp, uint8_t *dst, size_t n, const char *path) {
  size_t got = fread(dst, 1, n, fp);
  if (got != n) {
    fprintf(stderr, "%s: unexpected EOF (wanted %zu, got %zu)\n", path, n, got);
    exit(2);
  }
}

/* Stream an `.ixk1` or `.ixkc` file chunk-by-chunk from disk (never holds whole file buffer). */
static ixk_chunk_list load_ixk_file(const char *path, int packed_w32) {
  FILE *fp = fopen(path, "rb");
  if (!fp) {
    fprintf(stderr, "cannot open %s: %s\n", path, strerror(errno));
    exit(2);
  }
  uint8_t hdr[8];
  read_exact_fp(fp, hdr, 8, path);
  uint32_t magic = load_le32(hdr);
  ixk_chunk_list list = { NULL, 0, 0, 0 };

  if (magic == IXK1_MAGIC) {
    if (fseek(fp, 0, SEEK_END) != 0) {
      perror("fseek");
      exit(2);
    }
    long fsz = ftell(fp);
    if (fsz < 8) {
      fprintf(stderr, "%s: file too small (%ld bytes)\n", path, fsz);
      exit(2);
    }
    rewind(fp);
    uint8_t *buf = malloc((size_t)fsz);
    if (!buf) {
      perror("malloc ixk1 buffer");
      exit(2);
    }
    read_exact_fp(fp, buf, (size_t)fsz, path);
    list.count = 1;
    list.items = calloc(1, sizeof(ixk_chunk));
    if (!list.items) { perror("calloc"); exit(2); }
    list.items[0] = make_immortal_chunk(buf, (size_t)fsz, packed_w32);
    list.total_bytes = (uint64_t)fsz;
    list.total_decls = list.items[0].decl_count;
    free(buf);
  } else if (magic == IXKC_MAGIC) {
    struct stat st;
    if (fstat(fileno(fp), &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 8 ||
        (uint64_t)st.st_size > (uint64_t)SIZE_MAX) {
      fprintf(stderr, "%s: invalid IXKC file\n", path);
      fclose(fp);
      exit(2);
    }
    uint64_t rem = (uint64_t)st.st_size - 8u;
    uint32_t n_chunks = load_le32(hdr + 4);
    if ((uint64_t)n_chunks > rem / 12u) {
      fprintf(stderr, "%s: IXKC header n_chunks=%u exceeds remaining %" PRIu64 " bytes\n",
              path, n_chunks, rem);
      fclose(fp);
      exit(2);
    }
    list.count = (size_t)n_chunks;
    list.items = calloc(n_chunks ? (size_t)n_chunks : 1u, sizeof(ixk_chunk));
    if (!list.items) { perror("calloc chunk items"); exit(2); }
    size_t cap = 4ULL << 20;
    uint8_t *scratch = malloc(cap);
    if (!scratch) { perror("malloc chunk scratch"); exit(2); }
    for (uint32_t i = 0; i < n_chunks; i++) {
      uint8_t lb[4];
      read_exact_fp(fp, lb, 4, path);
      uint32_t clen = load_le32(lb);
      if (clen < 8 || clen > MAX_CHUNK_RAW_BYTES) {
        fprintf(stderr, "%s: chunk %u bad length %u\n", path, i, clen);
        exit(2);
      }
      if (clen > cap) {
        while (cap < clen) cap *= 2;
        uint8_t *next = realloc(scratch, cap);
        if (!next) { perror("realloc chunk scratch"); exit(2); }
        scratch = next;
      }
      read_exact_fp(fp, scratch, clen, path);
      list.items[i] = make_immortal_chunk(scratch, clen, packed_w32);
      list.total_bytes += clen;
      list.total_decls += list.items[i].decl_count;
    }
    free(scratch);
  } else {
    fprintf(stderr, "%s: unknown magic %#010x (expected IXK1 or IXKC)\n", path, magic);
    exit(2);
  }
  fclose(fp);
  return list;
}

static void free_chunk_list(ixk_chunk_list *list) {
  for (size_t i = 0; i < list->count; i++) {
    free(list->items[i].cell);
    free(list->items[i].ixkr_cell);
  }
  free(list->items);
  list->items = NULL;
  list->count = 0;
}

/* Coalesce groups of `group_sz` consecutive IXKR chunks into larger warm batches so
 * each worker retains warm `whnfC`/`inferC`/`defeqC` caches across adjacent declarations. */
static ixk_chunk_list coalesce_ixkr_chunks(const ixk_chunk_list *src, size_t group_sz,
                                           int packed_w32) {
  ixk_chunk_list dst = { NULL, 0, 0, src->total_decls };
  size_t out_n = (src->count + group_sz - 1) / group_sz;
  dst.items = calloc(out_n ? out_n : 1, sizeof(ixk_chunk));
  if (!dst.items) { perror("calloc coalesce ixkr"); exit(2); }
  dst.count = out_n;
  for (size_t g = 0; g < out_n; g++) {
    size_t lo = g * group_sz;
    size_t hi = lo + group_sz;
    if (hi > src->count) hi = src->count;
    uint32_t sum_decls = 0;
    for (size_t i = lo; i < hi; i++) sum_decls += src->items[i].decl_count;
    size_t ixkr_len = (2 + (size_t)sum_decls) * 4;
    uint8_t *buf = malloc(ixkr_len);
    if (!buf) { perror("malloc coalesced ixkr"); exit(2); }
    uint32_t hdr[2] = { IXKR_MAGIC, sum_decls };
    memcpy(buf, hdr, 8);
    size_t pos = 8;
    for (size_t i = lo; i < hi; i++) {
      const ixk_chunk *ch = &src->items[i];
      if (!ch->ixkr_cell) {
        fprintf(stderr, "coalesce_ixkr_chunks: missing ixkr_cell on chunk %zu\n", i);
        exit(2);
      }
      if (packed_w32) {
        const uint32_t *w = (const uint32_t *)(ch->ixkr_cell + 3);
        memcpy(buf + pos, w + 2, (size_t)ch->decl_count * 4);
        pos += (size_t)ch->decl_count * 4;
      } else {
        for (uint32_t d = 0; d < ch->decl_count; d++) {
          uint32_t cid = (uint32_t)(ch->ixkr_cell[3 + 2 + d] >> 1);
          memcpy(buf + pos, &cid, 4);
          pos += 4;
        }
      }
    }
    dst.items[g].cell = NULL;
    dst.items[g].byte_len = ixkr_len;
    dst.items[g].decl_count = sum_decls;
    dst.items[g].ixkr_cell = alloc_immortal_u32_cell(buf, ixkr_len, packed_w32);
    dst.items[g].ixkr_byte_len = ixkr_len;
    dst.total_bytes += ixkr_len;
    free(buf);
  }
  return dst;
}

/* Build an in-memory IXK1 chunk encoding `polyId.{u}` for `--verify-mprotect`. */
static ixk_chunk make_builtin_polyid_chunk(int valid, int packed_w32) {
  uint8_t buf[256];
  size_t p = 0;
#define PUT8(v)  do { buf[p++] = (uint8_t)(v); } while (0)
#define PUT16(v) do { uint32_t _x = (uint32_t)(v); PUT8(_x & 0xFF); PUT8((_x >> 8) & 0xFF); } while (0)
#define PUT32(v) do { uint32_t _x = (uint32_t)(v); PUT8(_x & 0xFF); PUT8((_x >> 8) & 0xFF); \
                      PUT8((_x >> 16) & 0xFF); PUT8((_x >> 24) & 0xFF); } while (0)
  PUT32(IXK1_MAGIC);
  PUT32(1);          /* numDecls = 1 */
  PUT8(2);           /* ckindDefn */
  PUT32(64);         /* cidFirstUser */
  PUT32(1);          /* numLvls = 1 */
  PUT8(2);           /* hintRegular */
  PUT32(1);          /* hintHeight = 1 */
  PUT32(0); PUT32(0); PUT32(0);
  PUT8(0);           /* flags */
  PUT32(2);          /* lvlCount = 2 */
  PUT8(4); PUT32(0); PUT32(0); /* [0] = param 0 */
  PUT8(1); PUT32(0); PUT32(0); /* [1] = succ [0] */
  PUT32(7);          /* exprCount = 7 */
  PUT8(2); PUT32(1);                     /* [0] = Sort (u+1) */
  PUT8(0); PUT32(0);                     /* [1] = bvar 0 */
  PUT8(0); PUT32(1);                     /* [2] = bvar 1 */
  PUT8(6); PUT32(1); PUT32(2); PUT16(0); /* [3] = forallE [1] [2] */
  PUT8(6); PUT32(0); PUT32(3); PUT16(0); /* [4] = forallE [0] [3] */
  PUT8(5); PUT32(1); PUT32(valid ? 1 : 2); PUT16(0); /* [5] = lam [1] (valid ? [1] : [2]) */
  PUT8(5); PUT32(0); PUT32(5); PUT16(0); /* [6] = lam [0] [5] */
  PUT32(4);          /* typeIdx = 4 */
  PUT32(6);          /* valIdx = 6 */
  PUT32(0);          /* ruleCount = 0 */
#undef PUT8
#undef PUT16
#undef PUT32
  return make_immortal_chunk(buf, p, packed_w32);
}

/* Phase-B pthread worker pool. */
typedef struct {
  uint64_t              env_word;
  const ixk_chunk_list *chunks;
  double               *chunk_cpu_sec;
  uint64_t              total_tasks;
  uint64_t              fuel;
  uint64_t              worker_region_bytes;
  uint64_t              stack_budget;
  uint64_t              next_task;
  uint64_t              done_tasks;
  double                phase_b_t0;
  int                   use_ixkr;
  int                   any_error;
} pool_shared;

typedef struct {
  int          tid;
  pool_shared *shared;
  uint64_t     checked_decls;
  uint64_t     tasks_done;
  double       cpu_sec;
  uint64_t     bump_bytes;
} worker_arg;

static void *phase_b_worker(void *raw_arg) {
  worker_arg *wa = (worker_arg *)raw_arg;
  pool_shared *sh = wa->shared;
  uint8_t *region = alloc_and_init_region(sh->worker_region_bytes, sh->stack_budget);
  uint64_t bump0 = read_region_bump(region);
  uint64_t fuel_t = ARG_NAT(sh->fuel);

  double c0 = now_thread_cpu_sec();
  size_t n_chunks = sh->chunks->count;
  while (1) {
    uint64_t idx = __atomic_fetch_add(&sh->next_task, 1ULL, __ATOMIC_RELAXED);
    if (idx >= sh->total_tasks) break;
    size_t cidx = (size_t)(idx % n_chunks);
    const ixk_chunk *ch = &sh->chunks->items[cidx];
    uint64_t *use_cell = (sh->use_ixkr && ch->ixkr_cell) ? ch->ixkr_cell : ch->cell;
    size_t use_len = (sh->use_ixkr && ch->ixkr_cell) ? ch->ixkr_byte_len : ch->byte_len;
    double tc0 = sh->chunk_cpu_sec ? now_thread_cpu_sec() : 0.0;
    cx_result r = cx_check_batch_placed(region, sh->env_word,
                                        (uint64_t)(uintptr_t)use_cell,
                                        ARG_NAT(use_len), fuel_t);
    if (sh->chunk_cpu_sec && idx < n_chunks) {
      sh->chunk_cpu_sec[cidx] = now_thread_cpu_sec() - tc0;
    }
    if (r.status != 0) {
      fprintf(stderr, "[worker %d] cx_check_batch failed: status=%" PRIu64 " (%s)\n",
              wa->tid, r.status, status_name(r.status));
      __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
      break;
    }
    uint64_t ok_cnt = untag_nat_or_die(r.value, "cx_check_batch");
    if (ok_cnt != ch->decl_count) {
      fprintf(stderr, "[worker %d] chunk %zu rejected: accepted %" PRIu64 " / %u\n",
              wa->tid, (size_t)(idx % n_chunks), ok_cnt, ch->decl_count);
      __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
      break;
    }
    wa->checked_decls += ok_cnt;
    wa->tasks_done++;
    uint64_t done = __atomic_add_fetch(&sh->done_tasks, 1ULL, __ATOMIC_RELAXED);
    if (sh->total_tasks >= 200 && (done % 200 == 0 || done == sh->total_tasks)) {
      fprintf(stderr, "  [phase_b] chunks %" PRIu64 "/%" PRIu64 " s=%.2f\n",
              done, sh->total_tasks, now_mono_sec() - sh->phase_b_t0);
    }
  }
  double c1 = now_thread_cpu_sec();
  wa->cpu_sec = c1 - c0;
  wa->bump_bytes = read_region_bump(region) - bump0;
  munmap(region, sh->worker_region_bytes);
  return NULL;
}

/* Self-test threaded benchmark worker. */
typedef struct {
  int      tid;
  uint64_t reps;
  uint64_t region_bytes;
  uint64_t stack_budget;
  uint64_t accepted;
  double   cpu_sec;
  int      error;
} selftest_worker_arg;

static void *selftest_bench_worker(void *raw_arg) {
  selftest_worker_arg *wa = (selftest_worker_arg *)raw_arg;
  uint8_t *region = alloc_and_init_region(wa->region_bytes, wa->stack_budget);
  double c0 = now_thread_cpu_sec();
  cx_result r = cx_selftest_placed(region, ARG_NAT(100ULL + wa->reps));
  double c1 = now_thread_cpu_sec();
  if (r.status != 0) {
    fprintf(stderr, "[selftest worker %d] status=%" PRIu64 " (%s)\n",
            wa->tid, r.status, status_name(r.status));
    wa->error = 1;
  } else {
    wa->accepted = untag_nat_or_die(r.value, "cx_selftest");
  }
  wa->cpu_sec = c1 - c0;
  munmap(region, wa->region_bytes);
  return NULL;
}

/* Per-case repeated pthread benchmark worker (exercises polyId/false/dag30/ixk1Wire with RC reuse). */
typedef struct {
  int      tid;
  uint64_t case_id;
  uint64_t reps;
  uint64_t region_bytes;
  uint64_t stack_budget;
  uint64_t accepted;
  double   cpu_sec;
  uint64_t bump_bytes;
  int      error;
} case_worker_arg;

static void *case_bench_worker(void *raw_arg) {
  case_worker_arg *wa = (case_worker_arg *)raw_arg;
  uint8_t *region = alloc_and_init_region(wa->region_bytes, wa->stack_budget);
  /* Warm up one call so steady-state RC reuse bump is measured cleanly. */
  cx_result rw = cx_selftest_placed(region, ARG_NAT(wa->case_id));
  if (rw.status != 0) {
    fprintf(stderr, "[case worker %d] warmup status=%" PRIu64 " (%s)\n",
            wa->tid, rw.status, status_name(rw.status));
    wa->error = 1;
    munmap(region, wa->region_bytes);
    return NULL;
  }
  uint64_t b0 = read_region_bump(region);
  double c0 = now_thread_cpu_sec();
  uint64_t ok = 0;
  for (uint64_t i = 0; i < wa->reps; i++) {
    cx_result r = cx_selftest_placed(region, ARG_NAT(wa->case_id));
    if (r.status != 0) {
      fprintf(stderr, "[case worker %d] iter %" PRIu64 " status=%" PRIu64 " (%s)\n",
              wa->tid, i, r.status, status_name(r.status));
      wa->error = 1;
      break;
    }
    ok += untag_nat_or_die(r.value, "cx_selftest_case");
  }
  double c1 = now_thread_cpu_sec();
  uint64_t b1 = read_region_bump(region);
  wa->accepted = ok;
  wa->cpu_sec = c1 - c0;
  wa->bump_bytes = b1 - b0;
  munmap(region, wa->region_bytes);
  return NULL;
}

static void print_usage(const char *prog) {
  fprintf(stderr,
          "usage:\n"
          "  %s --selftest <caseId>\n"
          "  %s --bench-cases [-t <workers>]\n"
          "  %s --bench-selftest <reps_per_worker> [-t <workers>]\n"
          "  %s --verify-mprotect [-t <workers>] [--reps <R>] [--packed-w32]\n"
          "  %s --env <file.ixk1|ixkc> [--check <file.ixk1|ixkc>] [-t <workers>] [--reps <R>]\n"
          "     [--fuel <F>] [--max-chunks <C>] [--ixkr-batch <N>] [--decode-phase-b]\n"
          "     [--env-region-gib <G>] [--worker-region-gib <G>] [--packed-w32|--boxed-w32]\n",
          prog, prog, prog, prog, prog);
}

int main(int argc, char **argv) {
  const char *env_path = NULL;
  const char *check_path = NULL;
  int mode_selftest = 0;
  int mode_bench_cases = 0;
  int mode_bench_selftest = 0;
  int mode_verify_mprotect = 0;
  int packed_w32 =
#ifdef IXCC_PACKED_W32
      1;
#else
      0;
#endif
  int decode_phase_b = 0;
  uint64_t ixkr_batch = 1;
  uint64_t selftest_arg = 0;
  int workers = 1;
  uint64_t reps = 1;
  uint64_t fuel = 100000;
  uint64_t max_chunks = 0;
  uint64_t env_region_gib = 32;
  uint64_t worker_region_gib = 8;

  const char *env_gib = getenv("IXCK_X86_REGION_GIB");
  if (env_gib && *env_gib) {
    env_region_gib = strtoull(env_gib, NULL, 10);
    worker_region_gib = env_region_gib;
  }

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--selftest") == 0 && i + 1 < argc) {
      mode_selftest = 1;
      selftest_arg = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--bench-cases") == 0) {
      mode_bench_cases = 1;
    } else if (strcmp(argv[i], "--bench-selftest") == 0 && i + 1 < argc) {
      mode_bench_selftest = 1;
      selftest_arg = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--verify-mprotect") == 0) {
      mode_verify_mprotect = 1;
    } else if (strcmp(argv[i], "--packed-w32") == 0) {
      packed_w32 = 1;
    } else if (strcmp(argv[i], "--boxed-w32") == 0) {
      packed_w32 = 0;
    } else if (strcmp(argv[i], "--decode-phase-b") == 0) {
      decode_phase_b = 1;
    } else if (strcmp(argv[i], "--ixkr-batch") == 0 && i + 1 < argc) {
      ixkr_batch = strtoull(argv[++i], NULL, 10);
      if (ixkr_batch < 1) ixkr_batch = 1;
    } else if (strcmp(argv[i], "--env") == 0 && i + 1 < argc) {
      env_path = argv[++i];
    } else if (strcmp(argv[i], "--check") == 0 && i + 1 < argc) {
      check_path = argv[++i];
    } else if ((strcmp(argv[i], "-t") == 0 || strcmp(argv[i], "--workers") == 0) && i + 1 < argc) {
      workers = atoi(argv[++i]);
      if (workers < 1) workers = 1;
    } else if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[++i], NULL, 10);
      if (reps < 1) reps = 1;
    } else if (strcmp(argv[i], "--fuel") == 0 && i + 1 < argc) {
      fuel = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--max-chunks") == 0 && i + 1 < argc) {
      max_chunks = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--env-region-gib") == 0 && i + 1 < argc) {
      env_region_gib = strtoull(argv[++i], NULL, 10);
      if (env_region_gib < 1) env_region_gib = 1;
    } else if (strcmp(argv[i], "--worker-region-gib") == 0 && i + 1 < argc) {
      worker_region_gib = strtoull(argv[++i], NULL, 10);
      if (worker_region_gib < 1) worker_region_gib = 1;
    } else {
      print_usage(argv[0]);
      return 2;
    }
  }

  uint64_t stack_budget = query_stack_budget();
  uint64_t region_bytes = worker_region_gib << 30;
  uint64_t env_region_bytes = env_region_gib << 30;

  /* Mode 1: Single self-test case */
  if (mode_selftest) {
    uint8_t *region = alloc_and_init_region(region_bytes, stack_budget);
    uint64_t bump0 = read_region_bump(region);
    double w0 = now_mono_sec();
    double c0 = now_thread_cpu_sec();
    cx_result r = cx_selftest_placed(region, ARG_NAT(selftest_arg));
    double c1 = now_thread_cpu_sec();
    double w1 = now_mono_sec();
    uint64_t bump1 = read_region_bump(region);
    if (r.status != 0) {
      fprintf(stderr, "selftest %" PRIu64 " failed: status=%" PRIu64 " (%s)\n",
              selftest_arg, r.status, status_name(r.status));
      return 10 + (int)r.status;
    }
    uint64_t val = untag_nat_or_die(r.value, "selftest");
    printf("selftest case=%" PRIu64 " result=%" PRIu64 " wall_ms=%.3f cpu_ms=%.3f bump_bytes=%" PRIu64 "\n",
           selftest_arg, val, (w1 - w0) * 1e3, (c1 - c0) * 1e3, bump1 - bump0);
    munmap(region, region_bytes);
    return 0;
  }

  /* Mode 1b: Per-case multi-threaded benchmark (polyId, falseCase, dagChain30, ixk1Wire) */
  if (mode_bench_cases) {
    const uint64_t case_ids[4] = {1, 2, 5, 6};
    const uint64_t case_reps[4] = {1000, 1000, 100, 1000};
    const char *case_names[4] = {"polyId", "falseCase", "dagChain30", "ixk1Wire"};
    int any_err = 0;
    for (int k = 0; k < 4; k++) {
      pthread_t *threads = calloc((size_t)workers, sizeof(pthread_t));
      case_worker_arg *args = calloc((size_t)workers, sizeof(case_worker_arg));
      double w0 = now_mono_sec();
      for (int t = 0; t < workers; t++) {
        args[t].tid = t;
        args[t].case_id = case_ids[k];
        args[t].reps = case_reps[k];
        args[t].region_bytes = region_bytes;
        args[t].stack_budget = stack_budget;
        if (pthread_create(&threads[t], NULL, case_bench_worker, &args[t]) != 0) {
          perror("pthread_create");
          return 2;
        }
      }
      uint64_t tot = 0, max_bump = 0;
      double sum_cpu = 0.0;
      for (int t = 0; t < workers; t++) {
        pthread_join(threads[t], NULL);
        tot += args[t].accepted;
        sum_cpu += args[t].cpu_sec;
        if (args[t].bump_bytes > max_bump) max_bump = args[t].bump_bytes;
        if (args[t].error) any_err = 1;
      }
      double w1 = now_mono_sec();
      printf("ixcc_case %-10s workers=%d ok=%" PRIu64 " wall_ms=%.2f cpu_ms=%.2f"
             " cpu_us_per_check=%.2f checks_per_sec=%.1f max_bump=%" PRIu64 "\n",
             case_names[k], workers, tot, (w1 - w0) * 1e3, sum_cpu * 1e3,
             tot ? (sum_cpu * 1e6 / (double)tot) : 0.0,
             (w1 > w0) ? ((double)tot / (w1 - w0)) : 0.0,
             max_bump);
      free(threads);
      free(args);
    }
    return any_err ? 1 : 0;
  }

  /* Mode 2: Multi-threaded self-test benchmark */
  if (mode_bench_selftest) {
    pthread_t *threads = calloc((size_t)workers, sizeof(pthread_t));
    selftest_worker_arg *args = calloc((size_t)workers, sizeof(selftest_worker_arg));
    double w0 = now_mono_sec();
    for (int t = 0; t < workers; t++) {
      args[t].tid = t;
      args[t].reps = selftest_arg;
      args[t].region_bytes = region_bytes;
      args[t].stack_budget = stack_budget;
      if (pthread_create(&threads[t], NULL, selftest_bench_worker, &args[t]) != 0) {
        perror("pthread_create");
        return 2;
      }
    }
    uint64_t total_ok = 0;
    double sum_cpu = 0.0;
    int err = 0;
    for (int t = 0; t < workers; t++) {
      pthread_join(threads[t], NULL);
      total_ok += args[t].accepted;
      sum_cpu += args[t].cpu_sec;
      if (args[t].error) err = 1;
    }
    double w1 = now_mono_sec();
    double wall = w1 - w0;
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    printf("bench_selftest workers=%d reps_per_worker=%" PRIu64 " checked_decls=%" PRIu64
           " wall_s=%.6f cpu_s=%.6f cpu_us_per_decl=%.3f decls_per_sec=%.1f peak_rss_mib=%.2f\n",
           workers, selftest_arg, total_ok, wall, sum_cpu,
           total_ok ? (sum_cpu * 1e6 / (double)total_ok) : 0.0,
           wall > 0.0 ? ((double)total_ok / wall) : 0.0,
           (double)ru.ru_maxrss / 1024.0);
    free(threads);
    free(args);
    return err ? 1 : 0;
  }

  /* Mode 3 & 4: Full Option-A Phase A (build + immortalize + mprotect) -> Phase B (pthreads) */
#ifndef IXCC_NAT_CELLS
  if (mode_verify_mprotect || env_path) {
    fprintf(stderr,
            "error: --verify-mprotect and --env require ArgRep.word (.placed) multi-root exports\n"
            "  (standard --rc on --opt exports wrap parameters with ArgRep.nat and tag heap pointers;\n"
            "   rebuild with -DIXCC_NAT_CELLS against a .placed object, or use --selftest / --bench-cases).\n");
    return 2;
  }
#endif
  ixk_chunk_list env_chunks = { NULL, 0, 0, 0 };
  ixk_chunk_list chk_chunks = { NULL, 0, 0, 0 };
  int owns_chk = 0;

  if (mode_verify_mprotect) {
    env_chunks.count = 1;
    env_chunks.items = calloc(1, sizeof(ixk_chunk));
    env_chunks.items[0] = make_builtin_polyid_chunk(1, packed_w32);
    env_chunks.total_bytes = env_chunks.items[0].byte_len;
    env_chunks.total_decls = 1;
    chk_chunks = env_chunks;
  } else if (env_path) {
    env_chunks = load_ixk_file(env_path, packed_w32);
    if (max_chunks > 0 && max_chunks < env_chunks.count) {
      for (size_t i = (size_t)max_chunks; i < env_chunks.count; i++) {
        free(env_chunks.items[i].cell);
        free(env_chunks.items[i].ixkr_cell);
      }
      env_chunks.count = (size_t)max_chunks;
      env_chunks.total_bytes = 0;
      env_chunks.total_decls = 0;
      for (size_t i = 0; i < env_chunks.count; i++) {
        env_chunks.total_bytes += env_chunks.items[i].byte_len;
        env_chunks.total_decls += env_chunks.items[i].decl_count;
      }
    }
    if (check_path) {
      chk_chunks = load_ixk_file(check_path, packed_w32);
      owns_chk = 1;
    } else {
      chk_chunks = env_chunks;
    }
  } else {
    print_usage(argv[0]);
    return 2;
  }

  /* Phase A: serial build of shared EnvX */
  double t_a0 = now_mono_sec();
  uint8_t *env_region = alloc_and_init_region(env_region_bytes, stack_budget);
  uint64_t env_bump0 = read_region_bump(env_region);
  cx_result r_empty = cx_env_empty_placed(env_region, ARG_NAT(env_chunks.total_decls + 128));
  if (r_empty.status != 0) {
    fprintf(stderr, "cx_env_empty failed: status=%" PRIu64 " (%s)\n",
            r_empty.status, status_name(r_empty.status));
    return 10 + (int)r_empty.status;
  }
  uint64_t env_word = r_empty.value;
  for (size_t i = 0; i < env_chunks.count; i++) {
    const ixk_chunk *ch = &env_chunks.items[i];
    cx_result r_add = cx_env_add_batch_placed(env_region, env_word,
                                              (uint64_t)(uintptr_t)ch->cell,
                                              ARG_NAT(ch->byte_len));
    if (r_add.status != 0) {
      fprintf(stderr, "cx_env_add_batch chunk %zu failed: status=%" PRIu64 " (%s)\n",
              i, r_add.status, status_name(r_add.status));
      return 10 + (int)r_add.status;
    }
    env_word = r_add.value;
    if (env_chunks.count >= 200 && ((i + 1) % 250 == 0 || i + 1 == env_chunks.count)) {
      fprintf(stderr, "  [phase_a] chunk %zu/%zu s=%.2f bump_mib=%.1f\n",
              i + 1, env_chunks.count, now_mono_sec() - t_a0,
              (double)(read_region_bump(env_region) - env_bump0) / (1024.0 * 1024.0));
    }
  }
  uint64_t env_bump = read_region_bump(env_region) - env_bump0;

  /* Immortalize every reachable cell in EnvX and seal env_region PROT_READ! */
  size_t immortal_cells = ixcc_mark_immortal(env_word, env_region, env_region + env_region_bytes);
  if (mprotect(env_region, env_region_bytes, PROT_READ) != 0) {
    perror("mprotect(PROT_READ) on env_region");
    return 2;
  }
  double t_a1 = now_mono_sec();

  /* Free raw Phase-A IXK1 chunk cells when Phase B runs zero-decode IXKR over env.consts */
  int use_ixkr = (!mode_verify_mprotect && !owns_chk && !decode_phase_b);
  if (use_ixkr) {
    for (size_t i = 0; i < env_chunks.count; i++) {
      if (env_chunks.items[i].ixkr_cell) {
        free(env_chunks.items[i].cell);
        env_chunks.items[i].cell = NULL;
      }
    }
    if (ixkr_batch > 1 && chk_chunks.count > 1) {
      chk_chunks = coalesce_ixkr_chunks(&env_chunks, (size_t)ixkr_batch, packed_w32);
      owns_chk = 1;
    }
  }

  /* Negative control check in `--verify-mprotect` mode (must reject invalid polyId under PROT_READ) */
  if (mode_verify_mprotect) {
    ixk_chunk bad = make_builtin_polyid_chunk(0, packed_w32);
    uint8_t *neg_region = alloc_and_init_region(region_bytes, stack_budget);
    cx_result r_bad = cx_check_batch_placed(neg_region, env_word,
                                            (uint64_t)(uintptr_t)bad.cell,
                                            ARG_NAT(bad.byte_len), ARG_NAT(fuel));
    free(bad.cell);
    free(bad.ixkr_cell);
    munmap(neg_region, region_bytes);
    if (r_bad.status != 0 || untag_nat_or_die(r_bad.value, "neg_ctrl") != 0) {
      fprintf(stderr, "verify-mprotect FAILED: negative control was not rejected!\n");
      return 1;
    }
  }

  /* Phase B: parallel checking across W pthread workers over PROT_READ EnvX */
  pool_shared shared;
  shared.env_word = env_word;
  shared.chunks = &chk_chunks;
  shared.chunk_cpu_sec = (reps == 1 && chk_chunks.count >= 10)
                             ? calloc(chk_chunks.count, sizeof(double))
                             : NULL;
  shared.total_tasks = (uint64_t)chk_chunks.count * reps;
  shared.fuel = fuel;
  shared.worker_region_bytes = region_bytes;
  shared.stack_budget = stack_budget;
  shared.next_task = 0;
  shared.done_tasks = 0;
  shared.use_ixkr = use_ixkr;
  shared.any_error = 0;

  pthread_t *threads = calloc((size_t)workers, sizeof(pthread_t));
  worker_arg *wargs = calloc((size_t)workers, sizeof(worker_arg));

  double t_b0 = now_mono_sec();
  shared.phase_b_t0 = t_b0;
  for (int t = 0; t < workers; t++) {
    wargs[t].tid = t;
    wargs[t].shared = &shared;
    if (pthread_create(&threads[t], NULL, phase_b_worker, &wargs[t]) != 0) {
      perror("pthread_create");
      return 2;
    }
  }
  uint64_t total_checked = 0;
  double sum_worker_cpu = 0.0;
  uint64_t max_worker_bump = 0;
  for (int t = 0; t < workers; t++) {
    pthread_join(threads[t], NULL);
    total_checked += wargs[t].checked_decls;
    sum_worker_cpu += wargs[t].cpu_sec;
    if (wargs[t].bump_bytes > max_worker_bump) max_worker_bump = wargs[t].bump_bytes;
  }
  double t_b1 = now_mono_sec();

  struct rusage ru;
  getrusage(RUSAGE_SELF, &ru);
  double wall_a = t_a1 - t_a0;
  double wall_b = t_b1 - t_b0;
  double user_cpu = (double)ru.ru_utime.tv_sec + (double)ru.ru_utime.tv_usec * 1e-6;
  double sys_cpu  = (double)ru.ru_stime.tv_sec + (double)ru.ru_stime.tv_usec * 1e-6;
  double proc_cpu = user_cpu + sys_cpu;

  printf("option_a_ok=%d workers=%d env_decls=%" PRIu64 " immortal_cells=%zu env_bump_bytes=%" PRIu64
         " phase_a_s=%.6f checked_decls=%" PRIu64 " phase_b_wall_s=%.6f phase_b_cpu_s=%.6f"
         " user_cpu_s=%.6f sys_cpu_s=%.6f proc_cpu_s=%.6f cpu_us_per_decl=%.3f decls_per_sec=%.1f"
         " max_worker_bump=%" PRIu64 " peak_rss_mib=%.2f\n",
         shared.any_error ? 0 : 1,
         workers, env_chunks.total_decls, immortal_cells, env_bump, wall_a,
         total_checked, wall_b, sum_worker_cpu, user_cpu, sys_cpu, proc_cpu,
         total_checked ? (sum_worker_cpu * 1e6 / (double)total_checked) : 0.0,
         wall_b > 0.0 ? ((double)total_checked / wall_b) : 0.0,
         max_worker_bump,
         (double)ru.ru_maxrss / 1024.0);

  if (shared.chunk_cpu_sec) {
    size_t top_n = chk_chunks.count < 20 ? chk_chunks.count : 20;
    size_t *top_idx = calloc(top_n, sizeof(size_t));
    int *used = calloc(chk_chunks.count, sizeof(int));
    if (top_idx && used) {
      printf("top_%zu_slowest_chunks:\n", top_n);
      for (size_t k = 0; k < top_n; k++) {
        size_t best = 0;
        double best_s = -1.0;
        for (size_t i = 0; i < chk_chunks.count; i++) {
          if (!used[i] && shared.chunk_cpu_sec[i] > best_s) {
            best_s = shared.chunk_cpu_sec[i];
            best = i;
          }
        }
        used[best] = 1;
        top_idx[k] = best;
        uint32_t dc = chk_chunks.items[best].decl_count;
        printf("  #%02zu chunk=%zu decls=%u cpu_s=%.4f ms_per_decl=%.3f\n",
               k + 1, best, dc, best_s, dc ? (best_s * 1e3 / (double)dc) : 0.0);
      }
    }
    free(top_idx);
    free(used);
    free(shared.chunk_cpu_sec);
  }

  free(threads);
  free(wargs);
  munmap(env_region, env_region_bytes);
  if (owns_chk) free_chunk_list(&chk_chunks);
  free_chunk_list(&env_chunks);
  return shared.any_error ? 1 : 0;
}

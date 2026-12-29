/*
 * Freestanding Zero-Libc Per-Ixon-Definition Content-Cached Development Compiler (`ixcc-dev`)
 *
 * Architecture:
 *   1. Fast zero-copy `mmap` `.ixe` (format 4 & 5) indexer with RoleTable (`E8 03`),
 *      binary-searched blobs/consts, and §4/§5 Lean name resolution.
 *   2. Demand-driven BFS reachability starting from `--root`s, driven directly by the
 *      explicit `UnitFixup`s (`callRef`, `jmpRef`, `fnIdRef`) emitted by `.ixobj` units:
 *      theorems, proofs, types, and saturated primitives/ctors/lazy heads are never compiled.
 *   3. Exact body-independent `CalleeSig` extraction + `refs`-stripped `templateHash`
 *      (`BLAKE3("IXDEV-OBJ-V1", ...)` matching `IxOS.DevCompiler.Abi.computeTemplateHash`):
 *      - L1 cache (`<cache>/addr/<l1>.th`): instant hit on unchanged Ixon address.
 *      - L2 cache (`<cache>/obj/<th64>.ixobj`): instant hit when a callee's body changes
 *        while preserving its `CalleeSig` (even though the caller's Ixon address changed!).
 *   4. Parallel pthread worker pool invoking pure-Ix `IxOS.DevCompiler.UnitCompile.devCompileUnitRun`
 *      ONLY on cache misses (with atomic `tmp -> renameat` disk commits).
 *   5. Single-pass fast linker embedding D20-clean `IXDEV_RT_TEXT`, compiled unit `.text`s,
 *      balanced binary-search `ixdev_dispatch` (ZERO indirect branches), SysV root wrappers
 *      (`cx_<root>` & `cx_<root>.placed`), and `.rodata`, emitting canonical 8-section ELF64 `.o`,
 *      standalone static seccomp-confined Linux ELF64 `ET_EXEC` (`--exe` / `--exe --stdin` via
 *      `StageExe`), or validated `.ixsip` (`--ixsip` via `StagePack`).
 */

#ifndef _LIBC_LIMITS_H_
#define _LIBC_LIMITS_H_ 1
#endif

#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <limits.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#include "ixdev_rt_blob.h"

/* External trampoline & BLAKE3 primitives. */
extern uint64_t ixos_call_ixcc_init(uint64_t fn, uint64_t region,
                                    uint64_t size, uint64_t budget);
extern uint64_t ixos_call_ixcc_pure(uint64_t fn, uint64_t region,
                                    const uint64_t args[4], uint64_t *out_word);
extern void     ixos_blake3_256(const uint8_t *input, size_t len, uint8_t out[32]);

/* Pure-Ix per-definition unit compiler (`devu_`) + prebuilt `StagePack` (`st30_`) + `StageExe` (`st31_`). */
extern void devu_cx_init(void) __asm__("devu_cx_init");
extern void devu_run(void)     __asm__("devu_cx_IxOS_DevCompiler_UnitCompile_devCompileUnitRun.placed");
extern void st30_cx_init(void) __asm__("st30_cx_init");
extern void st30_run(void)     __asm__("st30_cx_IxOS_SelfHost_StagePack_stagePackRun.placed");
extern void st31_cx_init(void) __asm__("st31_cx_init");
extern void st31_run(void)     __asm__("st31_cx_IxOS_SelfHost_StageExe_stageExeRun.placed");

/* =========================== ABI Constants (Match `IxOS.DevCompiler.Abi`) =========================== */

#define DEV_ABI_VERSION      1u
#define DEV_FLAG_IXOS_FUEL   1u
#define DEV_FLAG_IXOS_SLAB   2u
#define DEV_FLAG_EQN_DEF     32u

#define SIG_ERASED 0u
#define SIG_FN     1u
#define SIG_CTOR   2u
#define SIG_IND    3u
#define SIG_PRIM   4u
#define SIG_LAZY   5u
#define SIG_RECR   6u

#define LAZY_ITE         1u
#define LAZY_DITE        2u
#define LAZY_COND        3u
#define LAZY_BOOL_AND    4u
#define LAZY_BOOL_OR     5u
#define LAZY_OPTION_GETD 6u
#define LAZY_ABSURD      7u
#define LAZY_EQ_CAST     8u
#define LAZY_EAGER_RED   9u
#define LAZY_CASES_ON    10u
#define LAZY_NAT_CASESON 11u
#define LAZY_BOOL_DCOND  12u
#define LAZY_DEC_BYCASES 13u

#define FIX_CALL_REF    0u
#define FIX_JMP_REF     1u
#define FIX_FNID_REF    2u
#define FIX_LOCAL_FNID  3u
#define FIX_RODATA_REL  4u
#define FIX_RT_CALL     5u
#define FIX_RT_JMP      6u

/* Runtime IDs (must match `IxOS.DevCompiler.Abi` & `gen_ixdev_rt_blob.py`). */
#define RT_ALLOC_SLOW      0u
#define RT_TRAP            1u
#define RT_NAT_ADD         8u
#define RT_NAT_SUB         9u
#define RT_NAT_MUL         10u
#define RT_NAT_DIV         11u
#define RT_NAT_MOD         12u
#define RT_NAT_POW         13u
#define RT_NAT_GCD         14u
#define RT_NAT_BEQ         15u
#define RT_NAT_BLE         16u
#define RT_NAT_BLT         17u
#define RT_NAT_LAND        18u
#define RT_NAT_LOR         19u
#define RT_NAT_XOR         20u
#define RT_NAT_SHL         21u
#define RT_NAT_SHR         22u
#define RT_NAT_PRED        23u
#define RT_NAT_SUCC        24u
#define RT_WORD_OF_NAT     25u
#define RT_WORD_TO_NAT     26u
#define RT_WORD_ADD        27u
#define RT_WORD_SUB        28u
#define RT_WORD_MUL        29u
#define RT_WORD_DIV        30u
#define RT_WORD_MOD        31u
#define RT_WORD_LAND       32u
#define RT_WORD_LOR        33u
#define RT_WORD_XOR        34u
#define RT_WORD_SHL        35u
#define RT_WORD_SHR        36u
#define RT_WORD_COMP       37u
#define RT_WORD_NEG        38u
#define RT_WORD_BEQ        39u
#define RT_WORD_BLT        40u
#define RT_WORD_BLE        41u
#define RT_ARR_MK          42u
#define RT_ARR_TO_LIST     43u
#define RT_ARR_EMPTY_CAP   44u
#define RT_ARR_SIZE        45u
#define RT_ARR_GET         46u
#define RT_ARR_GET_D       47u
#define RT_ARR_SET         48u
#define RT_ARR_PUSH        49u
#define RT_ARR_POP         50u
#define RT_ARR_EXTRACT     51u
#define RT_ARR_SWAP        52u
#define RT_BYTES_MK        53u
#define RT_BYTES_DATA      54u
#define RT_BYTES_EMPTY_CAP 55u
#define RT_BYTES_SIZE      56u
#define RT_BYTES_GET       57u
#define RT_BYTES_SET       58u
#define RT_BYTES_PUSH      59u
#define RT_BYTES_EXTRACT   60u
#define RT_BYTES_COPYSLICE 61u
#define RT_STR_OF_LIST     62u
#define RT_STR_TO_LIST     63u
#define RT_STR_UTF8_SIZE   64u
#define RT_STR_GET_UTF8    65u
#define RT_STR_PUSH        66u
#define RT_STR_APPEND      67u
#define RT_STR_BEQ         68u
#define RT_CHAR_OF_NAT     69u
#define RT_IXOS_YIELD      70u
#define RT_IXOS_SLAB_ALLOC 71u
#define RT_NAT_DEC_EQ      72u
#define RT_NAT_DEC_LE      73u
#define RT_NAT_DEC_LT      74u
#define RT_STR_OF_BYTES    75u
#define RT_STR_TO_BYTES    76u
#define RT_BYTES_EMPTY     77u
#define RT_LIST_LENGTH     78u

/* IxCC array header constants for calling pure-Ix `devu_run` / `st30_run` / `st31_run`. */
#define IXCC_TAG_BOXED_ARR  0x7F01u
#define IXCC_TAG_BYTE_ARR   0x7F02u
#define IXCC_IMMORTAL_BOXED ((0x80000000ULL << 32) | ((uint64_t)IXCC_TAG_BOXED_ARR << 16) | 0xFFULL)

#define MAX_ROOTS    128u
#define MAX_ENTRIES  128u
#define MAX_ROLES    108u
#define MAX_WORKERS  64u

#define DEV_WORKER_ARENA_BYTES  (256ULL * 1024ULL * 1024ULL)
#define DEV_WORKER_STACK_BYTES  (64ULL * 1024ULL * 1024ULL)
#define DEV_WORKER_STACK_BUDGET (56ULL * 1024ULL * 1024ULL)
#define STAGE_ARENA_BYTES       (512ULL * 1024ULL * 1024ULL)

/* =========================== Dynamic Byte Buffer & Utilities =========================== */

typedef struct {
    uint8_t *data;
    size_t   len;
    size_t   cap;
} Buf;

static void buf_init(Buf *b, size_t initial_cap) {
    b->len = 0u;
    b->cap = initial_cap < 64u ? 64u : initial_cap;
    b->data = (uint8_t *)malloc(b->cap);
    if (!b->data) {
        fprintf(stderr, "ixcc-dev: out of memory (%zu bytes)\n", b->cap);
        _Static_assert(sizeof(size_t) == 8, "x86-64");
        b->cap = 0u;
    }
}

static void buf_free(Buf *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0u;
    b->cap = 0u;
}

static void buf_reserve(Buf *b, size_t add) {
    if (b->len + add <= b->cap) return;
    size_t ncap = b->cap ? b->cap * 2u : 256u;
    while (ncap < b->len + add) ncap *= 2u;
    uint8_t *nd = (uint8_t *)realloc(b->data, ncap);
    if (!nd) {
        fprintf(stderr, "ixcc-dev: out of memory growing buffer to %zu bytes\n", ncap);
        return;
    }
    b->data = nd;
    b->cap = ncap;
}

static inline void buf_u8(Buf *b, uint8_t v) {
    buf_reserve(b, 1u);
    b->data[b->len++] = v;
}

static inline void buf_u16(Buf *b, uint16_t v) {
    buf_reserve(b, 2u);
    b->data[b->len++] = (uint8_t)(v & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 8) & 0xFFu);
}

static inline void buf_u32(Buf *b, uint32_t v) {
    buf_reserve(b, 4u);
    b->data[b->len++] = (uint8_t)(v & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 8) & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 16) & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline void buf_u64(Buf *b, uint64_t v) {
    buf_reserve(b, 8u);
    for (unsigned i = 0u; i < 8u; i++) {
        b->data[b->len++] = (uint8_t)((v >> (8u * i)) & 0xFFULL);
    }
}

static inline void buf_bytes(Buf *b, const void *src, size_t n) {
    if (n == 0u) return;
    buf_reserve(b, n);
    memcpy(b->data + b->len, src, n);
    b->len += n;
}

static inline void buf_zeros(Buf *b, size_t n) {
    if (n == 0u) return;
    buf_reserve(b, n);
    memset(b->data + b->len, 0, n);
    b->len += n;
}

static inline void buf_pad_to(Buf *b, size_t target, uint8_t fill) {
    if (b->len >= target) return;
    size_t n = target - b->len;
    buf_reserve(b, n);
    memset(b->data + b->len, fill, n);
    b->len = target;
}

static inline void buf_align(Buf *b, size_t align, uint8_t fill) {
    size_t target = (b->len + align - 1u) & ~(align - 1u);
    buf_pad_to(b, target, fill);
}

static void buf_leb128(Buf *b, uint64_t v) {
    do {
        uint8_t byte = (uint8_t)(v & 0x7Fu);
        v >>= 7;
        if (v != 0ULL) byte |= 0x80u;
        buf_u8(b, byte);
    } while (v != 0ULL);
}

static inline void put_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline void put_i32_le(uint8_t *p, int32_t v) {
    put_u32_le(p, (uint32_t)v);
}

static inline uint32_t get_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline uint64_t get_u64_le(const uint8_t *p) {
    uint64_t v = 0ULL;
    for (unsigned i = 0u; i < 8u; i++) {
        v |= ((uint64_t)p[i] << (8u * i));
    }
    return v;
}

static uint64_t monotonic_us(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0ULL;
    return (uint64_t)ts.tv_sec * 1000000ULL + (uint64_t)(ts.tv_nsec / 1000L);
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(c - 'a' + 10);
    if (c >= 'A' && c <= 'F') return (int)(c - 'A' + 10);
    return -1;
}

static void hex_encode(const uint8_t *src, size_t n, char *dst) {
    static const char H[17] = "0123456789abcdef";
    for (size_t i = 0u; i < n; i++) {
        dst[2u * i]      = H[src[i] >> 4];
        dst[2u * i + 1u] = H[src[i] & 0x0Fu];
    }
    dst[2u * n] = '\0';
}

static bool parse_hex_bytes(const char *hex, size_t hex_len, uint8_t *out, size_t out_len) {
    if (hex_len != out_len * 2u) return false;
    for (size_t i = 0u; i < out_len; i++) {
        int hi = hex_nibble(hex[2u * i]);
        int lo = hex_nibble(hex[2u * i + 1u]);
        if (hi < 0 || lo < 0) return false;
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return true;
}

static bool parse_hex_digest_le(const char *hex, size_t len, uint8_t out[32]) {
    uint8_t raw[32];
    if (!parse_hex_bytes(hex, len, raw, 32u)) return false;
    for (size_t w = 0u; w < 4u; w++) {
        uint64_t val = 0ULL;
        for (size_t b = 0u; b < 8u; b++) val = (val << 8) | (uint64_t)raw[w * 8u + b];
        for (size_t b = 0u; b < 8u; b++) out[w * 8u + b] = (uint8_t)((val >> (8u * b)) & 0xFFULL);
    }
    return true;
}

static bool parse_u64_arg(const char *s, uint64_t *out) {
    if (!s || !*s) return false;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (!end || *end != '\0') return false;
    *out = (uint64_t)v;
    return true;
}

static bool mkdir_p(const char *path) {
    char tmp[1024];
    size_t len = strlen(path);
    if (len == 0u || len >= sizeof(tmp)) return false;
    memcpy(tmp, path, len + 1u);
    for (size_t i = 1u; i < len; i++) {
        if (tmp[i] == '/') {
            tmp[i] = '\0';
            (void)mkdirat(AT_FDCWD, tmp, 0755);
            tmp[i] = '/';
        }
    }
    if (mkdirat(AT_FDCWD, tmp, 0755) != 0 && errno != EEXIST) {
        return false;
    }
    return true;
}

static bool write_file_all(const char *path, const uint8_t *data, size_t len, bool executable) {
    if (executable) (void)unlink(path);
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, executable ? 0755 : 0644);
    if (fd < 0) {
        fprintf(stderr, "ixcc-dev: cannot create '%s' (errno=%d)\n", path, errno);
        return false;
    }
    size_t pos = 0u;
    while (pos < len) {
        ssize_t n = write(fd, data + pos, len - pos);
        if (n < 0) {
            if (errno == EINTR) continue;
            fprintf(stderr, "ixcc-dev: write failed on '%s' (errno=%d)\n", path, errno);
            close(fd);
            return false;
        }
        pos += (size_t)n;
    }
    return close(fd) == 0;
}

static bool write_file_atomic(const char *final_path, const uint8_t *data, size_t len,
                              uint64_t unique_id) {
    char tmp_path[1200];
    snprintf(tmp_path, sizeof(tmp_path), "%s.tmp.%" PRIu64, final_path, unique_id);
    int fd = open(tmp_path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return false;
    size_t pos = 0u;
    while (pos < len) {
        ssize_t n = write(fd, data + pos, len - pos);
        if (n < 0) {
            if (errno == EINTR) continue;
            close(fd);
            (void)unlink(tmp_path);
            return false;
        }
        pos += (size_t)n;
    }
    if (close(fd) != 0) {
        (void)unlink(tmp_path);
        return false;
    }
    if (renameat(AT_FDCWD, tmp_path, AT_FDCWD, final_path) != 0) {
        (void)unlink(tmp_path);
        return false;
    }
    return true;
}

static bool read_file_exact(const char *path, uint8_t **out_buf, size_t *out_len) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return false;
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < 0 || (uint64_t)st.st_size > (64ULL * 1024ULL * 1024ULL)) {
        close(fd);
        return false;
    }
    size_t sz = (size_t)st.st_size;
    uint8_t *buf = (uint8_t *)malloc(sz ? sz : 1u);
    if (!buf) {
        close(fd);
        return false;
    }
    size_t pos = 0u;
    while (pos < sz) {
        ssize_t n = read(fd, buf + pos, sz - pos);
        if (n < 0) {
            if (errno == EINTR) continue;
            free(buf);
            close(fd);
            return false;
        }
        if (n == 0) break;
        pos += (size_t)n;
    }
    close(fd);
    if (pos != sz) {
        free(buf);
        return false;
    }
    *out_buf = buf;
    *out_len = sz;
    return true;
}

/* =========================== CLI Parsing =========================== */

typedef struct {
    const char *sym;
    size_t      sym_len;
    uint8_t     digest[32];
    uint8_t     kind;
} PackEntryArg;

typedef struct {
    const char  *in_path;
    const char  *obj_path;
    const char  *ixsip_path;
    const char  *exe_path;
    const char  *cache_dir;
    bool         no_cache;
    bool         stdin_mode;
    bool         stats;
    bool         has_pack_opts;
    uint32_t     flags;       /* DEV_FLAG_IXOS_FUEL | DEV_FLAG_IXOS_SLAB */
    uint32_t     jobs;
    const char  *roots[MAX_ROOTS];
    size_t       n_roots;
    PackEntryArg entries[MAX_ENTRIES];
    size_t       n_entries;
    const char  *init_sym;
    uint32_t     min_stack;
    uint64_t     exe_stack;
    uint64_t     exe_region;
} CliOpts;

static void print_usage(FILE *f) {
    fprintf(f,
        "Usage: ixcc-dev [compile] <in.ixe> [OPTIONS] (-o <out.o> | --exe <out.elf> | --ixsip <out.ixsip>)\n"
        "\n"
        "Fast per-Ixon-definition content-cached native development compiler.\n"
        "\n"
        "Options:\n"
        "  --root NAME|HEX|NAME=HEX   Root constant to compile (repeatable)\n"
        "  --cache-dir <dir>          Content-addressed object cache directory (default: $HOME/.cache/ixcc-dev)\n"
        "  --no-cache                 Disable disk cache reads and writes\n"
        "  -j N, --workers N          Parallel worker threads for cache misses (default: nproc)\n"
        "  --ixos                     Enable both --ixos-fuel and --ixos-slab\n"
        "  --ixos-fuel                Emit cooperative fuel/yield safepoints (ixos_yield)\n"
        "  --ixos-slab                Enable dynamic multi-slab refills (ixos_slab_alloc)\n"
        "  --stats                    Print cache hit/miss counts and phase timings\n"
        "  -o <out.o>                 Emit x86-64 ELF64 relocatable object\n"
        "  --exe <out.elf>            Emit standalone static seccomp-confined Linux x86-64 executable\n"
        "  --stdin                    Read stdin ByteArray input for --exe\n"
        "  --stack BYTES              Stack size for --exe (default: 8 MiB)\n"
        "  --region BYTES             Heap region size for --exe (default: 64 MiB)\n"
        "  --ixsip <out.ixsip>        Emit validated .ixsip image for ixosd-native\n"
        "  --entry SYM=HEX64[:kind]   Explicit .ixsip entrypoint (pure|monadic|step|actor)\n"
        "  --init SYM                 Init symbol for --ixsip (default: cx_init, '' for none)\n"
        "  --min-stack N              Minimum stack bytes for --ixsip (default: 65536)\n");
}

static bool parse_entry_spec(const char *spec, PackEntryArg *out) {
    const char *eq = strchr(spec, '=');
    if (!eq || eq == spec) return false;
    out->sym = spec;
    out->sym_len = (size_t)(eq - spec);
    const char *rest = eq + 1;
    const char *colon = strchr(rest, ':');
    size_t hex_len = colon ? (size_t)(colon - rest) : strlen(rest);
    if (!parse_hex_digest_le(rest, hex_len, out->digest)) return false;
    out->kind = 1u;
    if (colon) {
        const char *k = colon + 1;
        if (strcmp(k, "pure") == 0) out->kind = 0u;
        else if (strcmp(k, "monadic") == 0) out->kind = 1u;
        else if (strcmp(k, "step") == 0 || strcmp(k, "monadicStep") == 0) out->kind = 2u;
        else if (strcmp(k, "actor") == 0) out->kind = 3u;
        else return false;
    }
    return true;
}

static char g_default_cache_dir[512];

static int parse_cli(int argc, char **argv, CliOpts *opts) {
    memset(opts, 0, sizeof(*opts));
    opts->init_sym = "cx_init";
    opts->min_stack = 65536u;

    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    if (ncpu < 1L) ncpu = 4L;
    if (ncpu > (long)MAX_WORKERS) ncpu = (long)MAX_WORKERS;
    opts->jobs = (uint32_t)ncpu;

    /* Discover $HOME from envp (`argv + argc + 1`) for default cache path. */
    const char *home = NULL;
    for (char **ep = argv + argc + 1; ep && *ep; ep++) {
        if (strncmp(*ep, "HOME=", 5u) == 0 && (*ep)[5] != '\0') {
            home = *ep + 5;
            break;
        }
    }
    if (home) {
        snprintf(g_default_cache_dir, sizeof(g_default_cache_dir), "%s/.cache/ixcc-dev", home);
    } else {
        snprintf(g_default_cache_dir, sizeof(g_default_cache_dir), "/tmp/ixcc-dev-cache");
    }
    opts->cache_dir = g_default_cache_dir;

    if (argc < 2) {
        print_usage(stderr);
        return 2;
    }
    if (strcmp(argv[1], "-h") == 0 || strcmp(argv[1], "--help") == 0) {
        print_usage(stdout);
        return -1;
    }
    int idx = 1;
    if (strcmp(argv[idx], "compile") == 0) idx++;

    while (idx < argc) {
        const char *arg = argv[idx];
        if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
            print_usage(stdout);
            return -1;
        } else if (strcmp(arg, "-o") == 0) {
            if (idx + 1 >= argc) { fprintf(stderr, "ixcc-dev: -o requires a path\n"); return 2; }
            opts->obj_path = argv[++idx];
        } else if (strcmp(arg, "--exe") == 0) {
            if (idx + 1 >= argc) { fprintf(stderr, "ixcc-dev: --exe requires a path\n"); return 2; }
            opts->exe_path = argv[++idx];
        } else if (strcmp(arg, "--ixsip") == 0) {
            if (idx + 1 >= argc) { fprintf(stderr, "ixcc-dev: --ixsip requires a path\n"); return 2; }
            opts->ixsip_path = argv[++idx];
        } else if (strcmp(arg, "--cache-dir") == 0) {
            if (idx + 1 >= argc) { fprintf(stderr, "ixcc-dev: --cache-dir requires a path\n"); return 2; }
            opts->cache_dir = argv[++idx];
        } else if (strcmp(arg, "--no-cache") == 0) {
            opts->no_cache = true;
        } else if (strcmp(arg, "-j") == 0 || strcmp(arg, "--workers") == 0) {
            uint64_t j = 0ULL;
            if (idx + 1 >= argc || !parse_u64_arg(argv[++idx], &j) || j == 0ULL) {
                fprintf(stderr, "ixcc-dev: -j/--workers requires positive integer\n");
                return 2;
            }
            if (j > MAX_WORKERS) j = MAX_WORKERS;
            opts->jobs = (uint32_t)j;
        } else if (strcmp(arg, "--root") == 0) {
            if (idx + 1 >= argc || opts->n_roots >= MAX_ROOTS) {
                fprintf(stderr, "ixcc-dev: invalid --root\n");
                return 2;
            }
            opts->roots[opts->n_roots++] = argv[++idx];
        } else if (strcmp(arg, "--ixos") == 0) {
            opts->flags |= (DEV_FLAG_IXOS_FUEL | DEV_FLAG_IXOS_SLAB);
        } else if (strcmp(arg, "--ixos-fuel") == 0) {
            opts->flags |= DEV_FLAG_IXOS_FUEL;
        } else if (strcmp(arg, "--ixos-slab") == 0) {
            opts->flags |= DEV_FLAG_IXOS_SLAB;
        } else if (strcmp(arg, "--stdin") == 0) {
            opts->stdin_mode = true;
        } else if (strcmp(arg, "--stats") == 0) {
            opts->stats = true;
        } else if (strcmp(arg, "--stack") == 0) {
            if (idx + 1 >= argc || !parse_u64_arg(argv[++idx], &opts->exe_stack)) return 2;
        } else if (strcmp(arg, "--region") == 0) {
            if (idx + 1 >= argc || !parse_u64_arg(argv[++idx], &opts->exe_region)) return 2;
        } else if (strcmp(arg, "--entry") == 0) {
            if (idx + 1 >= argc || opts->n_entries >= MAX_ENTRIES ||
                !parse_entry_spec(argv[++idx], &opts->entries[opts->n_entries])) {
                fprintf(stderr, "ixcc-dev: invalid --entry\n");
                return 2;
            }
            opts->n_entries++;
            opts->has_pack_opts = true;
        } else if (strcmp(arg, "--init") == 0) {
            if (idx + 1 >= argc) return 2;
            opts->init_sym = argv[++idx];
            opts->has_pack_opts = true;
        } else if (strcmp(arg, "--min-stack") == 0) {
            uint64_t ms = 0ULL;
            if (idx + 1 >= argc || !parse_u64_arg(argv[++idx], &ms)) return 2;
            opts->min_stack = (uint32_t)ms;
            opts->has_pack_opts = true;
        } else if (strcmp(arg, "--replay-only") == 0 || strcmp(arg, "--uncertified") == 0 ||
                   strcmp(arg, "--no-opt") == 0 || strcmp(arg, "--opt") == 0 ||
                   strcmp(arg, "--nat-cells") == 0 || strcmp(arg, "--plain-rc") == 0 ||
                   strcmp(arg, "--no-embed-cert") == 0 || strcmp(arg, "--packed-exports") == 0) {
            /* accepted compatibility flags */
        } else if (strcmp(arg, "--max-total-bytes") == 0 || strcmp(arg, "--max-records") == 0 ||
                   strcmp(arg, "--max-blobs") == 0 || strcmp(arg, "--max-record-bytes") == 0 ||
                   strcmp(arg, "--heap-mb") == 0 || strcmp(arg, "--isa") == 0 ||
                   strcmp(arg, "--rc") == 0) {
            if (idx + 1 >= argc) return 2;
            idx++;
        } else if (arg[0] == '-') {
            fprintf(stderr, "ixcc-dev: unknown option '%s'\n", arg);
            return 2;
        } else {
            if (opts->in_path) {
                fprintf(stderr, "ixcc-dev: multiple input files given\n");
                return 2;
            }
            opts->in_path = arg;
        }
        idx++;
    }

    if (!opts->in_path) {
        fprintf(stderr, "ixcc-dev: missing input .ixe file\n");
        return 2;
    }
    if (!opts->obj_path && !opts->exe_path && !opts->ixsip_path) {
        fprintf(stderr, "ixcc-dev: specify at least one of -o, --exe, or --ixsip\n");
        return 2;
    }
    if (opts->exe_path && opts->ixsip_path) {
        fprintf(stderr, "ixcc-dev: cannot combine --exe and --ixsip\n");
        return 2;
    }
    return 0;
}

/* =========================== Ixon TagN Readers =========================== */

static void buf_tagn0(Buf *b, uint64_t v) {
    if (v < 128ULL) {
        buf_u8(b, (uint8_t)v);
    } else if (v < 16512ULL) {
        uint64_t d = v - 128ULL;
        buf_u8(b, (uint8_t)(128ULL + (d >> 8)));
        buf_u8(b, (uint8_t)(d & 0xFFULL));
    } else if (v < 82048ULL) {
        uint64_t d = v - 16512ULL;
        buf_u8(b, 192u);
        buf_u8(b, (uint8_t)(d & 0xFFULL));
        buf_u8(b, (uint8_t)((d >> 8) & 0xFFULL));
    } else if (v < 16859264ULL) {
        uint64_t d = v - 82048ULL;
        buf_u8(b, 193u);
        buf_u8(b, (uint8_t)(d & 0xFFULL));
        buf_u8(b, (uint8_t)((d >> 8) & 0xFFULL));
        buf_u8(b, (uint8_t)((d >> 16) & 0xFFULL));
    } else if (v < 4311826560ULL) {
        uint64_t d = v - 16859264ULL;
        buf_u8(b, 194u);
        buf_u32(b, (uint32_t)d);
    } else {
        uint64_t d = v - 4311826560ULL;
        buf_u8(b, 195u);
        buf_u64(b, d);
    }
}

static void buf_tagn4(Buf *b, uint8_t flag, uint64_t v) {
    uint8_t hi = (uint8_t)(flag << 4);
    if (v < 8ULL) {
        buf_u8(b, (uint8_t)(hi | (uint8_t)v));
    } else if (v < 1032ULL) {
        uint64_t d = v - 8ULL;
        buf_u8(b, (uint8_t)(hi | (uint8_t)(8ULL + (d >> 8))));
        buf_u8(b, (uint8_t)(d & 0xFFULL));
    } else if (v < 66568ULL) {
        uint64_t d = v - 1032ULL;
        buf_u8(b, (uint8_t)(hi | 12u));
        buf_u8(b, (uint8_t)(d & 0xFFULL));
        buf_u8(b, (uint8_t)((d >> 8) & 0xFFULL));
    } else if (v < 16843784ULL) {
        uint64_t d = v - 66568ULL;
        buf_u8(b, (uint8_t)(hi | 13u));
        buf_u8(b, (uint8_t)(d & 0xFFULL));
        buf_u8(b, (uint8_t)((d >> 8) & 0xFFULL));
        buf_u8(b, (uint8_t)((d >> 16) & 0xFFULL));
    } else if (v < 4311811080ULL) {
        uint64_t d = v - 16843784ULL;
        buf_u8(b, (uint8_t)(hi | 14u));
        buf_u32(b, (uint32_t)d);
    } else {
        uint64_t d = v - 4311811080ULL;
        buf_u8(b, (uint8_t)(hi | 15u));
        buf_u64(b, d);
    }
}

static bool read_tagn0(const uint8_t *buf, size_t end, size_t *pos, uint64_t *out) {
    size_t p = *pos;
    if (p >= end) return false;
    uint8_t b = buf[p];
    if (b < 128u) {
        *out = (uint64_t)b;
        *pos = p + 1u;
        return true;
    }
    if (b < 192u) {
        if (p + 2u > end) return false;
        *out = 128ULL + (((uint64_t)(b - 128u) << 8) | (uint64_t)buf[p + 1u]);
        *pos = p + 2u;
        return true;
    }
    if (b == 192u) {
        if (p + 3u > end) return false;
        *out = 16512ULL + ((uint64_t)buf[p + 1u] | ((uint64_t)buf[p + 2u] << 8));
        *pos = p + 3u;
        return true;
    }
    if (b == 193u) {
        if (p + 4u > end) return false;
        *out = 82048ULL + ((uint64_t)buf[p + 1u] | ((uint64_t)buf[p + 2u] << 8) |
                           ((uint64_t)buf[p + 3u] << 16));
        *pos = p + 4u;
        return true;
    }
    if (b == 194u) {
        if (p + 5u > end) return false;
        *out = 16859264ULL + (uint64_t)get_u32_le(buf + p + 1u);
        *pos = p + 5u;
        return true;
    }
    if (b == 195u) {
        if (p + 9u > end) return false;
        *out = 4311826560ULL + get_u64_le(buf + p + 1u);
        *pos = p + 9u;
        return true;
    }
    return false;
}

static bool read_tagn2(const uint8_t *buf, size_t end, size_t *pos,
                       uint8_t *out_flag, uint64_t *out_val) {
    size_t p = *pos;
    if (p >= end) return false;
    uint8_t b = buf[p];
    *out_flag = (uint8_t)(b >> 6);
    uint8_t k = (uint8_t)(b & 0x3Fu);
    if (k < 32u) {
        *out_val = (uint64_t)k;
        *pos = p + 1u;
        return true;
    }
    if (k < 48u) {
        if (p + 2u > end) return false;
        *out_val = 32ULL + (((uint64_t)(k - 32u) << 8) | (uint64_t)buf[p + 1u]);
        *pos = p + 2u;
        return true;
    }
    if (k == 48u) {
        if (p + 3u > end) return false;
        *out_val = 4128ULL + ((uint64_t)buf[p + 1u] | ((uint64_t)buf[p + 2u] << 8));
        *pos = p + 3u;
        return true;
    }
    if (k == 49u) {
        if (p + 4u > end) return false;
        *out_val = 69664ULL + ((uint64_t)buf[p + 1u] | ((uint64_t)buf[p + 2u] << 8) |
                               ((uint64_t)buf[p + 3u] << 16));
        *pos = p + 4u;
        return true;
    }
    if (k == 50u) {
        if (p + 5u > end) return false;
        *out_val = 16846880ULL + (uint64_t)get_u32_le(buf + p + 1u);
        *pos = p + 5u;
        return true;
    }
    if (k == 51u) {
        if (p + 9u > end) return false;
        *out_val = 4311814176ULL + get_u64_le(buf + p + 1u);
        *pos = p + 9u;
        return true;
    }
    return false;
}

static bool read_tagn4(const uint8_t *buf, size_t end, size_t *pos,
                       uint8_t *out_flag, uint64_t *out_val) {
    size_t p = *pos;
    if (p >= end) return false;
    uint8_t b = buf[p];
    *out_flag = (uint8_t)(b >> 4);
    uint8_t k = (uint8_t)(b & 0x0Fu);
    if (k < 8u) {
        *out_val = (uint64_t)k;
        *pos = p + 1u;
        return true;
    }
    if (k < 12u) {
        if (p + 2u > end) return false;
        *out_val = 8ULL + (((uint64_t)(k - 8u) << 8) | (uint64_t)buf[p + 1u]);
        *pos = p + 2u;
        return true;
    }
    if (k == 12u) {
        if (p + 3u > end) return false;
        *out_val = 1032ULL + ((uint64_t)buf[p + 1u] | ((uint64_t)buf[p + 2u] << 8));
        *pos = p + 3u;
        return true;
    }
    if (k == 13u) {
        if (p + 4u > end) return false;
        *out_val = 66568ULL + ((uint64_t)buf[p + 1u] | ((uint64_t)buf[p + 2u] << 8) |
                               ((uint64_t)buf[p + 3u] << 16));
        *pos = p + 4u;
        return true;
    }
    if (k == 14u) {
        if (p + 5u > end) return false;
        *out_val = 16843784ULL + (uint64_t)get_u32_le(buf + p + 1u);
        *pos = p + 5u;
        return true;
    }
    if (p + 9u > end) return false;
    *out_val = 4311811080ULL + get_u64_le(buf + p + 1u);
    *pos = p + 9u;
    return true;
}

/* =========================== Fast .ixe Indexer & Metadata =========================== */

typedef struct {
    const uint8_t *addr; /* 64B B2M16 address inside mmap */
    const uint8_t *data; /* raw object bytes inside mmap */
    size_t         len;
} IxeObj;

/* Lightweight constant metadata decoded lazily ONLY for reachable constants! */
typedef enum {
    CK_NONE = 0,
    CK_DEFN,
    CK_RECR,
    CK_AXIO,
    CK_QUOT,
    CK_CPRJ,
    CK_RPRJ,
    CK_IPRJ,
    CK_DPRJ,
    CK_MUTS
} ConstKind;

typedef struct {
    size_t off;
    size_t len;
} Span;

typedef struct {
    uint8_t  tag; /* 0=zero, 1=succ, 2=max, 3=imax, 4=var */
    uint32_t a;   /* child node index or var index */
    uint32_t b;   /* right child for max/imax */
} CUnivNode;

typedef struct {
    uint8_t   tag; /* 0=never, 1=zero, 2=ifAllZero, 3=share, 4=undecided */
    bool      erased_mode;
    uint32_t  share_variant;
    uint32_t  n_params;
    uint32_t *params;
} CBinderNode;

typedef struct {
    bool         shared;
    uint32_t     index;
    uint32_t     variant;
    uint32_t     n_nodes;
    CBinderNode *nodes;
} CBinderBlock;

typedef struct {
    uint32_t lvls;
    uint32_t cidx;
    uint32_t params;
    uint32_t fields;
    Span     typ;
} MCtor;

typedef struct {
    uint8_t  mut_kind; /* 0=defn, 1=indc, 2=recr */
    uint8_t  def_kind; /* 0=defn, 1=opaq, 2=thm */
    uint32_t lvls;
    uint32_t root_off; /* BinderBlock root index of typ */
    Span     typ;
    Span     val;      /* for defn */
    uint32_t params;   /* for indc/recr */
    uint32_t indices;  /* for indc/recr */
    uint32_t motives;  /* for recr */
    uint32_t minors;   /* for recr */
    uint32_t n_ctors;  /* for indc */
    MCtor   *ctors;
    uint32_t n_rules;  /* for recr */
    Span    *rules;
} MutMemberMeta;

typedef struct {
    int32_t const_idx; /* -1 if not a const */
    int32_t blob_idx;  /* -1 if not a blob */
} RefTarget;

typedef struct {
    bool           scanned;
    ConstKind      kind;
    uint8_t        def_kind;
    uint8_t        quot_kind;
    uint32_t       lvls;
    uint32_t       prj_idx;
    uint32_t       prj_cidx;
    int32_t        prj_blk_ci;
    Span           typ;
    Span           val;
    uint32_t       rec_params, rec_indices, rec_motives, rec_minors, rec_n_rules;
    Span          *rec_rules;
    uint32_t       n_muts;
    MutMemberMeta *muts;
    uint32_t       n_sharing;
    Span          *sharing;
    size_t         refs_count_off;
    size_t         refs_end_off;
    uint32_t       n_refs;
    RefTarget     *refs;
    uint32_t       n_univs;
    uint32_t      *univ_roots;
    uint32_t       n_unodes;
    CUnivNode     *unodes;
    uint32_t       n_binders;
    CBinderBlock  *binders;
    /* Cached structural classification */
    bool           sig_cached;
    bool           is_cases_on;
    bool           is_nat_cases_on;
    uint32_t       cases_major_idx;
    uint32_t       cases_num_ctors;
    uint8_t        cases_ind_mode;
    uint8_t       *cases_kept_fields;
} ConstMeta;

typedef struct {
    const uint8_t *base;
    size_t         len;
    uint8_t        root_addr[64];
    bool           has_main;
    uint8_t        main_addr[64];
    IxeObj        *blobs;
    size_t         n_blobs;
    IxeObj        *consts;
    size_t         n_consts;
    int8_t        *const_role; /* -1 or Role.idx 0..107 */
    int32_t        role_to_const[MAX_ROLES];
    char         **const_names;
    /* All named aliases for --root lookup */
    char         **named_full;
    int32_t       *named_rank;
    size_t         n_named;
    /* Lazy per-const parsed metadata */
    ConstMeta     *metas;
    /* Optional `<name>.eq_def` theorem ci per constant (-1 if none) */
    int32_t       *eqn_for;
    /* Special inductive indices discovered from RoleTable/names */
    int32_t        nat_ind_ci;
    int32_t        bool_ind_ci;
    int32_t        array_ind_ci;
    int32_t        bytes_ind_ci;
    int32_t        str_ind_ci;
    int32_t        eq_ind_ci;
} IxeEnv;

static int32_t bsearch_obj(const IxeObj *objs, size_t n, const uint8_t addr[64]) {
    size_t lo = 0u, hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        int c = memcmp(objs[mid].addr, addr, 64u);
        if (c == 0) return (int32_t)mid;
        if (c < 0) lo = mid + 1u;
        else hi = mid;
    }
    return -1;
}

static bool is_priority_name(const char *s) {
    return strcmp(s, "cast") == 0 || strcmp(s, "Eq.mp") == 0 || strcmp(s, "Eq.mpr") == 0 ||
           strncmp(s, "Nat.", 4u) == 0 || strncmp(s, "UInt", 4u) == 0 ||
           strncmp(s, "Array.", 6u) == 0 || strncmp(s, "ByteArray.", 10u) == 0 ||
           strncmp(s, "String.", 7u) == 0 || strncmp(s, "Bool.", 5u) == 0 ||
           strcmp(s, "ite") == 0 || strcmp(s, "dite") == 0 || strcmp(s, "cond") == 0 ||
           strcmp(s, "absurd") == 0 || strcmp(s, "eagerReduce") == 0 ||
           strcmp(s, "Option.getD") == 0 || strncmp(s, "Char.", 5u) == 0;
}

/* Open-addressed hash table keyed by 64B name address inside §4. */
static uint32_t hash_addr64(const uint8_t *a, uint32_t mask) {
    uint32_t h = (uint32_t)a[0] | ((uint32_t)a[1] << 8) | ((uint32_t)a[2] << 16) | ((uint32_t)a[3] << 24);
    h ^= h >> 16;
    return h & mask;
}

static bool index_ixe_file(const char *path, IxeEnv *env) {
    memset(env, 0, sizeof(*env));
    for (size_t i = 0u; i < MAX_ROLES; i++) env->role_to_const[i] = -1;
    env->nat_ind_ci = env->bool_ind_ci = env->array_ind_ci = env->bytes_ind_ci = env->str_ind_ci = env->eq_ind_ci = -1;

    int fd = open(path, O_RDONLY);
    if (fd < 0) {
        fprintf(stderr, "ixcc-dev: cannot open '%s' (errno=%d)\n", path, errno);
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size <= 0) {
        fprintf(stderr, "ixcc-dev: invalid file '%s'\n", path);
        close(fd);
        return false;
    }
    size_t len = (size_t)st.st_size;
    void *mem = mmap(NULL, len, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (mem == MAP_FAILED) {
        fprintf(stderr, "ixcc-dev: mmap failed on '%s' (errno=%d)\n", path, errno);
        return false;
    }
    env->base = (const uint8_t *)mem;
    env->len  = len;

    size_t pos = 0u;
    uint8_t flag = 0u;
    uint64_t ver = 0ULL;
    if (!read_tagn4(env->base, len, &pos, &flag, &ver) || flag != 0xEu || (ver != 4ULL && ver != 5ULL)) {
        fprintf(stderr, "ixcc-dev: expected Ixon .ixe format 4 or 5\n");
        return false;
    }
    if (pos + 65u > len) return false;
    memcpy(env->root_addr, env->base + pos, 64u);
    pos += 64u;
    uint8_t main_tag = env->base[pos++];
    if (main_tag == 1u) {
        if (pos + 64u > len) return false;
        env->has_main = true;
        memcpy(env->main_addr, env->base + pos, 64u);
        pos += 64u;
    } else if (main_tag != 0u) {
        return false;
    }

    /* Skip assumptions */
    uint64_t n_assump = 0ULL;
    if (!read_tagn0(env->base, len, &pos, &n_assump)) return false;
    if (n_assump > (len - pos) / 64u) return false;
    pos += (size_t)n_assump * 64u;

    /* Optional RoleTable section (`ver == 5`) */
    const uint8_t *rt_bytes = NULL;
    size_t         rt_len   = 0u;
    if (ver == 5ULL) {
        if (pos + 64u > len) return false;
        pos += 64u; /* binding address */
        uint64_t bsz = 0ULL;
        if (!read_tagn0(env->base, len, &pos, &bsz) || bsz > len - pos) return false;
        rt_bytes = env->base + pos;
        rt_len   = (size_t)bsz;
        pos += rt_len;
    }

    /* Blobs table */
    uint64_t n_blobs = 0ULL;
    if (!read_tagn0(env->base, len, &pos, &n_blobs)) return false;
    env->n_blobs = (size_t)n_blobs;
    env->blobs = (IxeObj *)calloc(env->n_blobs ? env->n_blobs : 1u, sizeof(IxeObj));
    for (size_t i = 0u; i < env->n_blobs; i++) {
        if (pos + 64u > len) return false;
        env->blobs[i].addr = env->base + pos;
        pos += 64u;
        uint64_t sz = 0ULL;
        if (!read_tagn0(env->base, len, &pos, &sz) || sz > len - pos) return false;
        env->blobs[i].data = env->base + pos;
        env->blobs[i].len  = (size_t)sz;
        pos += (size_t)sz;
    }

    /* Constants table */
    uint64_t n_consts = 0ULL;
    if (!read_tagn0(env->base, len, &pos, &n_consts)) return false;
    env->n_consts = (size_t)n_consts;
    env->consts = (IxeObj *)calloc(env->n_consts ? env->n_consts : 1u, sizeof(IxeObj));
    env->const_role = (int8_t *)malloc(env->n_consts ? env->n_consts : 1u);
    memset(env->const_role, -1, env->n_consts ? env->n_consts : 1u);
    env->const_names = (char **)calloc(env->n_consts ? env->n_consts : 1u, sizeof(char *));
    env->metas = (ConstMeta *)calloc(env->n_consts ? env->n_consts : 1u, sizeof(ConstMeta));
    env->eqn_for = (int32_t *)malloc((env->n_consts ? env->n_consts : 1u) * sizeof(int32_t));
    for (size_t i = 0u; i < (env->n_consts ? env->n_consts : 1u); i++) env->eqn_for[i] = -1;

    for (size_t i = 0u; i < env->n_consts; i++) {
        if (pos + 64u > len) return false;
        env->consts[i].addr = env->base + pos;
        pos += 64u;
        uint64_t sz = 0ULL;
        if (!read_tagn0(env->base, len, &pos, &sz) || sz > len - pos) return false;
        env->consts[i].data = env->base + pos;
        env->consts[i].len  = (size_t)sz;
        pos += (size_t)sz;
    }

    /* Bind RoleTable entries onto `const_role` & `role_to_const`. */
    if (rt_bytes && rt_len >= 4u && rt_bytes[0] == 0xE8u && rt_bytes[1] == 0x03u) {
        size_t n_bound = (size_t)rt_bytes[3];
        size_t rp = 4u;
        for (size_t i = 0u; i < n_bound && rp + 65u <= rt_len; i++) {
            uint8_t r_idx = rt_bytes[rp];
            const uint8_t *r_addr = rt_bytes + rp + 1u;
            rp += 65u;
            if (r_idx < MAX_ROLES) {
                int32_t ci = bsearch_obj(env->consts, env->n_consts, r_addr);
                if (ci >= 0) {
                    env->const_role[ci] = (int8_t)r_idx;
                    env->role_to_const[r_idx] = ci;
                }
            }
        }
    }

    /* Skip hints */
    uint64_t n_hints = 0ULL;
    if (!read_tagn0(env->base, len, &pos, &n_hints)) return false;
    for (uint64_t i = 0ULL; i < n_hints; i++) {
        uint64_t d = 0ULL, h = 0ULL;
        if (!read_tagn0(env->base, len, &pos, &d) || !read_tagn0(env->base, len, &pos, &h)) return false;
    }

    /* Parse optional §4/§5 metadata for Lean names */
    if (pos < len) {
        uint64_t n_names = 0ULL;
        if (read_tagn0(env->base, len, &pos, &n_names) && n_names <= (len - pos) / 65u) {
            size_t nn = (size_t)n_names;
            uint32_t cap = 16u;
            while (cap < nn * 2u + 16u) cap <<= 1;
            uint32_t mask = cap - 1u;
            const uint8_t **ht_k = (const uint8_t **)calloc(cap, sizeof(uint8_t *));
            uint32_t       *ht_v = (uint32_t *)calloc(cap, sizeof(uint32_t));
            int32_t        *parents = (int32_t *)malloc((nn ? nn : 1u) * sizeof(int32_t));
            char          **comps   = (char **)calloc(nn ? nn : 1u, sizeof(char *));

            bool sec4_ok = true;
            for (size_t i = 0u; i < nn; i++) {
                if (pos + 65u > len) { sec4_ok = false; break; }
                const uint8_t *nm_addr = env->base + pos;
                uint8_t tag = env->base[pos + 64u];
                pos += 65u;
                int32_t p_idx = -1;
                if (tag == 0u) {
                    comps[i] = strdup("");
                } else if (tag == 1u || tag == 2u) {
                    if (pos + 64u > len) { sec4_ok = false; break; }
                    const uint8_t *p_addr = env->base + pos;
                    pos += 64u;
                    uint64_t sl = 0ULL;
                    if (!read_tagn0(env->base, len, &pos, &sl) || sl > len - pos) {
                        sec4_ok = false; break;
                    }
                    if (tag == 1u) {
                        char *s = (char *)malloc((size_t)sl + 1u);
                        memcpy(s, env->base + pos, (size_t)sl);
                        s[sl] = '\0';
                        comps[i] = s;
                    } else {
                        uint64_t v = 0ULL;
                        for (size_t b = 0u; b < (size_t)sl && b < 8u; b++) {
                            v |= ((uint64_t)env->base[pos + b] << (8u * b));
                        }
                        char num[32];
                        snprintf(num, sizeof(num), "%" PRIu64, v);
                        comps[i] = strdup(num);
                    }
                    pos += (size_t)sl;
                    uint32_t slot = hash_addr64(p_addr, mask);
                    while (ht_k[slot]) {
                        if (memcmp(ht_k[slot], p_addr, 64u) == 0) { p_idx = (int32_t)ht_v[slot]; break; }
                        slot = (slot + 1u) & mask;
                    }
                } else {
                    sec4_ok = false; break;
                }
                parents[i] = p_idx;
                uint32_t slot = hash_addr64(nm_addr, mask);
                while (ht_k[slot]) {
                    if (memcmp(ht_k[slot], nm_addr, 64u) == 0) break;
                    slot = (slot + 1u) & mask;
                }
                ht_k[slot] = nm_addr;
                ht_v[slot] = (uint32_t)i;
            }

            if (sec4_ok) {
                uint64_t n_named = 0ULL;
                if (read_tagn0(env->base, len, &pos, &n_named) && n_named <= (len - pos) / 4u) {
                    env->n_named = (size_t)n_named;
                    env->named_full = (char **)calloc(env->n_named ? env->n_named : 1u, sizeof(char *));
                    env->named_rank = (int32_t *)malloc((env->n_named ? env->n_named : 1u) * sizeof(int32_t));
                    const char *parts[128];
                    for (size_t i = 0u; i < env->n_named; i++) {
                        uint64_t nm_i = 0ULL, rk = 0ULL, ht = 0ULL, ml = 0ULL;
                        if (!read_tagn0(env->base, len, &pos, &nm_i) ||
                            !read_tagn0(env->base, len, &pos, &rk) ||
                            !read_tagn0(env->base, len, &pos, &ht) ||
                            !read_tagn0(env->base, len, &pos, &ml) ||
                            ml > len - pos) {
                            env->n_named = i;
                            break;
                        }
                        pos += (size_t)ml;
                        if (nm_i >= nn || rk >= env->n_consts) {
                            env->named_full[i] = strdup("");
                            env->named_rank[i] = -1;
                            continue;
                        }
                        size_t np = 0u;
                        int32_t cur = (int32_t)nm_i;
                        while (cur >= 0 && np < 128u) {
                            if (comps[cur] && comps[cur][0] != '\0') parts[np++] = comps[cur];
                            cur = parents[cur];
                        }
                        size_t total_len = 0u;
                        for (size_t k = 0u; k < np; k++) total_len += strlen(parts[k]) + (k > 0u ? 1u : 0u);
                        char *full = (char *)malloc(total_len + 1u);
                        size_t wp = 0u;
                        for (size_t k = np; k > 0u; k--) {
                            if (wp > 0u) full[wp++] = '.';
                            size_t pl = strlen(parts[k - 1u]);
                            memcpy(full + wp, parts[k - 1u], pl);
                            wp += pl;
                        }
                        full[wp] = '\0';
                        env->named_full[i] = full;
                        env->named_rank[i] = (int32_t)rk;
                        if (!env->const_names[rk] || is_priority_name(full)) {
                            env->const_names[rk] = full;
                        }
                        if (strcmp(full, "Nat") == 0) env->nat_ind_ci = (int32_t)rk;
                        else if (strcmp(full, "Bool") == 0) env->bool_ind_ci = (int32_t)rk;
                        else if (strcmp(full, "Array") == 0) env->array_ind_ci = (int32_t)rk;
                        else if (strcmp(full, "ByteArray") == 0) env->bytes_ind_ci = (int32_t)rk;
                        else if (strcmp(full, "String") == 0) env->str_ind_ci = (int32_t)rk;
                        else if (strcmp(full, "Eq") == 0) env->eq_ind_ci = (int32_t)rk;
                    }
                    /* Index `<name>.eq_def` -> `<name>` in O(n_named) via open-addressed string hash! */
                    if (env->n_named > 0u) {
                        size_t ncap = 16u;
                        while (ncap < env->n_named * 2u + 16u) ncap <<= 1;
                        size_t nmask = ncap - 1u;
                        const char **nk = (const char **)calloc(ncap, sizeof(char *));
                        int32_t     *nv = (int32_t *)malloc(ncap * sizeof(int32_t));
                        for (size_t i = 0u; i < ncap; i++) nv[i] = -1;
                        for (size_t i = 0u; i < env->n_named; i++) {
                            if (env->named_rank[i] < 0 || !env->named_full[i] || env->named_full[i][0] == '\0') continue;
                            const char *s = env->named_full[i];
                            uint64_t h = 14695981039346656037ULL;
                            for (const char *p = s; *p; p++) { h ^= (uint8_t)*p; h *= 1099511628211ULL; }
                            size_t sl = (size_t)h & nmask;
                            while (nk[sl]) {
                                if (strcmp(nk[sl], s) == 0) break;
                                sl = (sl + 1u) & nmask;
                            }
                            if (!nk[sl]) { nk[sl] = s; nv[sl] = env->named_rank[i]; }
                        }
                        for (size_t i = 0u; i < env->n_named; i++) {
                            if (env->named_rank[i] < 0 || !env->named_full[i]) continue;
                            const char *s = env->named_full[i];
                            size_t slen = strlen(s);
                            if (slen <= 7u || strcmp(s + slen - 7u, ".eq_def") != 0) continue;
                            size_t blen = slen - 7u;
                            uint64_t h = 14695981039346656037ULL;
                            for (size_t k = 0u; k < blen; k++) { h ^= (uint8_t)s[k]; h *= 1099511628211ULL; }
                            size_t sl = (size_t)h & nmask;
                            while (nk[sl]) {
                                if (strlen(nk[sl]) == blen && memcmp(nk[sl], s, blen) == 0) {
                                    int32_t f_ci = nv[sl];
                                    if (f_ci >= 0 && (size_t)f_ci < env->n_consts && env->eqn_for[f_ci] < 0) {
                                        env->eqn_for[f_ci] = env->named_rank[i];
                                    }
                                    break;
                                }
                                sl = (sl + 1u) & nmask;
                            }
                        }
                        free(nk);
                        free(nv);
                    }
                }
            }
            free(ht_k);
            free(ht_v);
            free(parents);
            for (size_t i = 0u; i < nn; i++) free(comps[i]);
            free(comps);
        }
    }

    /* Fall back to RoleTable for special inductives even on anonymous `.ixe`s. */
    if (env->nat_ind_ci < 0)   env->nat_ind_ci   = env->role_to_const[0];  /* Role.nat */
    if (env->bool_ind_ci < 0)  env->bool_ind_ci  = env->role_to_const[4];  /* Role.bool */
    if (env->str_ind_ci < 0)   env->str_ind_ci   = env->role_to_const[37]; /* Role.string */
    if (env->bytes_ind_ci < 0) env->bytes_ind_ci = env->role_to_const[88]; /* Role.byteArray */
    return true;
}

/* =========================== Lazy Single-Constant Scanner =========================== */

static bool skip_expr_raw(const uint8_t *buf, size_t end, size_t *pos) {
    /* Iterative explicit-count stack so deeply nested terms never overflow C stack. */
    uint32_t pending = 1u;
    while (pending > 0u) {
        pending--;
        uint8_t flag = 0u;
        uint64_t val = 0ULL;
        if (!read_tagn4(buf, end, pos, &flag, &val)) return false;
        switch (flag) {
        case 0: case 1: case 5: case 6: case 11: /* sort, var, str, nat, share */
            break;
        case 2: case 3: { /* ref, recur */
            uint64_t idx = 0ULL;
            if (!read_tagn0(buf, end, pos, &idx)) return false;
            for (uint64_t i = 0ULL; i < val; i++) {
                uint64_t u = 0ULL;
                if (!read_tagn0(buf, end, pos, &u)) return false;
            }
            break;
        }
        case 4: { /* prj */
            uint64_t ti = 0ULL;
            if (!read_tagn0(buf, end, pos, &ti)) return false;
            pending += 1u;
            break;
        }
        case 7: case 8: case 9: /* app, lam, all (1 + val subexprs) */
            if (val == 0ULL || val > 1000000ULL) return false;
            pending += (uint32_t)(val + 1ULL);
            break;
        case 10: /* letE (3 subexprs: ty, val, body) */
            pending += 3u;
            break;
        default:
            return false;
        }
    }
    return true;
}

static bool scan_def_raw(const uint8_t *buf, size_t end, size_t *pos,
                         uint8_t *def_kind, uint32_t *lvls, Span *typ, Span *val) {
    if (*pos >= end) return false;
    uint8_t flags = buf[(*pos)++];
    *def_kind = (uint8_t)((flags >> 2) & 3u);
    if (((flags >> 4) & 8u) != 0u) {
        if (*pos >= end) return false;
        (*pos)++;
    }
    uint64_t lv = 0ULL;
    if (!read_tagn0(buf, end, pos, &lv)) return false;
    *lvls = (uint32_t)lv;
    size_t t0 = *pos;
    if (!skip_expr_raw(buf, end, pos)) return false;
    typ->off = t0; typ->len = *pos - t0;
    size_t v0 = *pos;
    if (!skip_expr_raw(buf, end, pos)) return false;
    val->off = v0; val->len = *pos - v0;
    return true;
}

static bool scan_recr_raw(const uint8_t *buf, size_t end, size_t *pos,
                          uint32_t *lvls, uint32_t *params, uint32_t *indices,
                          uint32_t *motives, uint32_t *minors, Span *typ,
                          uint32_t *n_rules, Span **rules_out) {
    if (*pos >= end) return false;
    (*pos)++; /* flags */
    uint64_t lv = 0, pr = 0, ix = 0, mo = 0, mn = 0, nr = 0;
    if (!read_tagn0(buf, end, pos, &lv) || !read_tagn0(buf, end, pos, &pr) ||
        !read_tagn0(buf, end, pos, &ix) || !read_tagn0(buf, end, pos, &mo) ||
        !read_tagn0(buf, end, pos, &mn)) return false;
    *lvls = (uint32_t)lv; *params = (uint32_t)pr; *indices = (uint32_t)ix;
    *motives = (uint32_t)mo; *minors = (uint32_t)mn;
    size_t t0 = *pos;
    if (!skip_expr_raw(buf, end, pos)) return false;
    typ->off = t0; typ->len = *pos - t0;
    if (!read_tagn0(buf, end, pos, &nr)) return false;
    *n_rules = (uint32_t)nr;
    Span *rs = rules_out ? (Span *)calloc(nr ? (size_t)nr : 1u, sizeof(Span)) : NULL;
    for (uint64_t i = 0ULL; i < nr; i++) {
        uint64_t nf = 0ULL;
        if (!read_tagn0(buf, end, pos, &nf)) { free(rs); return false; }
        size_t r0 = *pos;
        if (!skip_expr_raw(buf, end, pos)) { free(rs); return false; }
        if (rs) { rs[i].off = r0; rs[i].len = *pos - r0; }
    }
    if (rules_out) *rules_out = rs;
    return true;
}

static bool scan_ind_raw(const uint8_t *buf, size_t end, size_t *pos,
                         uint32_t *lvls, uint32_t *params, uint32_t *indices,
                         Span *typ, uint32_t *n_ctors, MCtor **ctors_out) {
    if (*pos >= end) return false;
    (*pos)++; /* isUnsafe */
    uint64_t lv = 0, pr = 0, ix = 0, nc = 0;
    if (!read_tagn0(buf, end, pos, &lv) || !read_tagn0(buf, end, pos, &pr) ||
        !read_tagn0(buf, end, pos, &ix)) return false;
    *lvls = (uint32_t)lv; *params = (uint32_t)pr; *indices = (uint32_t)ix;
    size_t t0 = *pos;
    if (!skip_expr_raw(buf, end, pos)) return false;
    typ->off = t0; typ->len = *pos - t0;
    if (!read_tagn0(buf, end, pos, &nc)) return false;
    *n_ctors = (uint32_t)nc;
    MCtor *cs = (MCtor *)calloc(nc ? (size_t)nc : 1u, sizeof(MCtor));
    for (uint64_t i = 0ULL; i < nc; i++) {
        if (*pos >= end) { free(cs); return false; }
        uint8_t cf = buf[(*pos)++];
        uint64_t clv = 0, cidx = 0, cp = 0, cfld = 0;
        if (!read_tagn0(buf, end, pos, &clv) || !read_tagn0(buf, end, pos, &cidx) ||
            !read_tagn0(buf, end, pos, &cp) || !read_tagn0(buf, end, pos, &cfld)) {
            free(cs); return false;
        }
        if ((cf & 2u) != 0u) {
            if (*pos + (size_t)cfld > end) { free(cs); return false; }
            *pos += (size_t)cfld;
        }
        size_t ct0 = *pos;
        if (!skip_expr_raw(buf, end, pos)) { free(cs); return false; }
        cs[i].lvls = (uint32_t)clv;
        cs[i].cidx = (uint32_t)cidx;
        cs[i].params = (uint32_t)cp;
        cs[i].fields = (uint32_t)cfld;
        cs[i].typ.off = ct0;
        cs[i].typ.len = *pos - ct0;
    }
    *ctors_out = cs;
    return true;
}

static uint32_t alloc_unode(ConstMeta *m, uint32_t *cap, CUnivNode nd) {
    if (m->n_unodes >= *cap) {
        *cap = (*cap ? *cap * 2u : 32u);
        m->unodes = (CUnivNode *)realloc(m->unodes, (size_t)(*cap) * sizeof(CUnivNode));
    }
    uint32_t idx = m->n_unodes++;
    m->unodes[idx] = nd;
    return idx;
}

static bool parse_univ_rec(const uint8_t *buf, size_t end, size_t *pos,
                           ConstMeta *m, uint32_t *cap, int depth, uint32_t *out_idx) {
    if (depth > 512) return false;
    uint8_t flag = 0u;
    uint64_t val = 0ULL;
    if (!read_tagn2(buf, end, pos, &flag, &val)) return false;
    if (flag == 0u) {
        if (val == 0ULL) {
            CUnivNode nd = { 0u, 0u, 0u };
            *out_idx = alloc_unode(m, cap, nd);
            return true;
        }
        uint32_t base = 0u;
        if (!parse_univ_rec(buf, end, pos, m, cap, depth + 1, &base)) return false;
        /* Represent succ^val(base) with a single SUCC node (evalUnivIsZero is always false!). */
        CUnivNode nd = { 1u, base, 0u };
        *out_idx = alloc_unode(m, cap, nd);
        return true;
    } else if (flag == 1u || flag == 2u) {
        uint32_t l = 0u, r = 0u;
        if (!parse_univ_rec(buf, end, pos, m, cap, depth + 1, &l) ||
            !parse_univ_rec(buf, end, pos, m, cap, depth + 1, &r)) return false;
        CUnivNode nd = { (uint8_t)(flag + 1u), l, r };
        *out_idx = alloc_unode(m, cap, nd);
        return true;
    } else {
        CUnivNode nd = { 4u, (uint32_t)val, 0u };
        *out_idx = alloc_unode(m, cap, nd);
        return true;
    }
}

static bool ensure_const_meta(IxeEnv *env, int32_t ci) {
    if (ci < 0 || (size_t)ci >= env->n_consts) return false;
    ConstMeta *m = &env->metas[ci];
    if (m->scanned) return true;

    const uint8_t *buf = env->consts[ci].data;
    size_t end = env->consts[ci].len;
    size_t pos = 0u;
    uint8_t flag = 0u;
    uint64_t val = 0ULL;
    if (!read_tagn4(buf, end, &pos, &flag, &val)) return false;

    m->prj_blk_ci = -1;
    if (flag == 0xCu) {
        m->kind = CK_MUTS;
        m->n_muts = (uint32_t)val;
        m->muts = (MutMemberMeta *)calloc(val ? (size_t)val : 1u, sizeof(MutMemberMeta));
        uint32_t root_off = 0u;
        for (uint32_t i = 0u; i < m->n_muts; i++) {
            if (pos >= end) return false;
            uint8_t tag = buf[pos++];
            m->muts[i].mut_kind = tag;
            m->muts[i].root_off = root_off;
            if (tag == 0u) {
                if (!scan_def_raw(buf, end, &pos, &m->muts[i].def_kind, &m->muts[i].lvls,
                                  &m->muts[i].typ, &m->muts[i].val)) return false;
                root_off += 2u;
            } else if (tag == 1u) {
                if (!scan_ind_raw(buf, end, &pos, &m->muts[i].lvls, &m->muts[i].params,
                                  &m->muts[i].indices, &m->muts[i].typ,
                                  &m->muts[i].n_ctors, &m->muts[i].ctors)) return false;
                root_off += 1u + m->muts[i].n_ctors;
            } else if (tag == 2u) {
                if (!scan_recr_raw(buf, end, &pos, &m->muts[i].lvls, &m->muts[i].params,
                                   &m->muts[i].indices, &m->muts[i].motives, &m->muts[i].minors,
                                   &m->muts[i].typ, &m->muts[i].n_rules, &m->muts[i].rules)) return false;
                root_off += 1u + m->muts[i].n_rules;
            } else {
                return false;
            }
        }
    } else if (flag == 0xDu) {
        if (val == 0ULL) {
            m->kind = CK_DEFN;
            if (!scan_def_raw(buf, end, &pos, &m->def_kind, &m->lvls, &m->typ, &m->val)) return false;
        } else if (val == 1ULL) {
            m->kind = CK_RECR;
            if (!scan_recr_raw(buf, end, &pos, &m->lvls, &m->rec_params, &m->rec_indices,
                               &m->rec_motives, &m->rec_minors, &m->typ, &m->rec_n_rules, &m->rec_rules)) return false;
        } else if (val == 2ULL) {
            m->kind = CK_AXIO;
            if (pos >= end) return false;
            pos++;
            uint64_t lv = 0ULL;
            if (!read_tagn0(buf, end, &pos, &lv)) return false;
            m->lvls = (uint32_t)lv;
            size_t t0 = pos;
            if (!skip_expr_raw(buf, end, &pos)) return false;
            m->typ.off = t0; m->typ.len = pos - t0;
        } else if (val == 3ULL) {
            m->kind = CK_QUOT;
            if (pos >= end) return false;
            m->quot_kind = buf[pos++];
            uint64_t lv = 0ULL;
            if (!read_tagn0(buf, end, &pos, &lv)) return false;
            m->lvls = (uint32_t)lv;
            size_t t0 = pos;
            if (!skip_expr_raw(buf, end, &pos)) return false;
            m->typ.off = t0; m->typ.len = pos - t0;
        } else if (val == 4ULL) {
            m->kind = CK_CPRJ;
            uint64_t ix = 0ULL, cix = 0ULL;
            if (!read_tagn0(buf, end, &pos, &ix) || !read_tagn0(buf, end, &pos, &cix)) return false;
            if (pos + 64u > end) return false;
            m->prj_idx = (uint32_t)ix;
            m->prj_cidx = (uint32_t)cix;
            m->prj_blk_ci = bsearch_obj(env->consts, env->n_consts, buf + pos);
            pos += 64u;
        } else if (val == 5ULL || val == 6ULL || val == 7ULL) {
            m->kind = (val == 5ULL) ? CK_RPRJ : (val == 6ULL ? CK_IPRJ : CK_DPRJ);
            uint64_t ix = 0ULL;
            if (!read_tagn0(buf, end, &pos, &ix) || pos + 64u > end) return false;
            m->prj_idx = (uint32_t)ix;
            m->prj_blk_ci = bsearch_obj(env->consts, env->n_consts, buf + pos);
            pos += 64u;
        } else {
            return false;
        }
    } else {
        return false;
    }

    /* Sharing spans */
    uint64_t n_sh = 0ULL;
    if (!read_tagn0(buf, end, &pos, &n_sh)) return false;
    m->n_sharing = (uint32_t)n_sh;
    if (n_sh > 0ULL) {
        m->sharing = (Span *)calloc((size_t)n_sh, sizeof(Span));
        for (uint64_t i = 0ULL; i < n_sh; i++) {
            size_t s0 = pos;
            if (!skip_expr_raw(buf, end, &pos)) return false;
            m->sharing[i].off = s0;
            m->sharing[i].len = pos - s0;
        }
    }

    /* Refs table (record exact byte slice for zero-copy `refs` stripping!) */
    m->refs_count_off = pos;
    uint64_t n_refs = 0ULL;
    if (!read_tagn0(buf, end, &pos, &n_refs)) return false;
    if (n_refs > (end - pos) / 64u) return false;
    m->n_refs = (uint32_t)n_refs;
    if (n_refs > 0ULL) {
        m->refs = (RefTarget *)malloc((size_t)n_refs * sizeof(RefTarget));
        for (uint64_t i = 0ULL; i < n_refs; i++) {
            const uint8_t *raddr = buf + pos;
            pos += 64u;
            m->refs[i].const_idx = bsearch_obj(env->consts, env->n_consts, raddr);
            m->refs[i].blob_idx  = (m->refs[i].const_idx >= 0) ? -1
                                   : bsearch_obj(env->blobs, env->n_blobs, raddr);
        }
    }
    m->refs_end_off = pos;

    /* Univs */
    uint64_t n_univs = 0ULL;
    if (!read_tagn0(buf, end, &pos, &n_univs)) return false;
    m->n_univs = (uint32_t)n_univs;
    if (n_univs > 0ULL) {
        m->univ_roots = (uint32_t *)malloc((size_t)n_univs * sizeof(uint32_t));
        uint32_t ucap = 0u;
        for (uint64_t i = 0ULL; i < n_univs; i++) {
            if (!parse_univ_rec(buf, end, &pos, m, &ucap, 0, &m->univ_roots[i])) return false;
        }
    }

    /* Binders */
    if (pos < end) {
        uint64_t n_b = 0ULL;
        if (!read_tagn0(buf, end, &pos, &n_b)) return false;
        m->n_binders = (uint32_t)n_b;
        if (n_b > 0ULL) {
            m->binders = (CBinderBlock *)calloc((size_t)n_b, sizeof(CBinderBlock));
            for (uint64_t i = 0ULL; i < n_b; i++) {
                if (pos >= end) return false;
                m->binders[i].shared = (buf[pos++] != 0u);
                uint64_t bi = 0, bv = 0, bn = 0;
                if (!read_tagn0(buf, end, &pos, &bi) || !read_tagn0(buf, end, &pos, &bv) ||
                    !read_tagn0(buf, end, &pos, &bn)) return false;
                m->binders[i].index = (uint32_t)bi;
                m->binders[i].variant = (uint32_t)bv;
                m->binders[i].n_nodes = (uint32_t)bn;
                m->binders[i].nodes = (CBinderNode *)calloc(bn ? (size_t)bn : 1u, sizeof(CBinderNode));
                for (uint64_t j = 0ULL; j < bn; j++) {
                    if (pos >= end) return false;
                    uint8_t nb = buf[pos++];
                    CBinderNode *nd = &m->binders[i].nodes[j];
                    if (nb == 3u) {
                        uint64_t sv = 0ULL;
                        if (!read_tagn0(buf, end, &pos, &sv)) return false;
                        nd->tag = 3u;
                        nd->share_variant = (uint32_t)sv;
                    } else {
                        nd->tag = (uint8_t)(nb & 7u);
                        nd->erased_mode = (((nb >> 3) & 7u) == 6u);
                        if (nd->tag == 2u) {
                            uint64_t cnt = 0ULL;
                            if (!read_tagn0(buf, end, &pos, &cnt)) return false;
                            nd->n_params = (uint32_t)cnt;
                            nd->params = (uint32_t *)malloc((cnt ? (size_t)cnt : 1u) * sizeof(uint32_t));
                            for (uint64_t k = 0ULL; k < cnt; k++) {
                                uint64_t p = 0ULL;
                                if (!read_tagn0(buf, end, &pos, &p)) return false;
                                nd->params[k] = (uint32_t)p;
                            }
                        }
                    }
                }
            }
        }
    }

    m->scanned = true;
    return true;
}

/* =========================== Relevance & Type Telescope Analysis =========================== */

static bool eval_univ_is_zero(const ConstMeta *m, uint64_t prof, uint32_t node_idx) {
    if (node_idx >= m->n_unodes) return false;
    const CUnivNode *u = &m->unodes[node_idx];
    switch (u->tag) {
    case 0u: return true;
    case 1u: return false;
    case 2u: return eval_univ_is_zero(m, prof, u->a) && eval_univ_is_zero(m, prof, u->b);
    case 3u: return eval_univ_is_zero(m, prof, u->b);
    case 4u: return u->a < 64u && (((prof >> u->a) & 1ULL) != 0ULL);
    default: return false;
    }
}

static bool is_type_expr_raw(const uint8_t *buf, size_t end, const ConstMeta *m,
                             size_t off, int depth) {
    if (depth > 256 || off >= end) return false;
    size_t p = off;
    uint8_t flag = 0u;
    uint64_t val = 0ULL;
    if (!read_tagn4(buf, end, &p, &flag, &val)) return false;
    if (flag == 0u) return true; /* sort */
    if (flag == 9u) {            /* all telescope: skip `val` domain types, check body! */
        for (uint64_t i = 0ULL; i < val; i++) {
            if (!skip_expr_raw(buf, end, &p)) return false;
        }
        return is_type_expr_raw(buf, end, m, p, depth + 1);
    }
    if (flag == 11u) {           /* share */
        if (val >= m->n_sharing) return false;
        return is_type_expr_raw(buf, end, m, m->sharing[val].off, depth + 1);
    }
    return false;
}

/* Exact C mirror of `IxonDecode.domReturnsPropGo`: does `e` end in `Sort u` with `u == 0` at `prof`? */
static bool dom_returns_prop_raw(const uint8_t *buf, size_t end, const ConstMeta *m,
                                 uint64_t prof, size_t off, int depth) {
    if (depth > 128 || off >= end) return false;
    size_t p = off;
    uint8_t flag = 0u;
    uint64_t val = 0ULL;
    if (!read_tagn4(buf, end, &p, &flag, &val)) return false;
    if (flag == 0u) {
        return val < m->n_univs && eval_univ_is_zero(m, prof, m->univ_roots[val]);
    }
    if (flag == 9u) {
        for (uint64_t i = 0ULL; i < val; i++) {
            if (!skip_expr_raw(buf, end, &p)) return false;
        }
        return dom_returns_prop_raw(buf, end, m, prof, p, depth + 1);
    }
    if (flag == 11u) {
        if (val >= m->n_sharing) return false;
        return dom_returns_prop_raw(buf, end, m, prof, m->sharing[val].off, depth + 1);
    }
    return false;
}

/* Does constant `ci` at universe-zero profile `prof` have declared type `∀ ..., Prop` (`Sort 0`)? */
static bool const_returns_prop(IxeEnv *env, int32_t ci, uint64_t prof) {
    if (ci < 0 || !ensure_const_meta(env, ci)) return false;
    const ConstMeta *m = &env->metas[ci];
    if (m->kind == CK_DEFN || m->kind == CK_AXIO || m->kind == CK_QUOT) {
        return dom_returns_prop_raw(env->consts[ci].data, env->consts[ci].len, m, prof, m->typ.off, 0);
    }
    if (m->kind == CK_IPRJ || m->kind == CK_DPRJ) {
        int32_t blk_ci = m->prj_blk_ci;
        if (!ensure_const_meta(env, blk_ci)) return false;
        const ConstMeta *bm = &env->metas[blk_ci];
        if (bm->kind != CK_MUTS || m->prj_idx >= bm->n_muts) return false;
        return dom_returns_prop_raw(env->consts[blk_ci].data, env->consts[blk_ci].len,
                                    bm, prof, bm->muts[m->prj_idx].typ.off, 0);
    }
    return false;
}

/* Exact C mirror of `IxonDecode.isPropExprGo`: is domain expression `e` a `Prop` (`e : Prop`)? */
static bool is_prop_expr_raw(IxeEnv *env, const uint8_t *buf, size_t end, const ConstMeta *m,
                             uint64_t prof, const uint8_t *dom_env, uint32_t dom_len,
                             size_t off, int depth) {
    if (depth > 128 || off >= end) return false;
    size_t p = off;
    uint8_t flag = 0u;
    uint64_t val = 0ULL;
    if (!read_tagn4(buf, end, &p, &flag, &val)) return false;
    if (flag == 11u) {
        if (val >= m->n_sharing) return false;
        return is_prop_expr_raw(env, buf, end, m, prof, dom_env, dom_len, m->sharing[val].off, depth + 1);
    }
    if (flag == 9u) { /* all telescope: push `dom_returns_prop` for each binder, check body */
        uint8_t local_env[256];
        uint32_t cur_len = dom_len < 256u ? dom_len : 256u;
        if (cur_len > 0u) memcpy(local_env, dom_env, cur_len);
        for (uint64_t i = 0ULL; i < val; i++) {
            uint8_t dp = dom_returns_prop_raw(buf, end, m, prof, p, 0) ? 1u : 0u;
            if (cur_len < 256u) local_env[cur_len++] = dp;
            if (!skip_expr_raw(buf, end, &p)) return false;
        }
        return is_prop_expr_raw(env, buf, end, m, prof, local_env, cur_len, p, depth + 1);
    }
    if (flag == 10u) { /* letE: type, val, body */
        uint8_t local_env[256];
        uint32_t cur_len = dom_len < 256u ? dom_len : 256u;
        if (cur_len > 0u) memcpy(local_env, dom_env, cur_len);
        uint8_t dp = dom_returns_prop_raw(buf, end, m, prof, p, 0) ? 1u : 0u;
        if (!skip_expr_raw(buf, end, &p)) return false;
        if (!skip_expr_raw(buf, end, &p)) return false;
        if (cur_len < 256u) local_env[cur_len++] = dp;
        return is_prop_expr_raw(env, buf, end, m, prof, local_env, cur_len, p, depth + 1);
    }
    if (flag == 1u) { /* var db (de Bruijn 0 = most recently pushed = dom_env[dom_len - 1]) */
        if (val < (uint64_t)dom_len) {
            return dom_env[dom_len - 1u - (uint32_t)val] != 0u;
        }
        return false;
    }
    if (flag == 2u) { /* ref rIdx us */
        uint64_t ridx = 0ULL;
        if (!read_tagn0(buf, end, &p, &ridx) || ridx >= m->n_refs) return false;
        uint64_t cprof = 0ULL;
        for (uint64_t i = 0ULL; i < val; i++) {
            uint64_t ui = 0ULL;
            if (!read_tagn0(buf, end, &p, &ui)) return false;
            if (i < 64ULL && ui < m->n_univs &&
                eval_univ_is_zero(m, prof, m->univ_roots[ui])) {
                cprof |= (1ULL << i);
            }
        }
        return const_returns_prop(env, m->refs[ridx].const_idx, cprof);
    }
    if (flag == 7u) { /* app spine -> check spine head (immediately at `p`!) */
        return is_prop_expr_raw(env, buf, end, m, prof, dom_env, dom_len, p, depth + 1);
    }
    return false;
}

/* Exact mirror of `IxonDecode.extractTypeParamMask` (when `target_flag == 9` for `all`, or `8` for `lam`!).
 * Also outputs the offset of the body after peeling all leading `all`/`lam` binders. */
static void extract_telescope_mask(IxeEnv *env, const uint8_t *buf, size_t end, const ConstMeta *m,
                                   uint64_t prof, Span expr,
                                   uint8_t target_flag,
                                   uint32_t *out_kept, uint32_t *out_total, uint64_t *out_mask,
                                   size_t *out_body_off) {
    size_t p = expr.off;
    uint32_t idx = 0u, kept = 0u;
    uint64_t mask = 0ULL;
    uint8_t dom_env[256];
    uint32_t dom_len = 0u;

    for (int guard = 0; guard < 1024; guard++) {
        size_t save_p = p;
        uint8_t flag = 0u;
        uint64_t val = 0ULL;
        if (!read_tagn4(buf, end, &p, &flag, &val)) { p = save_p; break; }
        if (flag == target_flag) {
            for (uint64_t i = 0ULL; i < val; i++) {
                bool is_type = is_type_expr_raw(buf, end, m, p, 0);
                bool is_prop = is_prop_expr_raw(env, buf, end, m, prof, dom_env, dom_len, p, 0);
                bool erased = is_type || is_prop;
                uint8_t dp = dom_returns_prop_raw(buf, end, m, prof, p, 0) ? 1u : 0u;
                if (dom_len < 256u) dom_env[dom_len++] = dp;
                if (!skip_expr_raw(buf, end, &p)) { p = save_p; goto done; }
                if (!erased) {
                    if (idx < 64u) mask |= (1ULL << idx);
                    kept++;
                }
                idx++;
            }
        } else if (flag == 11u && val < m->n_sharing) {
            p = m->sharing[val].off;
        } else {
            p = save_p;
            break;
        }
    }

done:
    *out_kept  = kept;
    *out_total = idx;
    *out_mask  = mask;
    if (out_body_off) *out_body_off = p;
}

/* Scan an expression (and reachable `sharing` entries) to collect the concrete `calleeProf`
 * passed to each `.ref rIdx us` occurrence inside `m` at `self_prof`. */
static void scan_ref_profs_expr(const uint8_t *buf, size_t end, const ConstMeta *m,
                                uint64_t self_prof, size_t off,
                                uint64_t *ref_profs, bool *ref_seen, uint8_t *sh_seen) {
    size_t p = off;
    uint32_t pending = 1u;
    while (pending > 0u) {
        pending--;
        uint8_t flag = 0u;
        uint64_t val = 0ULL;
        if (!read_tagn4(buf, end, &p, &flag, &val)) return;
        switch (flag) {
        case 0: case 1: case 5: case 6: break;
        case 2: { /* ref */
            uint64_t ridx = 0ULL;
            if (!read_tagn0(buf, end, &p, &ridx)) return;
            uint64_t cp = 0ULL;
            for (uint64_t i = 0ULL; i < val; i++) {
                uint64_t ui = 0ULL;
                if (!read_tagn0(buf, end, &p, &ui)) return;
                if (i < 64ULL && ui < m->n_univs &&
                    eval_univ_is_zero(m, self_prof, m->univ_roots[ui])) {
                    cp |= (1ULL << i);
                }
            }
            if (ridx < m->n_refs && !ref_seen[ridx]) {
                ref_seen[ridx] = true;
                ref_profs[ridx] = cp;
            }
            break;
        }
        case 3: { /* recur */
            uint64_t midx = 0ULL;
            if (!read_tagn0(buf, end, &p, &midx)) return;
            for (uint64_t i = 0ULL; i < val; i++) {
                uint64_t ui = 0ULL;
                if (!read_tagn0(buf, end, &p, &ui)) return;
            }
            break;
        }
        case 4: {
            uint64_t ti = 0ULL;
            if (!read_tagn0(buf, end, &p, &ti)) return;
            pending += 1u;
            break;
        }
        case 7: case 8: case 9:
            pending += (uint32_t)(val + 1ULL);
            break;
        case 10:
            pending += 3u;
            break;
        case 11:
            if (val < m->n_sharing && !sh_seen[val]) {
                sh_seen[val] = 1u;
                scan_ref_profs_expr(buf, end, m, self_prof, m->sharing[val].off,
                                    ref_profs, ref_seen, sh_seen);
            }
            break;
        default: return;
        }
    }
}

/* =========================== Primitive, Lazy, & CalleeSig Classification =========================== */

typedef struct {
    uint32_t kind;
    uint32_t arity;
    uint32_t total_params;
    uint32_t aux0;
    uint32_t aux1;
    uint32_t aux2;
    uint64_t param_mask;
    uint8_t *extra_meta;
    uint32_t extra_len;
    bool     returns_prop;
} CalleeSigC;

static bool is_special_ind_flags(const IxeEnv *env, int32_t ci, int32_t blk_ci, uint32_t mut_idx,
                                 uint32_t *out_flags) {
    uint32_t fl = 0u;
    if (ci >= 0) {
        if (ci == env->nat_ind_ci)   fl |= 2u;
        if (ci == env->bool_ind_ci)  fl |= 4u;
        if (ci == env->array_ind_ci) fl |= 8u;
        if (ci == env->bytes_ind_ci) fl |= 16u;
        if (ci == env->str_ind_ci)   fl |= 32u;
    }
    if (fl == 0u && blk_ci >= 0) {
        /* Also check by iPrj name */
        const char *nm = (ci >= 0 && (size_t)ci < env->n_consts) ? env->const_names[ci] : NULL;
        if (nm) {
            if (strcmp(nm, "Nat") == 0)            fl |= 2u;
            else if (strcmp(nm, "Bool") == 0)      fl |= 4u;
            else if (strcmp(nm, "Array") == 0)     fl |= 8u;
            else if (strcmp(nm, "ByteArray") == 0) fl |= 16u;
            else if (strcmp(nm, "String") == 0)    fl |= 32u;
        }
    }
    (void)mut_idx;
    *out_flags = fl;
    return fl != 0u;
}

/* Compute inductive ctor kept-field count and field paramMask (bits 0..63 = kept fields AFTER params). */
static void compute_ctor_fields(IxeEnv *env, int32_t blk_ci, uint32_t ind_mut_idx,
                                uint32_t cidx, uint64_t prof,
                                uint32_t *out_kept_fields, uint32_t *out_num_params,
                                uint32_t *out_num_fields, uint64_t *out_field_mask) {
    *out_kept_fields = 0u;
    *out_num_params = 0u;
    *out_num_fields = 0u;
    *out_field_mask = 0ULL;
    if (!ensure_const_meta(env, blk_ci)) return;
    const ConstMeta *bm = &env->metas[blk_ci];
    if (bm->kind != CK_MUTS || ind_mut_idx >= bm->n_muts) return;
    const MutMemberMeta *im = &bm->muts[ind_mut_idx];
    if (im->mut_kind != 1u || cidx >= im->n_ctors) return;
    const MCtor *ct = &im->ctors[cidx];
    uint32_t tot_kept = 0u, tot_all = 0u;
    uint64_t full_mask = 0ULL;
    extract_telescope_mask(env, env->consts[blk_ci].data, env->consts[blk_ci].len, bm,
                           prof, ct->typ, 9u,
                           &tot_kept, &tot_all, &full_mask, NULL);
    /* Fields start at index `ct->params` in the ctor telescope! */
    uint32_t k_fields = 0u;
    uint64_t f_mask = 0ULL;
    for (uint32_t f = 0u; f < ct->fields; f++) {
        uint32_t src_i = ct->params + f;
        bool kept = (src_i < 64u) ? (((full_mask >> src_i) & 1ULL) != 0ULL) : true;
        if (kept) {
            if (f < 64u) f_mask |= (1ULL << f);
            k_fields++;
        }
    }
    *out_kept_fields = k_fields;
    *out_num_params = ct->params;
    *out_num_fields = ct->fields;
    *out_field_mask = f_mask;
}

/* Determine inductive representation mode (`0=boxed, 1=unboxed 1-field, 2=Array, 3=ByteArray, 4=String`)
 * and `is_nat` flag for an inductive member `(blk_ci, ind_mut_idx)` (with optional iPrj `ind_ci`). */
static uint8_t classify_ind_mode(IxeEnv *env, int32_t ind_ci, int32_t blk_ci,
                                 uint32_t ind_mut_idx, uint64_t prof, bool *out_is_nat) {
    if (out_is_nat) *out_is_nat = false;
    uint32_t sp = 0u;
    if (is_special_ind_flags(env, ind_ci, blk_ci, ind_mut_idx, &sp)) {
        if (sp & 2u)  { if (out_is_nat) *out_is_nat = true; return 0u; }
        if (sp & 4u)  return 0u; /* Bool (2 ctors) */
        if (sp & 8u)  return 2u; /* Array */
        if (sp & 16u) return 3u; /* ByteArray */
        if (sp & 32u) return 4u; /* String */
    }
    if (!ensure_const_meta(env, blk_ci)) return 0u;
    const ConstMeta *bm = &env->metas[blk_ci];
    if (bm->kind != CK_MUTS || ind_mut_idx >= bm->n_muts) return 0u;
    const MutMemberMeta *im = &bm->muts[ind_mut_idx];
    if (im->mut_kind != 1u) return 0u;
    /* Check if this is Nat/Array/ByteArray/String via blk_ci matching special iPrj's blk_ci! */
    if (env->nat_ind_ci >= 0 && ensure_const_meta(env, env->nat_ind_ci) &&
        env->metas[env->nat_ind_ci].prj_blk_ci == blk_ci &&
        env->metas[env->nat_ind_ci].prj_idx == ind_mut_idx) {
        if (out_is_nat) *out_is_nat = true;
        return 0u;
    }
    if (env->array_ind_ci >= 0 && ensure_const_meta(env, env->array_ind_ci) &&
        env->metas[env->array_ind_ci].prj_blk_ci == blk_ci &&
        env->metas[env->array_ind_ci].prj_idx == ind_mut_idx) return 2u;
    if (env->bytes_ind_ci >= 0 && ensure_const_meta(env, env->bytes_ind_ci) &&
        env->metas[env->bytes_ind_ci].prj_blk_ci == blk_ci &&
        env->metas[env->bytes_ind_ci].prj_idx == ind_mut_idx) return 3u;
    if (env->str_ind_ci >= 0 && ensure_const_meta(env, env->str_ind_ci) &&
        env->metas[env->str_ind_ci].prj_blk_ci == blk_ci &&
        env->metas[env->str_ind_ci].prj_idx == ind_mut_idx) return 4u;

    if (im->n_ctors == 1u) {
        uint32_t kf = 0u, np = 0u, nf = 0u;
        uint64_t fm = 0ULL;
        compute_ctor_fields(env, blk_ci, ind_mut_idx, 0u, prof, &kf, &np, &nf, &fm);
        if (kf == 1u) return 1u; /* Unboxed 1-kept-field structure! */
    }
    return 0u;
}

/* Match built-in primitive via RoleTable OR canonical Lean name. */
static bool match_primitive(const IxeEnv *env, int32_t ci,
                            uint32_t *out_rt_id, uint32_t *out_word_bits,
                            uint32_t *out_expected_arity) {
    *out_rt_id = 0u;
    *out_word_bits = 0u;
    *out_expected_arity = 0xFFFFFFFFu;

    /* 1. RoleTable match (exact indices from `IxCK.Kernel.Role.all`) */
    int8_t r = env->const_role[ci];
    if (r >= 0) {
        switch (r) {
        case 2:   *out_rt_id = RT_NAT_SUCC;      *out_expected_arity = 1u; return true; /* natSucc */
        case 38:  *out_rt_id = RT_STR_OF_LIST;   *out_expected_arity = 1u; return true; /* stringOfList */
        case 40:  *out_rt_id = RT_CHAR_OF_NAT;   *out_expected_arity = 1u; return true; /* charOfNat */
        case 41:  *out_rt_id = RT_NAT_PRED;      *out_expected_arity = 1u; return true; /* natPred */
        case 42:  *out_rt_id = RT_NAT_ADD;       *out_expected_arity = 2u; return true; /* natAdd */
        case 43:  *out_rt_id = RT_NAT_SUB;       *out_expected_arity = 2u; return true; /* natSub */
        case 44:  *out_rt_id = RT_NAT_MUL;       *out_expected_arity = 2u; return true; /* natMul */
        case 45:  *out_rt_id = RT_NAT_POW;       *out_expected_arity = 2u; return true; /* natPow */
        case 46:  *out_rt_id = RT_NAT_BEQ;       *out_expected_arity = 2u; return true; /* natBeq */
        case 47:  *out_rt_id = RT_NAT_BLE;       *out_expected_arity = 2u; return true; /* natBle */
        case 48:  *out_rt_id = RT_NAT_DIV;       *out_expected_arity = 2u; return true; /* natDiv */
        case 49:  *out_rt_id = RT_NAT_MOD;       *out_expected_arity = 2u; return true; /* natMod */
        case 50:  *out_rt_id = RT_NAT_GCD;       *out_expected_arity = 2u; return true; /* natGcd */
        case 51:  *out_rt_id = RT_NAT_LAND;      *out_expected_arity = 2u; return true; /* natLand */
        case 52:  *out_rt_id = RT_NAT_LOR;       *out_expected_arity = 2u; return true; /* natLor */
        case 53:  *out_rt_id = RT_NAT_XOR;       *out_expected_arity = 2u; return true; /* natXor */
        case 54:  *out_rt_id = RT_NAT_SHL;       *out_expected_arity = 2u; return true; /* natShiftLeft */
        case 55:  *out_rt_id = RT_NAT_SHR;       *out_expected_arity = 2u; return true; /* natShiftRight */
        case 67:  *out_rt_id = RT_NAT_DEC_EQ;    *out_expected_arity = 2u; return true; /* natDecEq */
        case 68:  *out_rt_id = RT_NAT_DEC_LE;    *out_expected_arity = 2u; return true; /* natDecLe */
        case 69:  *out_rt_id = RT_NAT_DEC_LT;    *out_expected_arity = 2u; return true; /* natDecLt */
        case 87:  *out_rt_id = RT_STR_BEQ;       *out_expected_arity = 2u; return true; /* stringDecEq */
        case 89:  *out_rt_id = RT_BYTES_EMPTY;   *out_expected_arity = 0u; return true; /* byteArrayEmpty */
        case 90:  *out_rt_id = RT_STR_TO_BYTES;  *out_expected_arity = 1u; return true; /* stringToByteArray */
        case 92:  *out_rt_id = RT_STR_APPEND;    *out_expected_arity = 2u; return true; /* stringAppend */
        case 101: *out_rt_id = RT_STR_UTF8_SIZE; *out_expected_arity = 1u; return true; /* stringUtf8ByteSize */
        default: break;
        }
    }

    /* 2. Lean name match */
    const char *nm = env->const_names[ci];
    if (!nm) return false;

    /* Nat */
    if (strncmp(nm, "Nat.", 4u) == 0) {
        const char *op = nm + 4;
        if (strcmp(op, "succ") == 0)       { *out_rt_id = RT_NAT_SUCC; *out_expected_arity = 1u; return true; }
        if (strcmp(op, "pred") == 0)       { *out_rt_id = RT_NAT_PRED; *out_expected_arity = 1u; return true; }
        if (strcmp(op, "add") == 0)        { *out_rt_id = RT_NAT_ADD;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "sub") == 0)        { *out_rt_id = RT_NAT_SUB;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "mul") == 0)        { *out_rt_id = RT_NAT_MUL;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "div") == 0)        { *out_rt_id = RT_NAT_DIV;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "mod") == 0)        { *out_rt_id = RT_NAT_MOD;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "pow") == 0)        { *out_rt_id = RT_NAT_POW;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "gcd") == 0)        { *out_rt_id = RT_NAT_GCD;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "beq") == 0)        { *out_rt_id = RT_NAT_BEQ;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "ble") == 0)        { *out_rt_id = RT_NAT_BLE;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "blt") == 0)        { *out_rt_id = RT_NAT_BLT;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "land") == 0)       { *out_rt_id = RT_NAT_LAND; *out_expected_arity = 2u; return true; }
        if (strcmp(op, "lor") == 0)        { *out_rt_id = RT_NAT_LOR;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "xor") == 0)        { *out_rt_id = RT_NAT_XOR;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "shiftLeft") == 0)  { *out_rt_id = RT_NAT_SHL;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "shiftRight") == 0) { *out_rt_id = RT_NAT_SHR;  *out_expected_arity = 2u; return true; }
        if (strcmp(op, "decEq") == 0)      { *out_rt_id = RT_NAT_DEC_EQ; *out_expected_arity = 2u; return true; }
        if (strcmp(op, "decLe") == 0)      { *out_rt_id = RT_NAT_DEC_LE; *out_expected_arity = 2u; return true; }
        if (strcmp(op, "decLt") == 0)      { *out_rt_id = RT_NAT_DEC_LT; *out_expected_arity = 2u; return true; }
        return false;
    }

    /* UInt8 / UInt16 / UInt32 / UInt64 */
    uint32_t wbits = 0u;
    const char *wop = NULL;
    if (strncmp(nm, "UInt8.", 6u) == 0)       { wbits = 8u;  wop = nm + 6; }
    else if (strncmp(nm, "UInt16.", 7u) == 0) { wbits = 16u; wop = nm + 7; }
    else if (strncmp(nm, "UInt32.", 7u) == 0) { wbits = 32u; wop = nm + 7; }
    else if (strncmp(nm, "UInt64.", 7u) == 0) { wbits = 64u; wop = nm + 7; }
    if (wop) {
        *out_word_bits = wbits;
        if (strcmp(wop, "ofNat") == 0 || strcmp(wop, "ofNatTruncate") == 0 ||
            strcmp(wop, "ofNatCore") == 0 || strcmp(wop, "ofBitVec") == 0) {
            *out_rt_id = RT_WORD_OF_NAT; *out_expected_arity = 1u; return true;
        }
        if (strcmp(wop, "toNat") == 0 || strcmp(wop, "toBitVec") == 0) {
            *out_rt_id = RT_WORD_TO_NAT; *out_expected_arity = 1u; return true;
        }
        if (strcmp(wop, "toUInt8") == 0)  { *out_word_bits = 8u;  *out_rt_id = RT_WORD_OF_NAT; *out_expected_arity = 1u; return true; }
        if (strcmp(wop, "toUInt16") == 0) { *out_word_bits = 16u; *out_rt_id = RT_WORD_OF_NAT; *out_expected_arity = 1u; return true; }
        if (strcmp(wop, "toUInt32") == 0) { *out_word_bits = 32u; *out_rt_id = RT_WORD_OF_NAT; *out_expected_arity = 1u; return true; }
        if (strcmp(wop, "toUInt64") == 0) { *out_word_bits = 64u; *out_rt_id = RT_WORD_OF_NAT; *out_expected_arity = 1u; return true; }
        if (strcmp(wop, "add") == 0)        { *out_rt_id = RT_WORD_ADD;  *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "sub") == 0)        { *out_rt_id = RT_WORD_SUB;  *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "mul") == 0)        { *out_rt_id = RT_WORD_MUL;  *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "div") == 0)        { *out_rt_id = RT_WORD_DIV;  *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "mod") == 0)        { *out_rt_id = RT_WORD_MOD;  *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "land") == 0)       { *out_rt_id = RT_WORD_LAND; *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "lor") == 0)        { *out_rt_id = RT_WORD_LOR;  *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "xor") == 0)        { *out_rt_id = RT_WORD_XOR;  *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "shiftLeft") == 0)  { *out_rt_id = RT_WORD_SHL;  *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "shiftRight") == 0) { *out_rt_id = RT_WORD_SHR;  *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "complement") == 0) { *out_rt_id = RT_WORD_COMP; *out_expected_arity = 1u; return true; }
        if (strcmp(wop, "neg") == 0)        { *out_rt_id = RT_WORD_NEG;  *out_expected_arity = 1u; return true; }
        if (strcmp(wop, "beq") == 0 || strcmp(wop, "decEq") == 0) { *out_rt_id = RT_WORD_BEQ; *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "blt") == 0 || strcmp(wop, "decLt") == 0) { *out_rt_id = RT_WORD_BLT; *out_expected_arity = 2u; return true; }
        if (strcmp(wop, "ble") == 0 || strcmp(wop, "decLe") == 0) { *out_rt_id = RT_WORD_BLE; *out_expected_arity = 2u; return true; }
        *out_word_bits = 0u;
        return false;
    }

    /* Array */
    if (strncmp(nm, "Array.", 6u) == 0) {
        const char *op = nm + 6;
        if (strcmp(op, "mk") == 0)      { *out_rt_id = RT_ARR_MK;        *out_expected_arity = 1u; return true; }
        if (strcmp(op, "toList") == 0)  { *out_rt_id = RT_ARR_TO_LIST;   *out_expected_arity = 1u; return true; }
        if (strcmp(op, "emptyWithCapacity") == 0 || strcmp(op, "mkEmpty") == 0) {
            *out_rt_id = RT_ARR_EMPTY_CAP; *out_expected_arity = 1u; return true;
        }
        if (strcmp(op, "size") == 0)    { *out_rt_id = RT_ARR_SIZE;      *out_expected_arity = 1u; return true; }
        if (strcmp(op, "getInternal") == 0 || strcmp(op, "get") == 0 || strcmp(op, "uget") == 0) {
            *out_rt_id = RT_ARR_GET; *out_expected_arity = 2u; return true;
        }
        if (strcmp(op, "getD") == 0)    { *out_rt_id = RT_ARR_GET_D;     *out_expected_arity = 3u; return true; }
        if (strcmp(op, "set") == 0 || strcmp(op, "set!") == 0 || strcmp(op, "uset") == 0 ||
            strcmp(op, "setIfInBounds") == 0) {
            *out_rt_id = RT_ARR_SET; *out_expected_arity = 3u; return true;
        }
        if (strcmp(op, "push") == 0)    { *out_rt_id = RT_ARR_PUSH;      *out_expected_arity = 2u; return true; }
        if (strcmp(op, "pop") == 0)     { *out_rt_id = RT_ARR_POP;       *out_expected_arity = 1u; return true; }
        if (strcmp(op, "extract") == 0) { *out_rt_id = RT_ARR_EXTRACT;   *out_expected_arity = 3u; return true; }
        if (strcmp(op, "swap") == 0 || strcmp(op, "swapIfInBounds") == 0) {
            *out_rt_id = RT_ARR_SWAP; *out_expected_arity = 3u; return true;
        }
        return false;
    }

    /* ByteArray */
    if (strncmp(nm, "ByteArray.", 10u) == 0) {
        const char *op = nm + 10;
        if (strcmp(op, "mk") == 0)      { *out_rt_id = RT_BYTES_MK;        *out_expected_arity = 1u; return true; }
        if (strcmp(op, "data") == 0)    { *out_rt_id = RT_BYTES_DATA;      *out_expected_arity = 1u; return true; }
        if (strcmp(op, "emptyWithCapacity") == 0 || strcmp(op, "mkEmpty") == 0) {
            *out_rt_id = RT_BYTES_EMPTY_CAP; *out_expected_arity = 1u; return true;
        }
        if (strcmp(op, "empty") == 0)   { *out_rt_id = RT_BYTES_EMPTY;     *out_expected_arity = 0u; return true; }
        if (strcmp(op, "size") == 0)    { *out_rt_id = RT_BYTES_SIZE;      *out_expected_arity = 1u; return true; }
        if (strcmp(op, "get!") == 0 || strcmp(op, "get") == 0 || strcmp(op, "uget") == 0 ||
            strcmp(op, "getInternal") == 0) {
            *out_rt_id = RT_BYTES_GET; *out_expected_arity = 2u; return true;
        }
        if (strcmp(op, "set!") == 0 || strcmp(op, "set") == 0 || strcmp(op, "uset") == 0 ||
            strcmp(op, "setIfInBounds") == 0) {
            *out_rt_id = RT_BYTES_SET; *out_expected_arity = 3u; return true;
        }
        if (strcmp(op, "push") == 0)    { *out_rt_id = RT_BYTES_PUSH;      *out_expected_arity = 2u; return true; }
        if (strcmp(op, "extract") == 0) { *out_rt_id = RT_BYTES_EXTRACT;   *out_expected_arity = 3u; return true; }
        if (strcmp(op, "copySlice") == 0) { *out_rt_id = RT_BYTES_COPYSLICE; *out_expected_arity = 5u; return true; }
        return false;
    }

    /* String & Char */
    if (strncmp(nm, "String.", 7u) == 0) {
        const char *op = nm + 7;
        if (strcmp(op, "ofList") == 0 || strcmp(op, "mk") == 0) {
            *out_rt_id = RT_STR_OF_LIST; *out_expected_arity = 1u; return true;
        }
        if (strcmp(op, "toList") == 0 || strcmp(op, "data") == 0) {
            *out_rt_id = RT_STR_TO_LIST; *out_expected_arity = 1u; return true;
        }
        if (strcmp(op, "utf8ByteSize") == 0) {
            *out_rt_id = RT_STR_UTF8_SIZE; *out_expected_arity = 1u; return true;
        }
        if (strcmp(op, "getUtf8Byte") == 0 || strcmp(op, "getUtf8Byte!") == 0) {
            *out_rt_id = RT_STR_GET_UTF8; *out_expected_arity = 2u; return true;
        }
        if (strcmp(op, "push") == 0) {
            *out_rt_id = RT_STR_PUSH; *out_expected_arity = 2u; return true;
        }
        if (strcmp(op, "append") == 0 || strcmp(op, "Internal.append") == 0) {
            *out_rt_id = RT_STR_APPEND; *out_expected_arity = 2u; return true;
        }
        if (strcmp(op, "beq") == 0 || strcmp(op, "decEq") == 0) {
            *out_rt_id = RT_STR_BEQ; *out_expected_arity = 2u; return true;
        }
        if (strcmp(op, "ofByteArray") == 0 || strcmp(op, "fromUTF8") == 0 ||
            strcmp(op, "fromUTF8Unchecked") == 0) {
            *out_rt_id = RT_STR_OF_BYTES; *out_expected_arity = 1u; return true;
        }
        if (strcmp(op, "toByteArray") == 0 || strcmp(op, "toUTF8") == 0) {
            *out_rt_id = RT_STR_TO_BYTES; *out_expected_arity = 1u; return true;
        }
        return false;
    }
    if (strcmp(nm, "Char.ofNat") == 0 || strcmp(nm, "Char.ofNatAux") == 0) {
        *out_rt_id = RT_CHAR_OF_NAT; *out_expected_arity = 1u; return true;
    }
    return false;
}

static bool match_lazy_head(const IxeEnv *env, int32_t ci, uint32_t *out_lk) {
    if (env->const_role[ci] == 93) { *out_lk = LAZY_ITE; return true; } /* Role.ifThenElse */
    const char *nm = env->const_names[ci];
    if (!nm) return false;
    if (strcmp(nm, "ite") == 0)                     { *out_lk = LAZY_ITE; return true; }
    if (strcmp(nm, "dite") == 0)                    { *out_lk = LAZY_DITE; return true; }
    if (strcmp(nm, "Decidable.byCases") == 0)       { *out_lk = LAZY_DEC_BYCASES; return true; }
    if (strcmp(nm, "cond") == 0)                    { *out_lk = LAZY_COND; return true; }
    if (strcmp(nm, "Bool.dcond") == 0)              { *out_lk = LAZY_BOOL_DCOND; return true; }
    if (strcmp(nm, "Bool.and") == 0 || strcmp(nm, "Bool.Internal.and") == 0) { *out_lk = LAZY_BOOL_AND; return true; }
    if (strcmp(nm, "Bool.or") == 0  || strcmp(nm, "Bool.Internal.or") == 0)  { *out_lk = LAZY_BOOL_OR; return true; }
    if (strcmp(nm, "Option.getD") == 0)             { *out_lk = LAZY_OPTION_GETD; return true; }
    if (strcmp(nm, "absurd") == 0 || strcmp(nm, "False.elim") == 0 ||
        strcmp(nm, "Empty.elim") == 0 || strcmp(nm, "PEmpty.elim") == 0)     { *out_lk = LAZY_ABSURD; return true; }
    if (strcmp(nm, "cast") == 0 || strcmp(nm, "Eq.mp") == 0 || strcmp(nm, "Eq.mpr") == 0) {
        *out_lk = LAZY_EQ_CAST; return true;
    }
    if (strcmp(nm, "eagerReduce") == 0)             { *out_lk = LAZY_EAGER_RED; return true; }
    return false;
}

/* Walk a standalone `CK_RECR`'s `m->typ` `all`-telescope to its major parameter (last binder)
 * and resolve the head `.ref` to the inductive's `CK_IPRJ` constant index (-1 if not found). */
static int32_t find_recr_inductive(IxeEnv *env, int32_t rec_ci) {
    if (!ensure_const_meta(env, rec_ci)) return -1;
    const ConstMeta *m = &env->metas[rec_ci];
    if (m->kind != CK_RECR) return -1;
    const uint8_t *buf = env->consts[rec_ci].data;
    size_t end = env->consts[rec_ci].len;
    size_t p = m->typ.off;
    size_t last_dom_off = (size_t)-1;
    for (int guard = 0; guard < 1024; guard++) {
        uint8_t fl = 0u; uint64_t vl = 0ULL;
        if (!read_tagn4(buf, end, &p, &fl, &vl)) break;
        if (fl == 9u) { /* all telescope */
            for (uint64_t i = 0ULL; i < vl; i++) {
                last_dom_off = p;
                if (!skip_expr_raw(buf, end, &p)) return -1;
            }
        } else if (fl == 11u && vl < m->n_sharing) {
            p = m->sharing[vl].off;
        } else {
            break;
        }
    }
    if (last_dom_off == (size_t)-1) return -1;
    size_t dp = last_dom_off;
    for (int g = 0; g < 32; g++) {
        uint8_t fl = 0u; uint64_t vl = 0ULL;
        if (!read_tagn4(buf, end, &dp, &fl, &vl)) return -1;
        if (fl == 11u && vl < m->n_sharing) { dp = m->sharing[vl].off; continue; }
        if (fl == 7u) { /* app spine -> inspect head */ continue; }
        if (fl != 2u) return -1;
        uint64_t ridx = 0ULL;
        if (!read_tagn0(buf, end, &dp, &ridx) || ridx >= m->n_refs) return -1;
        return m->refs[ridx].const_idx;
    }
    return -1;
}

/* Flatten nested `app` spines and `.share` wrappers into `(head_off, args[0..n_args-1])` in left-to-right order! */
static bool collect_spine_raw(const uint8_t *buf, size_t end, const ConstMeta *m, size_t off,
                              size_t *out_head_off, size_t *args_out, size_t max_args, size_t *out_n_args) {
    size_t rev_args[128];
    size_t rev_n = 0u;
    size_t p = off;
    for (int g = 0; g < 64; g++) {
        size_t save = p;
        uint8_t fl = 0u; uint64_t vl = 0ULL;
        if (!read_tagn4(buf, end, &p, &fl, &vl)) return false;
        if (fl == 11u && vl < m->n_sharing) { p = m->sharing[vl].off; continue; }
        if (fl == 7u) {
            size_t head_p = p;
            if (!skip_expr_raw(buf, end, &p)) return false;
            size_t chunk_offs[64];
            if (vl > 64ULL || rev_n + (size_t)vl > 128u || rev_n + (size_t)vl > max_args) return false;
            for (uint64_t i = 0ULL; i < vl; i++) {
                chunk_offs[i] = p;
                if (!skip_expr_raw(buf, end, &p)) return false;
            }
            for (uint64_t i = vl; i > 0ULL; i--) {
                rev_args[rev_n++] = chunk_offs[i - 1ULL];
            }
            p = head_p;
            continue;
        }
        *out_head_off = save;
        *out_n_args = rev_n;
        for (size_t i = 0u; i < rev_n; i++) {
            args_out[i] = rev_args[rev_n - 1u - i];
        }
        return true;
    }
    return false;
}

/* Structural `casesOn` detection (works for `Nat.casesOn`, `Bool.casesOn`, `List.casesOn`,
 * and every user inductive's `T.casesOn`, for BOTH standalone `CK_RECR` and mutual `CK_RPRJ`!). */
static void detect_cases_on(IxeEnv *env, int32_t ci, uint64_t prof) {
    ConstMeta *m = &env->metas[ci];
    if (m->sig_cached) return;
    m->sig_cached = true;
    if (m->kind != CK_DEFN || m->def_kind == 2u) return;

    const uint8_t *buf = env->consts[ci].data;
    size_t end = env->consts[ci].len;
    uint32_t lam_kept = 0u, lam_total = 0u;
    uint64_t lam_mask = 0ULL;
    size_t body_off = 0u;
    extract_telescope_mask(env, buf, end, m, prof, m->val, 8u, &lam_kept, &lam_total, &lam_mask, &body_off);

    size_t head_off = 0u, sp_args[64], n_args = 0u;
    if (!collect_spine_raw(buf, end, m, body_off, &head_off, sp_args, 64u, &n_args)) return;
    if (n_args == 0u) return;

    size_t hp = head_off;
    uint8_t hfl = 0u; uint64_t hvl = 0ULL;
    if (!read_tagn4(buf, end, &hp, &hfl, &hvl) || hfl != 2u) return;
    uint64_t ridx = 0ULL;
    if (!read_tagn0(buf, end, &hp, &ridx) || ridx >= m->n_refs) return;
    int32_t rec_ci = m->refs[ridx].const_idx;
    if (!ensure_const_meta(env, rec_ci)) return;
    const ConstMeta *rm = &env->metas[rec_ci];

    uint32_t rec_params = 0u, rec_indices = 0u, rec_minors = 0u;
    int32_t  ind_ci = -1;
    int32_t  blk_ci = -1;
    uint32_t ind_mut_idx = 0xFFFFFFFFu;

    if (rm->kind == CK_RECR) {
        if (rm->rec_motives != 1u) return;
        rec_params  = rm->rec_params;
        rec_indices = rm->rec_indices;
        rec_minors  = rm->rec_minors;
        ind_ci = find_recr_inductive(env, rec_ci);
        if (ind_ci < 0 || !ensure_const_meta(env, ind_ci)) return;
        const ConstMeta *im_prj = &env->metas[ind_ci];
        if (im_prj->kind != CK_IPRJ) return;
        blk_ci = im_prj->prj_blk_ci;
        ind_mut_idx = im_prj->prj_idx;
        if (!ensure_const_meta(env, blk_ci)) return;
        const ConstMeta *bm = &env->metas[blk_ci];
        if (bm->kind != CK_MUTS || ind_mut_idx >= bm->n_muts) return;
        const MutMemberMeta *imm = &bm->muts[ind_mut_idx];
        if (imm->mut_kind != 1u || imm->n_ctors != rec_minors ||
            imm->params != rec_params || imm->indices != rec_indices) return;
    } else if (rm->kind == CK_RPRJ) {
        blk_ci = rm->prj_blk_ci;
        if (!ensure_const_meta(env, blk_ci)) return;
        const ConstMeta *bm = &env->metas[blk_ci];
        if (bm->kind != CK_MUTS || rm->prj_idx >= bm->n_muts) return;
        const MutMemberMeta *rec_mm = &bm->muts[rm->prj_idx];
        if (rec_mm->mut_kind != 2u || rec_mm->motives != 1u) return;
        rec_params  = rec_mm->params;
        rec_indices = rec_mm->indices;
        rec_minors  = rec_mm->minors;
        uint32_t ind_count = 0u;
        for (uint32_t mi = 0u; mi < bm->n_muts; mi++) {
            if (bm->muts[mi].mut_kind == 1u) {
                if (bm->muts[mi].n_ctors == rec_minors &&
                    bm->muts[mi].params == rec_params &&
                    bm->muts[mi].indices == rec_indices) {
                    ind_mut_idx = mi;
                }
                ind_count++;
            }
        }
        if (ind_count != 1u || ind_mut_idx == 0xFFFFFFFFu) return;
    } else {
        return;
    }

    uint32_t expected_total = rec_params + 1u + rec_indices + 1u + rec_minors;
    if (lam_total != expected_total || n_args != (size_t)expected_total) return;

    /* Also verify the name ends with `.casesOn` OR last arg of spine is `var (minors)`! */
    const char *nm = env->const_names[ci];
    bool name_ok = (nm != NULL && strlen(nm) > 8u && strcmp(nm + strlen(nm) - 8u, ".casesOn") == 0);
    if (!name_ok) {
        size_t lp = sp_args[n_args - 1u];
        uint8_t lfl = 0u; uint64_t lvl = 0ULL;
        for (int lg = 0; lg < 16; lg++) {
            if (!read_tagn4(buf, end, &lp, &lfl, &lvl)) return;
            if (lfl == 11u && lvl < m->n_sharing) { lp = m->sharing[lvl].off; continue; }
            break;
        }
        if (!(lfl == 1u && lvl == (uint64_t)rec_minors)) return;
    }

    bool is_nat = false;
    uint8_t ind_mode = classify_ind_mode(env, ind_ci, blk_ci, ind_mut_idx, prof, &is_nat);
    /* Note: Prop-valued inductives (like `Eq.casesOn`, `Acc.casesOn`) whose major is erased
     * should NOT take the runtime tag-inspection `casesOn` fast path; keep them normal calls! */
    uint32_t maj_idx = rec_params + 1u + rec_indices;
    if (maj_idx < 64u && (((lam_mask >> maj_idx) & 1ULL) == 0ULL)) return;

    m->is_cases_on = true;
    m->is_nat_cases_on = is_nat;
    m->cases_major_idx = maj_idx;
    m->cases_num_ctors = rec_minors;
    m->cases_ind_mode  = ind_mode;
    m->cases_kept_fields = (uint8_t *)malloc(rec_minors ? rec_minors : 1u);
    for (uint32_t c = 0u; c < rec_minors; c++) {
        uint32_t kf = 0u, np = 0u, nf = 0u;
        uint64_t fm = 0ULL;
        compute_ctor_fields(env, blk_ci, ind_mut_idx, c, prof, &kf, &np, &nf, &fm);
        m->cases_kept_fields[c] = (uint8_t)(kf > 255u ? 255u : kf);
    }
}

static CalleeSigC build_callee_sig(IxeEnv *env, int32_t ci, uint64_t prof) {
    CalleeSigC s;
    memset(&s, 0, sizeof(s));
    if (ci < 0 || !ensure_const_meta(env, ci)) {
        s.kind = SIG_ERASED;
        return s;
    }
    ConstMeta *m = &env->metas[ci];
    s.returns_prop = const_returns_prop(env, ci, prof);

    /* 1. Built-in primitives (BEFORE cPrj/defn so `Nat.succ`, `Array.mk`, `ByteArray.mk`, `String.ofByteArray` match!) */
    uint32_t rt_id = 0u, wbits = 0u, exp_arity = 0xFFFFFFFFu;
    if (match_primitive(env, ci, &rt_id, &wbits, &exp_arity)) {
        uint32_t kept = 0u, tot = 0u;
        uint64_t mask = 0ULL;
        if (m->kind == CK_CPRJ) {
            /* Constructor acting as primitive (`Nat.succ`, `Array.mk`, `ByteArray.mk`, `String.ofByteArray`)! */
            uint32_t kf = 0u, np = 0u, nf = 0u;
            uint64_t fm = 0ULL;
            compute_ctor_fields(env, m->prj_blk_ci, m->prj_idx, m->prj_cidx, prof, &kf, &np, &nf, &fm);
            tot = np + nf;
            kept = kf;
            mask = (np < 64u) ? (fm << np) : 0ULL;
        } else if (m->kind == CK_DEFN || m->kind == CK_AXIO || m->kind == CK_QUOT) {
            extract_telescope_mask(env, env->consts[ci].data, env->consts[ci].len, m,
                                   prof, m->typ, 9u, &kept, &tot, &mask, NULL);
        } else if (m->kind == CK_DPRJ && ensure_const_meta(env, m->prj_blk_ci)) {
            const ConstMeta *bm = &env->metas[m->prj_blk_ci];
            if (bm->kind == CK_MUTS && m->prj_idx < bm->n_muts) {
                const MutMemberMeta *mm = &bm->muts[m->prj_idx];
                extract_telescope_mask(env, env->consts[m->prj_blk_ci].data, env->consts[m->prj_blk_ci].len,
                                       bm, prof, mm->typ, 9u, &kept, &tot, &mask, NULL);
            }
        }
        /* `ByteArray.copySlice` has 6th `exact : Bool` optParam -> drop 6th kept bit so arity = 5! */
        if (rt_id == RT_BYTES_COPYSLICE && kept == 6u) {
            /* Clear the 6th set bit in mask */
            uint32_t seen = 0u;
            for (uint32_t b = 0u; b < 64u; b++) {
                if ((mask >> b) & 1ULL) {
                    seen++;
                    if (seen == 6u) { mask &= ~(1ULL << b); kept = 5u; break; }
                }
            }
        }
        if (exp_arity == 0xFFFFFFFFu || kept == exp_arity) {
            s.kind = SIG_PRIM;
            s.arity = kept;
            s.total_params = tot;
            s.aux0 = rt_id;
            s.aux1 = wbits;
            s.param_mask = mask;
            return s;
        }
    }

    /* 2. Built-in lazy heads (`ite`, `dite`, `cond`, `Bool.and/or`, `Option.getD`, `absurd`, `cast`, `eagerReduce`) */
    uint32_t lk = 0u;
    if (match_lazy_head(env, ci, &lk)) {
        uint32_t kept = 0u, tot = 0u;
        uint64_t mask = 0ULL;
        if (m->kind == CK_DEFN) {
            extract_telescope_mask(env, env->consts[ci].data, env->consts[ci].len, m,
                                   prof, m->typ, 9u, &kept, &tot, &mask, NULL);
        }
        s.kind = SIG_LAZY;
        s.arity = kept;
        s.total_params = tot;
        s.aux0 = lk;
        s.param_mask = mask;
        return s;
    }

    /* 3. Structural `casesOn` (`Nat.casesOn`, `Bool.casesOn`, `List.casesOn`, any `T.casesOn`) */
    detect_cases_on(env, ci, prof);
    if (m->is_cases_on) {
        uint32_t kept = 0u, tot = 0u;
        uint64_t mask = 0ULL;
        extract_telescope_mask(env, env->consts[ci].data, env->consts[ci].len, m,
                               prof, m->typ, 9u, &kept, &tot, &mask, NULL);
        s.kind = SIG_LAZY;
        s.arity = kept;
        s.total_params = tot;
        s.aux0 = m->is_nat_cases_on ? LAZY_NAT_CASESON : LAZY_CASES_ON;
        s.aux1 = m->cases_major_idx;
        s.aux2 = m->cases_num_ctors;
        s.param_mask = mask;
        if (!m->is_nat_cases_on) {
            s.extra_len = m->cases_num_ctors + 1u;
            s.extra_meta = (uint8_t *)malloc(s.extra_len);
            if (m->cases_num_ctors > 0u) {
                memcpy(s.extra_meta, m->cases_kept_fields, m->cases_num_ctors);
            }
            s.extra_meta[m->cases_num_ctors] = m->cases_ind_mode;
        }
        return s;
    }

    /* 4. Constant kind dispatch */
    switch (m->kind) {
    case CK_DEFN: {
        if (m->def_kind == 2u) { s.kind = SIG_ERASED; return s; }
        uint32_t t_kept = 0u, t_tot = 0u, l_kept = 0u, l_tot = 0u;
        uint64_t t_mask = 0ULL, l_mask = 0ULL;
        extract_telescope_mask(env, env->consts[ci].data, env->consts[ci].len, m,
                               prof, m->typ, 9u, &t_kept, &t_tot, &t_mask, NULL);
        extract_telescope_mask(env, env->consts[ci].data, env->consts[ci].len, m,
                               prof, m->val, 8u, &l_kept, &l_tot, &l_mask, NULL);
        s.kind = SIG_FN;
        if (l_kept > t_kept) {
            s.arity = l_kept;
            s.total_params = l_tot;
            s.param_mask = l_mask;
        } else {
            s.arity = t_kept;
            s.total_params = t_tot;
            s.param_mask = t_mask;
        }
        return s;
    }
    case CK_DPRJ: {
        if (!ensure_const_meta(env, m->prj_blk_ci)) { s.kind = SIG_ERASED; return s; }
        const ConstMeta *bm = &env->metas[m->prj_blk_ci];
        if (bm->kind != CK_MUTS || m->prj_idx >= bm->n_muts) { s.kind = SIG_ERASED; return s; }
        const MutMemberMeta *mm = &bm->muts[m->prj_idx];
        if (mm->mut_kind != 0u || mm->def_kind == 2u) { s.kind = SIG_ERASED; return s; }
        uint32_t t_kept = 0u, t_tot = 0u, l_kept = 0u, l_tot = 0u;
        uint64_t t_mask = 0ULL, l_mask = 0ULL;
        extract_telescope_mask(env, env->consts[m->prj_blk_ci].data, env->consts[m->prj_blk_ci].len, bm,
                               prof, mm->typ, 9u, &t_kept, &t_tot, &t_mask, NULL);
        extract_telescope_mask(env, env->consts[m->prj_blk_ci].data, env->consts[m->prj_blk_ci].len, bm,
                               prof, mm->val, 8u, &l_kept, &l_tot, &l_mask, NULL);
        s.kind = SIG_FN;
        if (l_kept > t_kept) {
            s.arity = l_kept; s.total_params = l_tot; s.param_mask = l_mask;
        } else {
            s.arity = t_kept; s.total_params = t_tot; s.param_mask = t_mask;
        }
        return s;
    }
    case CK_CPRJ: {
        uint32_t kf = 0u, np = 0u, nf = 0u;
        uint64_t fm = 0ULL;
        compute_ctor_fields(env, m->prj_blk_ci, m->prj_idx, m->prj_cidx, prof, &kf, &np, &nf, &fm);
        uint8_t imode = classify_ind_mode(env, -1, m->prj_blk_ci, m->prj_idx, prof, NULL);
        s.kind = SIG_CTOR;
        s.arity = kf;
        s.total_params = np + nf;
        s.aux0 = m->prj_cidx;
        s.aux1 = np;
        s.aux2 = (imode == 1u) ? 1u : 0u; /* unboxed 1-kept-field ctor! */
        s.param_mask = fm;
        return s;
    }
    case CK_IPRJ: {
        uint32_t sp_flags = 0u;
        (void)is_special_ind_flags(env, ci, m->prj_blk_ci, m->prj_idx, &sp_flags);
        uint8_t imode = classify_ind_mode(env, ci, m->prj_blk_ci, m->prj_idx, prof, NULL);
        if (imode == 1u) sp_flags |= 1u;
        else if (imode == 2u) sp_flags |= 8u;
        else if (imode == 3u) sp_flags |= 16u;
        else if (imode == 4u) sp_flags |= 32u;
        uint32_t kf = 0u, np = 0u, nf = 0u;
        uint64_t fm = 0ULL;
        if (ensure_const_meta(env, m->prj_blk_ci) && m->prj_idx < env->metas[m->prj_blk_ci].n_muts) {
            const MutMemberMeta *im = &env->metas[m->prj_blk_ci].muts[m->prj_idx];
            if (im->mut_kind == 1u && im->n_ctors > 0u) {
                compute_ctor_fields(env, m->prj_blk_ci, m->prj_idx, 0u, prof, &kf, &np, &nf, &fm);
            }
            s.arity = im->n_ctors;
            s.total_params = im->params;
        }
        s.kind = SIG_IND;
        s.aux0 = sp_flags;
        s.param_mask = fm;
        return s;
    }
    case CK_RECR: {
        uint32_t kept = 0u, tot = 0u;
        uint64_t mask = 0ULL;
        extract_telescope_mask(env, env->consts[ci].data, env->consts[ci].len, m,
                               prof, m->typ, 9u, &kept, &tot, &mask, NULL);
        s.kind = SIG_RECR;
        s.arity = kept;
        s.total_params = tot;
        s.aux0 = m->rec_motives;
        s.aux1 = m->rec_minors;
        s.aux2 = m->rec_indices;
        s.param_mask = mask;
        return s;
    }
    case CK_RPRJ: {
        if (!ensure_const_meta(env, m->prj_blk_ci)) { s.kind = SIG_ERASED; return s; }
        const ConstMeta *bm = &env->metas[m->prj_blk_ci];
        if (bm->kind != CK_MUTS || m->prj_idx >= bm->n_muts) { s.kind = SIG_ERASED; return s; }
        const MutMemberMeta *rm = &bm->muts[m->prj_idx];
        uint32_t kept = 0u, tot = 0u;
        uint64_t mask = 0ULL;
        extract_telescope_mask(env, env->consts[m->prj_blk_ci].data, env->consts[m->prj_blk_ci].len, bm,
                               prof, rm->typ, 9u, &kept, &tot, &mask, NULL);
        s.kind = SIG_RECR;
        s.arity = kept;
        s.total_params = tot;
        s.aux0 = rm->motives;
        s.aux1 = rm->minors;
        s.aux2 = rm->indices;
        s.param_mask = mask;
        return s;
    }
    case CK_QUOT: {
        if (m->quot_kind == 1u) {
            /* `Quot.mk {α} {r} (a : α)` -> arity 1, mask keeps arg 2 */
            uint32_t kept = 0u, tot = 0u; uint64_t mask = 0ULL;
            extract_telescope_mask(env, env->consts[ci].data, env->consts[ci].len, m,
                                   prof, m->typ, 9u, &kept, &tot, &mask, NULL);
            s.kind = SIG_FN; s.arity = kept; s.total_params = tot; s.param_mask = mask;
            return s;
        }
        if (m->quot_kind == 2u) {
            /* `Quot.lift {α} {r} {β} (f : α → β) (h) (q : Quot r)` -> arity 2 */
            uint32_t kept = 0u, tot = 0u; uint64_t mask = 0ULL;
            extract_telescope_mask(env, env->consts[ci].data, env->consts[ci].len, m,
                                   prof, m->typ, 9u, &kept, &tot, &mask, NULL);
            s.kind = SIG_FN; s.arity = kept; s.total_params = tot; s.param_mask = mask;
            return s;
        }
        s.kind = SIG_ERASED;
        return s;
    }
    default:
        s.kind = SIG_ERASED;
        return s;
    }
}

static void free_callee_sig(CalleeSigC *s) {
    free(s->extra_meta);
    s->extra_meta = NULL;
    s->extra_len = 0u;
}

static void encode_callee_sig_c(Buf *b, const CalleeSigC *s) {
    buf_u8(b, (uint8_t)((s->kind & 0x7Fu) | (s->returns_prop ? 0x80u : 0u)));
    buf_u32(b, s->arity);
    buf_u32(b, s->total_params);
    buf_u32(b, s->aux0);
    buf_u32(b, s->aux1);
    buf_u32(b, s->aux2);
    buf_u64(b, s->param_mask);
    buf_u32(b, s->extra_len);
    buf_bytes(b, s->extra_meta, s->extra_len);
}

/* Compute `recMode` (`0..5`) encoded in `flags` bits 2..4 for a `.recr` or `.muts` constant! */
static uint32_t compute_unit_rec_mode(IxeEnv *env, int32_t ci, uint64_t prof) {
    if (!ensure_const_meta(env, ci)) return 0u;
    const ConstMeta *m = &env->metas[ci];
    if (m->kind == CK_RECR) {
        if (env->const_role[ci] == 3) return 1u; /* Role.natRec */
        int32_t ind_ci = find_recr_inductive(env, ci);
        if (ind_ci >= 0 && ensure_const_meta(env, ind_ci) && env->metas[ind_ci].kind == CK_IPRJ) {
            const char *inm = env->const_names[ind_ci];
            if (inm && strcmp(inm, "Acc") == 0) return 2u; /* Acc.rec: index x IS majorLoc! */
            bool is_nat = false;
            uint8_t im = classify_ind_mode(env, ind_ci, env->metas[ind_ci].prj_blk_ci,
                                           env->metas[ind_ci].prj_idx, prof, &is_nat);
            if (is_nat) return 1u;
            if (im == 1u) return 2u;
            if (im == 2u) return 3u;
            if (im == 3u) return 4u;
            if (im == 4u) return 5u;
        }
        return 0u;
    }
    if (m->kind == CK_MUTS) {
        /* If block has a single inductive, propagate its mode (`Nat=1, unboxed=2, Array=3, Bytes=4, Str=5`)! */
        uint32_t ind_cnt = 0u, ind_idx = 0u;
        for (uint32_t i = 0u; i < m->n_muts; i++) {
            if (m->muts[i].mut_kind == 1u) { ind_idx = i; ind_cnt++; }
        }
        if (ind_cnt == 1u) {
            bool is_nat = false;
            uint8_t im = classify_ind_mode(env, -1, ci, ind_idx, prof, &is_nat);
            if (is_nat) return 1u;
            if (im == 1u) return 2u;
            if (im == 2u) return 3u;
            if (im == 3u) return 4u;
            if (im == 4u) return 5u;
        }
    }
    return 0u;
}

/* Verify whether `env->eqn_for[ci]` is a sound, ABI-matching `<name>.eq_def` theorem
 * `∀ x₀..x_{k-1}, Eq α (f x₀..x_{k-1}) rhs` with guarded RHS; returns `eq_ci` (or -1). */
static int32_t find_valid_eqn_def(IxeEnv *env, int32_t ci, uint64_t prof, size_t *out_rhs_off) {
    *out_rhs_off = 0u;
    if (ci < 0 || (size_t)ci >= env->n_consts) return -1;
    int32_t eq_ci = env->eqn_for[ci];
    if (eq_ci < 0) return -1;
    if (!ensure_const_meta(env, ci) || !ensure_const_meta(env, eq_ci)) return -1;
    const ConstMeta *m = &env->metas[ci];
    const ConstMeta *em = &env->metas[eq_ci];
    if (m->kind != CK_DEFN || m->def_kind == 2u) return -1;
    if (em->kind != CK_DEFN || em->def_kind != 2u || em->lvls != m->lvls) return -1;

    CalleeSigC fsig = build_callee_sig(env, ci, prof);
    bool sig_ok = (fsig.kind == SIG_FN);
    uint32_t f_arity = fsig.arity;
    uint64_t f_mask  = fsig.param_mask;
    free_callee_sig(&fsig);
    if (!sig_ok) return -1;

    const uint8_t *ebuf = env->consts[eq_ci].data;
    size_t eend = env->consts[eq_ci].len;
    uint32_t eq_kept = 0u, eq_tot = 0u;
    uint64_t eq_mask = 0ULL;
    size_t body_off = 0u;
    extract_telescope_mask(env, ebuf, eend, em, prof, em->typ, 9u, &eq_kept, &eq_tot, &eq_mask, &body_off);
    if (eq_kept != f_arity || eq_mask != f_mask) return -1;

    /* Flatten `Eq α lhs rhs` spine across `.share` and curried `app`s! */
    size_t eq_head = 0u, eq_args[8], n_eq_args = 0u;
    if (!collect_spine_raw(ebuf, eend, em, body_off, &eq_head, eq_args, 8u, &n_eq_args)) return -1;
    if (n_eq_args != 3u) return -1;

    size_t hp = eq_head;
    uint8_t hfl = 0u; uint64_t hvl = 0ULL;
    if (!read_tagn4(ebuf, eend, &hp, &hfl, &hvl) || hfl != 2u) return -1;
    uint64_t eq_ridx = 0ULL;
    if (!read_tagn0(ebuf, eend, &hp, &eq_ridx) || eq_ridx >= em->n_refs) return -1;
    if (env->eq_ind_ci >= 0 && em->refs[eq_ridx].const_idx != env->eq_ind_ci) return -1;

    size_t lhs_off = eq_args[1];
    size_t rhs_off = eq_args[2];

    /* Flatten LHS spine -> must be `f (var (eq_tot-1)) ... (var 0)` with identity universe params! */
    size_t lhs_head = 0u, lhs_args[64], n_lhs_args = 0u;
    if (!collect_spine_raw(ebuf, eend, em, lhs_off, &lhs_head, lhs_args, 64u, &n_lhs_args)) return -1;
    if (n_lhs_args != (size_t)eq_tot) return -1;

    size_t lhp = lhs_head;
    uint8_t lhfl = 0u; uint64_t lhvl = 0ULL;
    if (!read_tagn4(ebuf, eend, &lhp, &lhfl, &lhvl)) return -1;
    if (lhfl != 2u || lhvl != (uint64_t)em->lvls) return -1;
    uint64_t fridx = 0ULL;
    if (!read_tagn0(ebuf, eend, &lhp, &fridx) || fridx >= em->n_refs) return -1;
    if (em->refs[fridx].const_idx != ci) return -1;
    for (uint64_t u = 0ULL; u < lhvl; u++) {
        uint64_t ui = 0ULL;
        if (!read_tagn0(ebuf, eend, &lhp, &ui) || ui >= em->n_univs) return -1;
        const CUnivNode *un = &em->unodes[em->univ_roots[ui]];
        if (un->tag != 4u || un->a != (uint32_t)u) return -1;
    }
    for (uint32_t ai = 0u; ai < eq_tot; ai++) {
        size_t ap = lhs_args[ai];
        uint8_t afl = 0u; uint64_t avl = 0ULL;
        for (int ag = 0; ag < 16; ag++) {
            if (!read_tagn4(ebuf, eend, &ap, &afl, &avl)) return -1;
            if (afl == 11u && avl < em->n_sharing) { ap = em->sharing[avl].off; continue; }
            break;
        }
        if (afl != 1u || avl != (uint64_t)(eq_tot - 1u - ai)) return -1;
    }

    /* Reject unguarded direct self-call at root of RHS (`isUnguardedSelfRhs`)! */
    size_t rp = rhs_off;
    for (int rg = 0; rg < 32; rg++) {
        uint8_t rfl = 0u; uint64_t rvl = 0ULL;
        if (!read_tagn4(ebuf, eend, &rp, &rfl, &rvl)) break;
        if (rfl == 11u && rvl < em->n_sharing) { rp = em->sharing[rvl].off; continue; }
        if (rfl == 10u) {
            if (!skip_expr_raw(ebuf, eend, &rp) || !skip_expr_raw(ebuf, eend, &rp)) break;
            continue;
        }
        if (rfl == 7u) continue;
        if (rfl == 2u) {
            uint64_t rridx = 0ULL;
            if (read_tagn0(ebuf, eend, &rp, &rridx) && rridx < em->n_refs &&
                em->refs[rridx].const_idx == ci) {
                return -1;
            }
        }
        break;
    }

    *out_rhs_off = rhs_off;
    return eq_ci;
}

/* =========================== `.ixobj` In-Memory Representation & Codec =========================== */

typedef struct {
    uint32_t sub_idx;
    uint32_t arity;
    uint32_t text_off;
    uint8_t  is_local;
} IxObjEntry;

typedef struct {
    uint8_t  kind;
    uint32_t patch_off;
    uint32_t target_idx;
    uint64_t callee_prof;
} IxObjFixup;

typedef struct {
    uint32_t    abi_ver;
    uint32_t    flags;
    uint32_t    n_entries;
    IxObjEntry *entries;
    uint32_t    text_len;
    uint8_t    *text;
    uint32_t    rodata_len;
    uint8_t    *rodata;
    uint32_t    n_fixups;
    IxObjFixup *fixups;
} IxObj;

static bool decode_ixobj(const uint8_t *buf, size_t len, uint32_t expected_flags, IxObj *out) {
    memset(out, 0, sizeof(*out));
    if (len < 29u) return false;
    if (buf[0] != 'I' || buf[1] != 'X' || buf[2] != 'D' || buf[3] != 'O' || buf[4] != 1u) return false;
    out->abi_ver    = get_u32_le(buf + 5u);
    out->flags      = get_u32_le(buf + 9u);
    out->n_entries  = get_u32_le(buf + 13u);
    out->text_len   = get_u32_le(buf + 17u);
    out->rodata_len = get_u32_le(buf + 21u);
    out->n_fixups   = get_u32_le(buf + 25u);
    if (out->abi_ver != DEV_ABI_VERSION || out->flags != expected_flags) return false;

    size_t ent_bytes = (size_t)out->n_entries * 13u;
    size_t fix_bytes = (size_t)out->n_fixups * 17u;
    size_t expected_len = 29u + ent_bytes + (size_t)out->text_len + (size_t)out->rodata_len + fix_bytes;
    if (expected_len != len) return false;

    size_t p = 29u;
    out->entries = (IxObjEntry *)calloc(out->n_entries ? out->n_entries : 1u, sizeof(IxObjEntry));
    for (uint32_t i = 0u; i < out->n_entries; i++) {
        out->entries[i].sub_idx  = get_u32_le(buf + p);
        out->entries[i].arity    = get_u32_le(buf + p + 4u);
        out->entries[i].text_off = get_u32_le(buf + p + 8u);
        out->entries[i].is_local = buf[p + 12u];
        p += 13u;
    }
    if (out->text_len > 0u) {
        out->text = (uint8_t *)malloc(out->text_len);
        memcpy(out->text, buf + p, out->text_len);
        p += out->text_len;
    }
    if (out->rodata_len > 0u) {
        out->rodata = (uint8_t *)malloc(out->rodata_len);
        memcpy(out->rodata, buf + p, out->rodata_len);
        p += out->rodata_len;
    }
    out->fixups = (IxObjFixup *)calloc(out->n_fixups ? out->n_fixups : 1u, sizeof(IxObjFixup));
    for (uint32_t i = 0u; i < out->n_fixups; i++) {
        out->fixups[i].kind        = buf[p];
        out->fixups[i].patch_off   = get_u32_le(buf + p + 1u);
        out->fixups[i].target_idx  = get_u32_le(buf + p + 5u);
        out->fixups[i].callee_prof = get_u64_le(buf + p + 9u);
        p += 17u;
    }
    return true;
}

/* =========================== Pure-Ix Invocation Helper =========================== */

static bool run_ixcc_bytes_fn(const char *label, void (*init_fn)(void), void (*run_fn)(void),
                              void *arena, size_t arena_bytes, size_t stack_budget,
                              const uint8_t *in_bytes, size_t in_len,
                              uint8_t **out_bytes, size_t *out_len) {
    /* Build immortal 0x7F01 boxed input ByteArray directly in its own temp buffer. */
    void *boxed = NULL;
    size_t boxed_map = 0u;
    uint64_t req_word = 1ULL;
    if (in_len > 0u) {
        size_t need = 24u + in_len * 8u;
        boxed_map = (need + 4095u) & ~(size_t)4095u;
        boxed = mmap(NULL, boxed_map, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (boxed == MAP_FAILED) return false;
        uint64_t *w = (uint64_t *)boxed;
        w[0] = IXCC_IMMORTAL_BOXED;
        w[1] = (uint64_t)in_len;
        w[2] = (uint64_t)in_len;
        for (size_t i = 0u; i < in_len; i++) {
            w[3u + i] = ((uint64_t)in_bytes[i] << 1) | 1ULL;
        }
        req_word = (uint64_t)(uintptr_t)boxed;
    }

    uint64_t irc = ixos_call_ixcc_init((uint64_t)(uintptr_t)init_fn,
                                       (uint64_t)(uintptr_t)arena,
                                       (uint64_t)arena_bytes, (uint64_t)stack_budget);
    if (irc != 0ULL) {
        fprintf(stderr, "ixcc-dev (%s): cx_init failed (%" PRIu64 ")\n", label, irc);
        if (boxed) munmap(boxed, boxed_map);
        return false;
    }

    uint64_t args[4] = { req_word, 0ULL, 0ULL, 0ULL };
    uint64_t out_word = 0ULL;
    uint64_t rc = ixos_call_ixcc_pure((uint64_t)(uintptr_t)run_fn,
                                      (uint64_t)(uintptr_t)arena, args, &out_word);
    if (boxed) munmap(boxed, boxed_map);

    if (rc != 0ULL) {
        fprintf(stderr, "ixcc-dev (%s): pure-Ix stop status=%" PRIu64 "\n", label, rc);
        return false;
    }

    if (out_word == 1ULL) {
        *out_bytes = (uint8_t *)malloc(1u);
        *out_len = 0u;
        return true;
    }
    if ((out_word & 1ULL) != 0ULL || out_word == 0ULL) {
        fprintf(stderr, "ixcc-dev (%s): invalid returned ByteArray word 0x%" PRIx64 "\n", label, out_word);
        return false;
    }
    const uint64_t *hw = (const uint64_t *)(uintptr_t)out_word;
    uint64_t tag = (hw[0] >> 16) & 0xFFFFULL;
    size_t sz = (size_t)hw[1];
    uint8_t *res = (uint8_t *)malloc(sz ? sz : 1u);
    if (!res) return false;
    if (tag == IXCC_TAG_BYTE_ARR) {
        if (sz > 0u) memcpy(res, (const uint8_t *)(uintptr_t)(out_word + 24ULL), sz);
    } else if (tag == IXCC_TAG_BOXED_ARR) {
        const uint64_t *src = (const uint64_t *)(uintptr_t)(out_word + 24ULL);
        for (size_t i = 0u; i < sz; i++) res[i] = (uint8_t)((src[i] >> 1) & 0xFFULL);
    } else {
        fprintf(stderr, "ixcc-dev (%s): unexpected array tag 0x%" PRIx64 "\n", label, tag);
        free(res);
        return false;
    }
    *out_bytes = res;
    *out_len = sz;
    return true;
}

/* =========================== Demand-Driven Compilation Graph & Parallel Cache =========================== */

typedef enum {
    UK_COMPILED = 0,
    UK_PRIM_THUNK
} UnitKind;

typedef struct {
    int32_t   ci;         /* canonical compiled unit ci (for dPrj/rPrj, points to blk_ci!) */
    int32_t   src_ci;     /* source constant providing raw bytes & refs (`eq_ci` if `.eq_def`, else `ci`) */
    uint64_t  prof;
    uint32_t  unit_flags; /* base flags | (recMode << 2) | (eqnDef ? 32 : 0) */
    UnitKind  kind;
    /* For UK_PRIM_THUNK: */
    uint32_t  prim_rt_id;
    uint32_t  prim_word_bits;
    uint32_t  prim_arity;
    uint32_t  prim_fn_id;
    uint32_t  prim_text_off;
    /* For UK_COMPILED: */
    uint8_t   l1_key[32];
    uint8_t   th[32];
    bool      th_valid;
    bool      has_obj;
    IxObj     obj;
    uint32_t  n_ref_map;
    uint32_t *ref_map; /* maps canonical refIdx -> original m->refs[old_ridx] */
    /* Prepared UnitReq for worker miss */
    Buf       req_buf;
    /* Linker assignments */
    uint32_t  text_base;
    uint32_t  rodata_base;
    uint32_t *entry_fn_ids;   /* length = obj.n_entries */
    uint32_t *entry_abs_offs; /* length = obj.n_entries */
} CompiledUnit;

/* Hash map `(ci, prof) -> unit_idx` */
typedef struct {
    int32_t  ci;
    uint64_t prof;
    int32_t  val; /* -1 if empty */
} UnitMapSlot;

typedef struct {
    CompiledUnit *units;
    size_t        n_units;
    size_t        cap_units;
    UnitMapSlot  *map;
    size_t        map_cap;
    /* Stats */
    uint64_t      addr_hits;
    uint64_t      template_hits;
    uint64_t      misses;
} CompileGraph;

static void cg_init(CompileGraph *g) {
    memset(g, 0, sizeof(*g));
    g->cap_units = 256u;
    g->units = (CompiledUnit *)calloc(g->cap_units, sizeof(CompiledUnit));
    g->map_cap = 1024u;
    g->map = (UnitMapSlot *)malloc(g->map_cap * sizeof(UnitMapSlot));
    for (size_t i = 0u; i < g->map_cap; i++) g->map[i].val = -1;
}

static uint64_t hash_unit_key(int32_t ci, uint64_t prof) {
    uint64_t h = ((uint64_t)(uint32_t)ci * 0x9E3779B97F4A7C15ULL) ^ (prof * 0xBF58476D1CE4E5B9ULL);
    return h ^ (h >> 30);
}

static int32_t cg_find(const CompileGraph *g, int32_t ci, uint64_t prof) {
    size_t mask = g->map_cap - 1u;
    size_t slot = (size_t)hash_unit_key(ci, prof) & mask;
    while (g->map[slot].val >= 0) {
        if (g->map[slot].ci == ci && g->map[slot].prof == prof) return g->map[slot].val;
        slot = (slot + 1u) & mask;
    }
    return -1;
}

static void cg_rehash(CompileGraph *g) {
    size_t ncap = g->map_cap * 2u;
    UnitMapSlot *nmap = (UnitMapSlot *)malloc(ncap * sizeof(UnitMapSlot));
    for (size_t i = 0u; i < ncap; i++) nmap[i].val = -1;
    size_t mask = ncap - 1u;
    for (size_t i = 0u; i < g->map_cap; i++) {
        if (g->map[i].val >= 0) {
            size_t slot = (size_t)hash_unit_key(g->map[i].ci, g->map[i].prof) & mask;
            while (nmap[slot].val >= 0) slot = (slot + 1u) & mask;
            nmap[slot] = g->map[i];
        }
    }
    free(g->map);
    g->map = nmap;
    g->map_cap = ncap;
}

static int32_t cg_get_or_add(CompileGraph *g, int32_t ci, uint64_t prof, bool *out_added) {
    int32_t existing = cg_find(g, ci, prof);
    if (existing >= 0) { *out_added = false; return existing; }
    if (g->n_units >= g->cap_units) {
        g->cap_units *= 2u;
        g->units = (CompiledUnit *)realloc(g->units, g->cap_units * sizeof(CompiledUnit));
    }
    if (g->n_units * 2u >= g->map_cap) cg_rehash(g);
    int32_t id = (int32_t)g->n_units++;
    memset(&g->units[id], 0, sizeof(CompiledUnit));
    g->units[id].ci = ci;
    g->units[id].prof = prof;
    size_t mask = g->map_cap - 1u;
    size_t slot = (size_t)hash_unit_key(ci, prof) & mask;
    while (g->map[slot].val >= 0) slot = (slot + 1u) & mask;
    g->map[slot].ci = ci;
    g->map[slot].prof = prof;
    g->map[slot].val = id;
    *out_added = true;
    return id;
}

static void compute_l1_key(const uint8_t addr[64], const uint8_t *src_addr,
                           uint64_t prof, uint32_t unit_flags, uint8_t out[32]) {
    uint8_t buf[12 + 4 + 4 + 8 + 64 + 64];
    memcpy(buf, "IXDEV-L1-V1!", 12u);
    put_u32_le(buf + 12u, DEV_ABI_VERSION);
    put_u32_le(buf + 16u, unit_flags);
    for (unsigned i = 0u; i < 8u; i++) buf[20u + i] = (uint8_t)((prof >> (8u * i)) & 0xFFULL);
    memcpy(buf + 28u, addr, 64u);
    size_t total = 92u;
    if (src_addr != NULL) {
        memcpy(buf + 92u, src_addr, 64u);
        total = 156u;
    }
    ixos_blake3_256(buf, total, out);
}

static void cache_obj_path(const char *dir, const uint8_t th[32], char *out, size_t out_sz) {
    char hex[65];
    hex_encode(th, 32u, hex);
    snprintf(out, out_sz, "%s/obj/%s.ixobj", dir, hex);
}

static void cache_addr_path(const char *dir, const uint8_t l1[32], char *out, size_t out_sz) {
    char hex[65];
    hex_encode(l1, 32u, hex);
    snprintf(out, out_sz, "%s/addr/%s.th", dir, hex);
}

static bool write_l1_entry(const char *cache_dir, const uint8_t l1_key[32],
                           const uint8_t th[32], const uint32_t *ref_map, uint32_t n_ref_map,
                           uint64_t uniq) {
    char apath[1024];
    cache_addr_path(cache_dir, l1_key, apath, sizeof(apath));
    Buf b;
    buf_init(&b, 36u + (size_t)n_ref_map * 4u);
    buf_bytes(&b, th, 32u);
    buf_u32(&b, n_ref_map);
    for (uint32_t i = 0u; i < n_ref_map; i++) buf_u32(&b, ref_map[i]);
    bool ok = write_file_atomic(apath, b.data, b.len, uniq);
    buf_free(&b);
    return ok;
}

/* Canonicalize `.ref`/`.prj`/`.str`/`.nat` ref indices inside a single constant record
 * by deterministic AST pre-order first-appearance (`0..n_canon-1`), stripping `c.refs` to 0!
 * This eliminates `Ix.CompileM`'s address-sorted `c.refs` permutation whenever a callee's body
 * changes, making every caller's `templateHash` 100% invariant to callee body edits! */
static uint32_t canon_assign_ref(uint64_t old_ridx, uint32_t n_refs,
                                 int32_t *old_to_new, uint32_t *new_to_old, uint32_t *n_canon) {
    if (old_ridx >= (uint64_t)n_refs) return (uint32_t)old_ridx;
    if (old_to_new[old_ridx] < 0) {
        uint32_t nid = (*n_canon)++;
        old_to_new[old_ridx] = (int32_t)nid;
        new_to_old[nid] = (uint32_t)old_ridx;
    }
    return (uint32_t)old_to_new[old_ridx];
}

static bool canon_expr_pass1(const uint8_t *buf, size_t end, const ConstMeta *m, size_t *pos,
                             int32_t *old_to_new, uint32_t *new_to_old, uint32_t *n_canon,
                             uint8_t *sh_seen) {
    uint32_t pending = 1u;
    while (pending > 0u) {
        pending--;
        uint8_t fl = 0u; uint64_t vl = 0ULL;
        if (!read_tagn4(buf, end, pos, &fl, &vl)) return false;
        switch (fl) {
        case 0: case 1: break;
        case 2: {
            uint64_t ridx = 0ULL;
            if (!read_tagn0(buf, end, pos, &ridx)) return false;
            (void)canon_assign_ref(ridx, m->n_refs, old_to_new, new_to_old, n_canon);
            for (uint64_t i = 0ULL; i < vl; i++) {
                uint64_t u = 0ULL;
                if (!read_tagn0(buf, end, pos, &u)) return false;
            }
            break;
        }
        case 3: {
            uint64_t midx = 0ULL;
            if (!read_tagn0(buf, end, pos, &midx)) return false;
            for (uint64_t i = 0ULL; i < vl; i++) {
                uint64_t u = 0ULL;
                if (!read_tagn0(buf, end, pos, &u)) return false;
            }
            break;
        }
        case 4: {
            uint64_t ti = 0ULL;
            if (!read_tagn0(buf, end, pos, &ti)) return false;
            (void)canon_assign_ref(ti, m->n_refs, old_to_new, new_to_old, n_canon);
            pending += 1u;
            break;
        }
        case 5: case 6:
            (void)canon_assign_ref(vl, m->n_refs, old_to_new, new_to_old, n_canon);
            break;
        case 7: case 8: case 9:
            pending += (uint32_t)(vl + 1ULL);
            break;
        case 10:
            pending += 3u;
            break;
        case 11:
            if (vl < m->n_sharing && !sh_seen[vl]) {
                sh_seen[vl] = 1u;
                size_t sp = m->sharing[vl].off;
                if (!canon_expr_pass1(buf, end, m, &sp, old_to_new, new_to_old, n_canon, sh_seen)) {
                    return false;
                }
            }
            break;
        default: return false;
        }
    }
    return true;
}

static bool canon_expr_rewrite(const uint8_t *buf, size_t end, const ConstMeta *m, size_t *pos,
                               Buf *out, int32_t *old_to_new, uint32_t *new_to_old, uint32_t *n_canon) {
    uint32_t pending = 1u;
    while (pending > 0u) {
        pending--;
        size_t tok0 = *pos;
        uint8_t fl = 0u; uint64_t vl = 0ULL;
        if (!read_tagn4(buf, end, pos, &fl, &vl)) return false;
        switch (fl) {
        case 0: case 1: case 11:
            buf_bytes(out, buf + tok0, *pos - tok0);
            break;
        case 2: {
            uint64_t ridx = 0ULL;
            if (!read_tagn0(buf, end, pos, &ridx)) return false;
            uint32_t nr = canon_assign_ref(ridx, m->n_refs, old_to_new, new_to_old, n_canon);
            size_t u0 = *pos;
            for (uint64_t i = 0ULL; i < vl; i++) {
                uint64_t u = 0ULL;
                if (!read_tagn0(buf, end, pos, &u)) return false;
            }
            buf_tagn4(out, 2u, vl);
            buf_tagn0(out, (uint64_t)nr);
            buf_bytes(out, buf + u0, *pos - u0);
            break;
        }
        case 3: {
            uint64_t midx = 0ULL;
            if (!read_tagn0(buf, end, pos, &midx)) return false;
            for (uint64_t i = 0ULL; i < vl; i++) {
                uint64_t u = 0ULL;
                if (!read_tagn0(buf, end, pos, &u)) return false;
            }
            buf_bytes(out, buf + tok0, *pos - tok0);
            break;
        }
        case 4: {
            uint64_t ti = 0ULL;
            if (!read_tagn0(buf, end, pos, &ti)) return false;
            uint32_t nr = canon_assign_ref(ti, m->n_refs, old_to_new, new_to_old, n_canon);
            buf_tagn4(out, 4u, vl);
            buf_tagn0(out, (uint64_t)nr);
            pending += 1u;
            break;
        }
        case 5: case 6: {
            uint32_t nr = canon_assign_ref(vl, m->n_refs, old_to_new, new_to_old, n_canon);
            buf_tagn4(out, fl, (uint64_t)nr);
            break;
        }
        case 7: case 8: case 9:
            buf_bytes(out, buf + tok0, *pos - tok0);
            pending += (uint32_t)(vl + 1ULL);
            break;
        case 10:
            buf_bytes(out, buf + tok0, *pos - tok0);
            pending += 3u;
            break;
        default: return false;
        }
    }
    return true;
}

static bool canon_def_walk(const uint8_t *buf, size_t end, const ConstMeta *m, size_t *pos,
                           Buf *out, int32_t *old_to_new, uint32_t *new_to_old, uint32_t *n_canon,
                           uint8_t *sh_seen) {
    size_t h0 = *pos;
    if (*pos >= end) return false;
    uint8_t flags = buf[(*pos)++];
    if (((flags >> 4) & 8u) != 0u) {
        if (*pos >= end) return false;
        (*pos)++;
    }
    uint64_t lv = 0ULL;
    if (!read_tagn0(buf, end, pos, &lv)) return false;
    if (out) {
        buf_bytes(out, buf + h0, *pos - h0);
        return canon_expr_rewrite(buf, end, m, pos, out, old_to_new, new_to_old, n_canon) &&
               canon_expr_rewrite(buf, end, m, pos, out, old_to_new, new_to_old, n_canon);
    }
    return canon_expr_pass1(buf, end, m, pos, old_to_new, new_to_old, n_canon, sh_seen) &&
           canon_expr_pass1(buf, end, m, pos, old_to_new, new_to_old, n_canon, sh_seen);
}

static bool canon_recr_walk(const uint8_t *buf, size_t end, const ConstMeta *m, size_t *pos,
                            Buf *out, int32_t *old_to_new, uint32_t *new_to_old, uint32_t *n_canon,
                            uint8_t *sh_seen) {
    size_t h0 = *pos;
    if (*pos >= end) return false;
    (*pos)++;
    uint64_t tmp = 0ULL;
    for (int i = 0; i < 5; i++) if (!read_tagn0(buf, end, pos, &tmp)) return false;
    if (out) {
        buf_bytes(out, buf + h0, *pos - h0);
        if (!canon_expr_rewrite(buf, end, m, pos, out, old_to_new, new_to_old, n_canon)) return false;
    } else {
        if (!canon_expr_pass1(buf, end, m, pos, old_to_new, new_to_old, n_canon, sh_seen)) return false;
    }
    size_t r0 = *pos;
    uint64_t nr = 0ULL;
    if (!read_tagn0(buf, end, pos, &nr)) return false;
    if (out) buf_bytes(out, buf + r0, *pos - r0);
    for (uint64_t i = 0ULL; i < nr; i++) {
        size_t f0 = *pos;
        uint64_t nf = 0ULL;
        if (!read_tagn0(buf, end, pos, &nf)) return false;
        if (out) {
            buf_bytes(out, buf + f0, *pos - f0);
            if (!canon_expr_rewrite(buf, end, m, pos, out, old_to_new, new_to_old, n_canon)) return false;
        } else {
            if (!canon_expr_pass1(buf, end, m, pos, old_to_new, new_to_old, n_canon, sh_seen)) return false;
        }
    }
    return true;
}

static bool canon_ind_walk(const uint8_t *buf, size_t end, const ConstMeta *m, size_t *pos,
                           Buf *out, int32_t *old_to_new, uint32_t *new_to_old, uint32_t *n_canon,
                           uint8_t *sh_seen) {
    size_t h0 = *pos;
    if (*pos >= end) return false;
    (*pos)++;
    uint64_t tmp = 0ULL;
    for (int i = 0; i < 3; i++) if (!read_tagn0(buf, end, pos, &tmp)) return false;
    if (out) {
        buf_bytes(out, buf + h0, *pos - h0);
        if (!canon_expr_rewrite(buf, end, m, pos, out, old_to_new, new_to_old, n_canon)) return false;
    } else {
        if (!canon_expr_pass1(buf, end, m, pos, old_to_new, new_to_old, n_canon, sh_seen)) return false;
    }
    size_t c0 = *pos;
    uint64_t nc = 0ULL;
    if (!read_tagn0(buf, end, pos, &nc)) return false;
    if (out) buf_bytes(out, buf + c0, *pos - c0);
    for (uint64_t i = 0ULL; i < nc; i++) {
        size_t cf0 = *pos;
        if (*pos >= end) return false;
        uint8_t cf = buf[(*pos)++];
        uint64_t clv = 0, cidx = 0, cp = 0, cfld = 0;
        if (!read_tagn0(buf, end, pos, &clv) || !read_tagn0(buf, end, pos, &cidx) ||
            !read_tagn0(buf, end, pos, &cp) || !read_tagn0(buf, end, pos, &cfld)) return false;
        if ((cf & 2u) != 0u) {
            if (*pos + (size_t)cfld > end) return false;
            *pos += (size_t)cfld;
        }
        if (out) {
            buf_bytes(out, buf + cf0, *pos - cf0);
            if (!canon_expr_rewrite(buf, end, m, pos, out, old_to_new, new_to_old, n_canon)) return false;
        } else {
            if (!canon_expr_pass1(buf, end, m, pos, old_to_new, new_to_old, n_canon, sh_seen)) return false;
        }
    }
    return true;
}

static bool canon_const_pass(const uint8_t *buf, size_t end, const ConstMeta *m,
                             Buf *out, int32_t *old_to_new, uint32_t *new_to_old, uint32_t *n_canon,
                             uint8_t *sh_seen) {
    size_t pos = 0u;
    uint8_t flag = 0u; uint64_t val = 0ULL;
    if (!read_tagn4(buf, end, &pos, &flag, &val)) return false;
    if (out) buf_bytes(out, buf, pos);
    if (flag == 0xCu) {
        for (uint64_t i = 0ULL; i < val; i++) {
            if (pos >= end) return false;
            uint8_t tag = buf[pos++];
            if (out) buf_u8(out, tag);
            if (tag == 0u) {
                if (!canon_def_walk(buf, end, m, &pos, out, old_to_new, new_to_old, n_canon, sh_seen)) return false;
            } else if (tag == 1u) {
                if (!canon_ind_walk(buf, end, m, &pos, out, old_to_new, new_to_old, n_canon, sh_seen)) return false;
            } else if (tag == 2u) {
                if (!canon_recr_walk(buf, end, m, &pos, out, old_to_new, new_to_old, n_canon, sh_seen)) return false;
            } else return false;
        }
    } else if (flag == 0xDu) {
        if (val == 0ULL) {
            if (!canon_def_walk(buf, end, m, &pos, out, old_to_new, new_to_old, n_canon, sh_seen)) return false;
        } else if (val == 1ULL) {
            if (!canon_recr_walk(buf, end, m, &pos, out, old_to_new, new_to_old, n_canon, sh_seen)) return false;
        } else if (val == 2ULL || val == 3ULL) {
            size_t h0 = pos;
            if (pos >= end) return false;
            pos++;
            uint64_t lv = 0ULL;
            if (!read_tagn0(buf, end, &pos, &lv)) return false;
            if (out) {
                buf_bytes(out, buf + h0, pos - h0);
                if (!canon_expr_rewrite(buf, end, m, &pos, out, old_to_new, new_to_old, n_canon)) return false;
            } else {
                if (!canon_expr_pass1(buf, end, m, &pos, old_to_new, new_to_old, n_canon, sh_seen)) return false;
            }
        } else {
            /* cPrj/rPrj/iPrj/dPrj: no exprs before sharing */
            if (out) buf_bytes(out, buf + pos, m->refs_count_off - pos);
            return true;
        }
    } else return false;

    /* Sharing section */
    size_t s0 = pos;
    uint64_t n_sh = 0ULL;
    if (!read_tagn0(buf, end, &pos, &n_sh)) return false;
    if (out) buf_bytes(out, buf + s0, pos - s0);
    for (uint64_t i = 0ULL; i < n_sh; i++) {
        if (out) {
            if (!canon_expr_rewrite(buf, end, m, &pos, out, old_to_new, new_to_old, n_canon)) return false;
        } else {
            if (!canon_expr_pass1(buf, end, m, &pos, old_to_new, new_to_old, n_canon, sh_seen)) return false;
        }
    }
    return pos == m->refs_count_off;
}

static bool canonicalize_const_refs(const uint8_t *cdata, size_t clen, const ConstMeta *m,
                                    Buf *out_body, uint32_t **out_ref_map, uint32_t *out_n_canon) {
    int32_t  *old_to_new = (int32_t *)malloc((m->n_refs ? m->n_refs : 1u) * sizeof(int32_t));
    uint32_t *new_to_old = (uint32_t *)calloc(m->n_refs ? m->n_refs : 1u, sizeof(uint32_t));
    uint8_t  *sh_seen    = (uint8_t *)calloc(m->n_sharing ? m->n_sharing : 1u, 1u);
    for (uint32_t i = 0u; i < m->n_refs; i++) old_to_new[i] = -1;
    uint32_t n_canon = 0u;

    bool ok = canon_const_pass(cdata, clen, m, NULL, old_to_new, new_to_old, &n_canon, sh_seen);
    free(sh_seen);
    if (ok) {
        buf_init(out_body, clen - (m->refs_end_off - m->refs_count_off) + 16u);
        ok = canon_const_pass(cdata, clen, m, out_body, old_to_new, new_to_old, &n_canon, NULL);
    }
    free(old_to_new);
    if (!ok) {
        buf_free(out_body);
        free(new_to_old);
        /* Fallback: verbatim strip with identity map */
        buf_init(out_body, clen - (m->refs_end_off - m->refs_count_off) + 4u);
        buf_bytes(out_body, cdata, m->refs_count_off);
        buf_u8(out_body, 0x00u);
        buf_bytes(out_body, cdata + m->refs_end_off, clen - m->refs_end_off);
        uint32_t *id_map = (uint32_t *)malloc((m->n_refs ? m->n_refs : 1u) * sizeof(uint32_t));
        for (uint32_t i = 0u; i < m->n_refs; i++) id_map[i] = i;
        *out_ref_map = id_map;
        *out_n_canon = m->n_refs;
        return true;
    }
    buf_u8(out_body, 0x00u); /* TagN0(0): 0 refs! */
    buf_bytes(out_body, cdata + m->refs_end_off, clen - m->refs_end_off);
    *out_ref_map = new_to_old;
    *out_n_canon = n_canon;
    return true;
}

/* Prepare a unit: check L1 -> L2 cache; on L2 miss, build `UnitReq` ready for parallel worker! */
static bool prepare_unit(IxeEnv *env, const CliOpts *opts, CompileGraph *cg, int32_t uid,
                         bool *out_is_miss) {
    *out_is_miss = false;
    CompiledUnit *u = &cg->units[uid];
    int32_t ci = u->ci;
    uint64_t prof = u->prof;

    /* Check if this target is a built-in primitive (called indirectly / via fnId). */
    uint32_t rt_id = 0u, wbits = 0u, exp_arity = 0xFFFFFFFFu;
    if (match_primitive(env, ci, &rt_id, &wbits, &exp_arity)) {
        CalleeSigC ps = build_callee_sig(env, ci, prof);
        free_callee_sig(&ps);
        if (ps.kind == SIG_PRIM) {
            u->kind = UK_PRIM_THUNK;
            u->prim_rt_id = ps.aux0;
            u->prim_word_bits = ps.aux1;
            u->prim_arity = ps.arity;
            u->has_obj = true;
            return true;
        }
    }

    u->kind = UK_COMPILED;
    size_t eq_rhs_off = 0u;
    int32_t eq_ci = find_valid_eqn_def(env, ci, prof, &eq_rhs_off);
    u->src_ci = (eq_ci >= 0) ? eq_ci : ci;
    uint32_t rec_mode = (eq_ci >= 0) ? 0u : compute_unit_rec_mode(env, ci, prof);
    u->unit_flags = (opts->flags & 3u) | ((rec_mode & 7u) << 2) | (eq_ci >= 0 ? DEV_FLAG_EQN_DEF : 0u);
    compute_l1_key(env->consts[ci].addr, (eq_ci >= 0) ? env->consts[eq_ci].addr : NULL,
                   prof, u->unit_flags, u->l1_key);

    /* 1. Try L1 cache (addr -> templateHash + ref_map -> .ixobj) with ZERO Ixon scanning! */
    if (!opts->no_cache) {
        char apath[1024];
        cache_addr_path(opts->cache_dir, u->l1_key, apath, sizeof(apath));
        uint8_t *th_buf = NULL;
        size_t   th_len = 0u;
        if (read_file_exact(apath, &th_buf, &th_len)) {
            if (th_len >= 36u) {
                uint32_t n_rm = get_u32_le(th_buf + 32u);
                if (th_len == 36u + (size_t)n_rm * 4u) {
                    memcpy(u->th, th_buf, 32u);
                    u->th_valid = true;
                    char opath[1024];
                    cache_obj_path(opts->cache_dir, u->th, opath, sizeof(opath));
                    uint8_t *obuf = NULL;
                    size_t   olen = 0u;
                    if (read_file_exact(opath, &obuf, &olen)) {
                        bool ok = decode_ixobj(obuf, olen, u->unit_flags, &u->obj);
                        free(obuf);
                        if (ok) {
                            u->n_ref_map = n_rm;
                            u->ref_map = (uint32_t *)malloc((n_rm ? n_rm : 1u) * sizeof(uint32_t));
                            for (uint32_t i = 0u; i < n_rm; i++) {
                                u->ref_map[i] = get_u32_le(th_buf + 36u + (size_t)i * 4u);
                            }
                            free(th_buf);
                            u->has_obj = true;
                            cg->addr_hits++;
                            return true;
                        }
                    }
                }
            }
            free(th_buf);
        }
    }

    /* 2. L1 missed: scan source constant metadata, compute `rawBodyWithoutRefs`, `calleeSigs`, `blobs`, & `templateHash`! */
    int32_t sci = u->src_ci;
    if (!ensure_const_meta(env, sci)) {
        fprintf(stderr, "ixcc-dev: failed to scan constant %d\n", sci);
        return false;
    }
    const ConstMeta *m = &env->metas[sci];
    const uint8_t *cdata = env->consts[sci].data;
    size_t clen = env->consts[sci].len;

    /* Compute per-ref call-site universe profiles so polymorphic callees get exact `CalleeSig`s. */
    uint64_t *ref_profs = (uint64_t *)calloc(m->n_refs ? m->n_refs : 1u, sizeof(uint64_t));
    bool     *ref_seen  = (bool *)calloc(m->n_refs ? m->n_refs : 1u, sizeof(bool));
    uint8_t  *sh_seen   = (uint8_t *)calloc(m->n_sharing ? m->n_sharing : 1u, 1u);
    if (eq_ci >= 0) {
        scan_ref_profs_expr(cdata, clen, m, prof, m->typ.off, ref_profs, ref_seen, sh_seen);
        scan_ref_profs_expr(cdata, clen, m, prof, eq_rhs_off, ref_profs, ref_seen, sh_seen);
    } else if (m->kind == CK_DEFN && m->def_kind != 2u) {
        scan_ref_profs_expr(cdata, clen, m, prof, m->typ.off, ref_profs, ref_seen, sh_seen);
        scan_ref_profs_expr(cdata, clen, m, prof, m->val.off, ref_profs, ref_seen, sh_seen);
    } else if (m->kind == CK_RECR) {
        scan_ref_profs_expr(cdata, clen, m, prof, m->typ.off, ref_profs, ref_seen, sh_seen);
        for (uint32_t r = 0u; r < m->rec_n_rules; r++) {
            scan_ref_profs_expr(cdata, clen, m, prof, m->rec_rules[r].off, ref_profs, ref_seen, sh_seen);
        }
    } else if (m->kind == CK_MUTS) {
        for (uint32_t i = 0u; i < m->n_muts; i++) {
            scan_ref_profs_expr(cdata, clen, m, prof, m->muts[i].typ.off, ref_profs, ref_seen, sh_seen);
            if (m->muts[i].mut_kind == 0u && m->muts[i].def_kind != 2u) {
                scan_ref_profs_expr(cdata, clen, m, prof, m->muts[i].val.off, ref_profs, ref_seen, sh_seen);
            } else if (m->muts[i].mut_kind == 2u) {
                for (uint32_t r = 0u; r < m->muts[i].n_rules; r++) {
                    scan_ref_profs_expr(cdata, clen, m, prof, m->muts[i].rules[r].off, ref_profs, ref_seen, sh_seen);
                }
            }
        }
    }
    free(sh_seen);

    /* Build canonicalized `rawBodyWithoutRefs` (ref indices normalized by AST pre-order)! */
    Buf body_no_refs;
    memset(&body_no_refs, 0, sizeof(body_no_refs));
    (void)canonicalize_const_refs(cdata, clen, m, &body_no_refs, &u->ref_map, &u->n_ref_map);

    /* Encode `calleeSigs` and `blobs` in canonical ref order (`0..u->n_ref_map-1`)! */
    Buf sigs_buf, blobs_buf;
    buf_init(&sigs_buf, u->n_ref_map * 52u + 16u);
    buf_init(&blobs_buf, 64u);
    buf_u32(&sigs_buf, u->n_ref_map);

    uint32_t n_blobs = 0u;
    for (uint32_t ni = 0u; ni < u->n_ref_map; ni++) {
        uint32_t oi = u->ref_map[ni];
        if (oi < m->n_refs && m->refs[oi].blob_idx >= 0) n_blobs++;
    }
    buf_u32(&blobs_buf, n_blobs);

    for (uint32_t ni = 0u; ni < u->n_ref_map; ni++) {
        uint32_t oi = u->ref_map[ni];
        if (oi < m->n_refs && m->refs[oi].const_idx >= 0) {
            CalleeSigC cs = build_callee_sig(env, m->refs[oi].const_idx, ref_profs[oi]);
            encode_callee_sig_c(&sigs_buf, &cs);
            free_callee_sig(&cs);
        } else {
            CalleeSigC es;
            memset(&es, 0, sizeof(es));
            es.kind = SIG_ERASED;
            encode_callee_sig_c(&sigs_buf, &es);
            if (oi < m->n_refs && m->refs[oi].blob_idx >= 0) {
                const IxeObj *bo = &env->blobs[m->refs[oi].blob_idx];
                buf_u32(&blobs_buf, ni);
                buf_u32(&blobs_buf, (uint32_t)bo->len);
                buf_bytes(&blobs_buf, bo->data, bo->len);
            }
        }
    }
    free(ref_profs);
    free(ref_seen);

    /* Compute exact `templateHash` matching `IxOS.DevCompiler.Abi.computeTemplateHash`! */
    Buf th_in;
    buf_init(&th_in, 32u + body_no_refs.len + sigs_buf.len + blobs_buf.len);
    buf_bytes(&th_in, "IXDEV-OBJ-V1", 12u);
    buf_u32(&th_in, DEV_ABI_VERSION);
    buf_u32(&th_in, u->unit_flags);
    buf_u64(&th_in, prof);
    buf_u32(&th_in, (uint32_t)body_no_refs.len);
    buf_bytes(&th_in, body_no_refs.data, body_no_refs.len);
    buf_bytes(&th_in, sigs_buf.data, sigs_buf.len);
    buf_bytes(&th_in, blobs_buf.data, blobs_buf.len);
    ixos_blake3_256(th_in.data, th_in.len, u->th);
    u->th_valid = true;
    buf_free(&th_in);

    /* 3. Try L2 cache (`obj/<th64>.ixobj`) — THIS HITS WHEN A CALLEE'S BODY CHANGED! */
    if (!opts->no_cache) {
        char opath[1024];
        cache_obj_path(opts->cache_dir, u->th, opath, sizeof(opath));
        uint8_t *obuf = NULL;
        size_t   olen = 0u;
        if (read_file_exact(opath, &obuf, &olen)) {
            bool ok = decode_ixobj(obuf, olen, u->unit_flags, &u->obj);
            free(obuf);
            if (ok) {
                /* Populate L1 pointer + ref_map atomically so subsequent runs hit L1 immediately! */
                (void)write_l1_entry(opts->cache_dir, u->l1_key, u->th, u->ref_map, u->n_ref_map,
                                     (uint64_t)uid + 1000000ULL);
                buf_free(&body_no_refs);
                buf_free(&sigs_buf);
                buf_free(&blobs_buf);
                u->has_obj = true;
                cg->template_hits++;
                return true;
            }
        }
    }

    /* 4. True cache miss: serialize `UnitReq` for parallel worker (`devCompileUnitRun`)! */
    uint32_t self_arity = 0u;
    uint64_t self_param_mask = 0ULL;
    const ConstMeta *fm = ensure_const_meta(env, ci) ? &env->metas[ci] : m;
    if (fm->kind == CK_CPRJ) {
        CalleeSigC cs = build_callee_sig(env, ci, prof);
        self_arity = cs.arity;
        self_param_mask = cs.aux2; /* bit 0 = isUnboxed! */
        free_callee_sig(&cs);
    } else if (fm->kind == CK_DEFN) {
        CalleeSigC cs = build_callee_sig(env, ci, prof);
        self_arity = cs.arity;
        self_param_mask = cs.param_mask;
        free_callee_sig(&cs);
    }

    buf_init(&u->req_buf, 32u + body_no_refs.len + sigs_buf.len + blobs_buf.len);
    buf_u32(&u->req_buf, u->unit_flags);
    buf_u64(&u->req_buf, prof);
    buf_u32(&u->req_buf, 0u); /* selfSubIdx */
    buf_u32(&u->req_buf, self_arity);
    buf_u64(&u->req_buf, self_param_mask);
    buf_u32(&u->req_buf, (uint32_t)body_no_refs.len);
    buf_bytes(&u->req_buf, body_no_refs.data, body_no_refs.len);
    buf_bytes(&u->req_buf, sigs_buf.data, sigs_buf.len);
    buf_bytes(&u->req_buf, blobs_buf.data, blobs_buf.len);

    buf_free(&body_no_refs);
    buf_free(&sigs_buf);
    buf_free(&blobs_buf);
    cg->misses++;
    *out_is_miss = true;
    return true;
}

/* Parallel worker pool state for compiling a BFS wave of cache misses. */
typedef struct {
    IxeEnv        *env;
    const CliOpts *opts;
    CompileGraph  *cg;
    const int32_t *miss_uids;
    size_t         n_misses;
    size_t         next_idx;
    int            failed;
    uint64_t       seq_base;
} WavePool;

static void *wave_worker_fn(void *raw) {
    WavePool *wp = (WavePool *)raw;
    void *arena = mmap(NULL, (size_t)DEV_WORKER_ARENA_BYTES, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (arena == MAP_FAILED) {
        __sync_lock_test_and_set(&wp->failed, 1);
        return NULL;
    }

    for (;;) {
        size_t i = __sync_fetch_and_add(&wp->next_idx, 1u);
        if (i >= wp->n_misses) break;
        if (__sync_fetch_and_add(&wp->failed, 0) != 0) break;

        int32_t uid = wp->miss_uids[i];
        CompiledUnit *u = &wp->cg->units[uid];
        uint8_t *resp = NULL;
        size_t   resp_len = 0u;
        bool ok = run_ixcc_bytes_fn("dev-unit", devu_cx_init, devu_run,
                                    arena, (size_t)DEV_WORKER_ARENA_BYTES,
                                    (size_t)DEV_WORKER_STACK_BUDGET,
                                    u->req_buf.data, u->req_buf.len,
                                    &resp, &resp_len);
        buf_free(&u->req_buf);
        if (!ok || resp_len < 1u || resp[0] != 0u) {
            const char *nm = wp->env->const_names[u->ci];
            fprintf(stderr, "ixcc-dev: unit compile failed for const %d (%s): ",
                    u->ci, nm ? nm : "<anon>");
            if (resp && resp_len > 1u) {
                (void)fwrite(resp + 1u, 1u, resp_len - 1u, stderr);
            }
            fprintf(stderr, "\n");
            free(resp);
            __sync_lock_test_and_set(&wp->failed, 1);
            break;
        }
        const uint8_t *obj_bytes = resp + 1u;
        size_t         obj_len   = resp_len - 1u;
        if (!decode_ixobj(obj_bytes, obj_len, u->unit_flags, &u->obj)) {
            fprintf(stderr, "ixcc-dev: malformed .ixobj returned for const %d\n", u->ci);
            free(resp);
            __sync_lock_test_and_set(&wp->failed, 1);
            break;
        }
        if (!wp->opts->no_cache) {
            char opath[1024];
            cache_obj_path(wp->opts->cache_dir, u->th, opath, sizeof(opath));
            uint64_t uniq = wp->seq_base + (uint64_t)uid * 2u;
            (void)write_file_atomic(opath, obj_bytes, obj_len, uniq);
            (void)write_l1_entry(wp->opts->cache_dir, u->l1_key, u->th, u->ref_map, u->n_ref_map, uniq + 1u);
        }
        free(resp);
        u->has_obj = true;
    }

    munmap(arena, (size_t)DEV_WORKER_ARENA_BYTES);
    return NULL;
}

static bool run_wave_misses(IxeEnv *env, const CliOpts *opts, CompileGraph *cg,
                            const int32_t *miss_uids, size_t n_misses, uint64_t wave_id) {
    if (n_misses == 0u) return true;
    uint32_t n_threads = opts->jobs;
    if (n_threads > (uint32_t)n_misses) n_threads = (uint32_t)n_misses;
    if (n_threads < 1u) n_threads = 1u;

    WavePool wp = {
        .env = env, .opts = opts, .cg = cg,
        .miss_uids = miss_uids, .n_misses = n_misses,
        .next_idx = 0u, .failed = 0,
        .seq_base = (wave_id + 1ULL) * 10000000ULL + monotonic_us()
    };

    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0 ||
        pthread_attr_setstacksize(&attr, (size_t)DEV_WORKER_STACK_BYTES) != 0) {
        fprintf(stderr, "ixcc-dev: failed to init worker thread stack\n");
        return false;
    }

    pthread_t ths[MAX_WORKERS];
    uint32_t spawned = 0u;
    for (uint32_t t = 0u; t < n_threads; t++) {
        if (pthread_create(&ths[t], &attr, wave_worker_fn, &wp) != 0) {
            fprintf(stderr, "ixcc-dev: pthread_create failed\n");
            __sync_lock_test_and_set(&wp.failed, 1);
            break;
        }
        spawned++;
    }
    pthread_attr_destroy(&attr);
    for (uint32_t t = 0u; t < spawned; t++) {
        (void)pthread_join(ths[t], NULL);
    }
    return wp.failed == 0;
}

/* Resolve a target constant `ci` (which may be a `dPrj`/`rPrj` into a `.muts` block) to
 * `(canonical_unit_ci, expected_sub_idx)`. */
static void canonicalize_target(IxeEnv *env, int32_t target_ci,
                                int32_t *out_unit_ci, uint32_t *out_sub_idx) {
    *out_unit_ci = target_ci;
    *out_sub_idx = 0u;
    if (target_ci < 0 || !ensure_const_meta(env, target_ci)) return;
    const ConstMeta *m = &env->metas[target_ci];
    if ((m->kind == CK_DPRJ || m->kind == CK_RPRJ) && m->prj_blk_ci >= 0) {
        *out_unit_ci = m->prj_blk_ci;
        *out_sub_idx = m->prj_idx;
    }
}

/* =========================== Single-Pass Fast Linker & D20 Dispatch =========================== */

typedef struct {
    uint32_t fn_id;
    uint32_t text_off;
    uint32_t arity;
} FnEntry;

typedef struct {
    uint32_t patch_off;
    uint32_t target_fn_idx;
    uint32_t kind; /* 0 = call, 1 = jmp, 2 = jcc */
} DispPatch;

/* Emit D20-compliant balanced binary search tree for `ixdev_dispatch(rdi = fn_id, rsi = argv)`.
 * Uses ONLY direct `cmp/jb/ja/je/jmp/call` (ZERO indirect branches!). */
static void emit_dispatch_leaf(Buf *code, const FnEntry *f) {
    uint32_t k = f->arity;
    if (k == 0u) {
        /* jmp rel32 f->text_off */
        buf_u8(code, 0xE9u);
        int32_t disp = (int32_t)((int64_t)f->text_off - (int64_t)(code->len + 4u));
        buf_u32(code, (uint32_t)disp);
        return;
    }
    /* mov r10, rsi (49 89 F2) */
    buf_u8(code, 0x49u); buf_u8(code, 0x89u); buf_u8(code, 0xF2u);

    if (k <= 6u) {
        /* Load argv[0..k-1] from [r10 + 8*i] into rdi, rsi, rdx, rcx, r8, r9, then `jmp rel32`! */
        static const uint8_t reg_load_rex[6] = { 0x49u, 0x49u, 0x49u, 0x49u, 0x4Du, 0x4Du };
        static const uint8_t reg_load_mod[6] = { 0x7Au, 0x72u, 0x52u, 0x4Au, 0x42u, 0x4Au };
        /* Wait: ModRM disp8 with rm=r10 (2):
           rdi(7): 01 111 010 = 0x7A (49 8B 7A disp8)
           rsi(6): 01 110 010 = 0x72 (49 8B 72 disp8)
           rdx(2): 01 010 010 = 0x52 (49 8B 52 disp8)
           rcx(1): 01 001 010 = 0x4A (49 8B 4A disp8)
           r8 (0): 01 000 010 = 0x42 (4D 8B 42 disp8)
           r9 (1): 01 001 010 = 0x4A (4D 8B 4A disp8) */
        for (uint32_t i = 0u; i < k; i++) {
            buf_u8(code, reg_load_rex[i]);
            buf_u8(code, 0x8Bu);
            buf_u8(code, reg_load_mod[i]);
            buf_u8(code, (uint8_t)(i * 8u));
        }
        buf_u8(code, 0xE9u);
        int32_t disp = (int32_t)((int64_t)f->text_off - (int64_t)(code->len + 4u));
        buf_u32(code, (uint32_t)disp);
        return;
    }

    /* k > 6: push rbp; mov rbp, rsp; align; push argv[k-1..6]; load rdi..r9; call f; leave; ret */
    buf_u8(code, 0x55u);                                     /* push rbp */
    buf_u8(code, 0x48u); buf_u8(code, 0x89u); buf_u8(code, 0xE5u); /* mov rbp, rsp */
    uint32_t extra = k - 6u;
    if (extra & 1u) {
        /* sub rsp, 8 (48 83 EC 08) */
        buf_u8(code, 0x48u); buf_u8(code, 0x83u); buf_u8(code, 0xECu); buf_u8(code, 0x08u);
    }
    for (uint32_t i = k; i > 6u; i--) {
        uint32_t off = (i - 1u) * 8u;
        /* mov rax, [r10 + off32] (49 8B 82 disp32); push rax (50) */
        buf_u8(code, 0x49u); buf_u8(code, 0x8Bu); buf_u8(code, 0x82u);
        buf_u32(code, off);
        buf_u8(code, 0x50u);
    }
    static const uint8_t reg_load_rex[6] = { 0x49u, 0x49u, 0x49u, 0x49u, 0x4Du, 0x4Du };
    static const uint8_t reg_load_mod[6] = { 0x7Au, 0x72u, 0x52u, 0x4Au, 0x42u, 0x4Au };
    for (uint32_t i = 0u; i < 6u; i++) {
        buf_u8(code, reg_load_rex[i]);
        buf_u8(code, 0x8Bu);
        buf_u8(code, reg_load_mod[i]);
        buf_u8(code, (uint8_t)(i * 8u));
    }
    buf_u8(code, 0xE8u); /* call rel32 */
    int32_t disp = (int32_t)((int64_t)f->text_off - (int64_t)(code->len + 4u));
    buf_u32(code, (uint32_t)disp);
    /* mov rsp, rbp (48 89 EC); pop rbp (5D); ret (C3) */
    buf_u8(code, 0x48u); buf_u8(code, 0x89u); buf_u8(code, 0xECu);
    buf_u8(code, 0x5Du);
    buf_u8(code, 0xC3u);
}

static void emit_dispatch_tree(Buf *code, const FnEntry *fns, size_t lo, size_t hi,
                               uint32_t trap_off) {
    if (lo >= hi) {
        buf_u8(code, 0xE9u);
        int32_t disp = (int32_t)((int64_t)trap_off - (int64_t)(code->len + 4u));
        buf_u32(code, (uint32_t)disp);
        return;
    }
    if (hi - lo == 1u) {
        /* cmp rdi, imm32 (48 81 FF imm32); jne trap; <leaf> */
        buf_u8(code, 0x48u); buf_u8(code, 0x81u); buf_u8(code, 0xFFu);
        buf_u32(code, fns[lo].fn_id);
        buf_u8(code, 0x0Fu); buf_u8(code, 0x85u); /* jne rel32 */
        int32_t tdisp = (int32_t)((int64_t)trap_off - (int64_t)(code->len + 4u));
        buf_u32(code, (uint32_t)tdisp);
        emit_dispatch_leaf(code, &fns[lo]);
        return;
    }
    size_t mid = lo + ((hi - lo) >> 1);
    /* cmp rdi, fns[mid].fn_id */
    buf_u8(code, 0x48u); buf_u8(code, 0x81u); buf_u8(code, 0xFFu);
    buf_u32(code, fns[mid].fn_id);
    /* jb left_lbl (0F 82 rel32) */
    buf_u8(code, 0x0Fu); buf_u8(code, 0x82u);
    size_t jb_patch = code->len;
    buf_u32(code, 0u);
    /* ja right_lbl (0F 87 rel32) */
    buf_u8(code, 0x0Fu); buf_u8(code, 0x87u);
    size_t ja_patch = code->len;
    buf_u32(code, 0u);
    /* Equal -> leaf(mid) */
    emit_dispatch_leaf(code, &fns[mid]);
    /* Left subtree */
    size_t left_off = code->len;
    put_i32_le(code->data + jb_patch, (int32_t)((int64_t)left_off - (int64_t)(jb_patch + 4u)));
    emit_dispatch_tree(code, fns, lo, mid, trap_off);
    /* Right subtree */
    size_t right_off = code->len;
    put_i32_le(code->data + ja_patch, (int32_t)((int64_t)right_off - (int64_t)(ja_patch + 4u)));
    emit_dispatch_tree(code, fns, mid + 1u, hi, trap_off);
}

/* Emit SysV root wrapper (`cx_<root>` & `cx_<root>.placed`):
 *   rdi = region, rsi..r9 = tagged/placed args a0..a4
 *   returns: rax = 0 (status ok; unwind returns non-zero in rax, 0 in rdx), rdx = result word. */
static uint32_t emit_root_wrapper(Buf *code, uint32_t target_off, uint32_t mat_ret_off) {
    buf_align(code, 16u, 0x90u);
    uint32_t wrap_off = (uint32_t)code->len;
    /* push rbx, rbp, r12, r13, r14, r15 (6 pushes -> rsp % 16 == 8) */
    buf_u8(code, 0x53u);
    buf_u8(code, 0x55u);
    buf_u8(code, 0x41u); buf_u8(code, 0x54u);
    buf_u8(code, 0x41u); buf_u8(code, 0x55u);
    buf_u8(code, 0x41u); buf_u8(code, 0x56u);
    buf_u8(code, 0x41u); buf_u8(code, 0x57u);
    /* lea r15, [rdi + 64] (4C 8D 7F 40) */
    buf_u8(code, 0x4Cu); buf_u8(code, 0x8Du); buf_u8(code, 0x7Fu); buf_u8(code, 0x40u);
    /* mov [r15 - 64], rsp (49 89 67 C0) — exact unwind checkpoint matching `ixdev_unwind`! */
    buf_u8(code, 0x49u); buf_u8(code, 0x89u); buf_u8(code, 0x67u); buf_u8(code, 0xC0u);
    /* sub rsp, 8 (48 83 EC 08) -> rsp % 16 == 0 before `call`! */
    buf_u8(code, 0x48u); buf_u8(code, 0x83u); buf_u8(code, 0xECu); buf_u8(code, 0x08u);
    /* Shift args: rdi=rsi, rsi=rdx, rdx=rcx, rcx=r8, r8=r9 */
    buf_u8(code, 0x48u); buf_u8(code, 0x89u); buf_u8(code, 0xF7u); /* mov rdi, rsi */
    buf_u8(code, 0x48u); buf_u8(code, 0x89u); buf_u8(code, 0xD6u); /* mov rsi, rdx */
    buf_u8(code, 0x48u); buf_u8(code, 0x89u); buf_u8(code, 0xCAu); /* mov rdx, rcx */
    buf_u8(code, 0x4Cu); buf_u8(code, 0x89u); buf_u8(code, 0xC1u); /* mov rcx, r8  */
    buf_u8(code, 0x4Du); buf_u8(code, 0x89u); buf_u8(code, 0xC8u); /* mov r8,  r9  */
    /* call target_off */
    buf_u8(code, 0xE8u);
    int32_t disp = (int32_t)((int64_t)target_off - (int64_t)(code->len + 4u));
    buf_u32(code, (uint32_t)disp);
    /* mov rdi, rax (48 89 C7); call ixdev_materialize_ret */
    buf_u8(code, 0x48u); buf_u8(code, 0x89u); buf_u8(code, 0xC7u);
    buf_u8(code, 0xE8u);
    int32_t mdisp = (int32_t)((int64_t)mat_ret_off - (int64_t)(code->len + 4u));
    buf_u32(code, (uint32_t)mdisp);
    /* mov rdx, rax (48 89 C2); xor eax, eax (31 C0) */
    buf_u8(code, 0x48u); buf_u8(code, 0x89u); buf_u8(code, 0xC2u);
    buf_u8(code, 0x31u); buf_u8(code, 0xC0u);
    /* add rsp, 8 (48 83 C4 08); pop r15, r14, r13, r12, rbp, rbx; ret */
    buf_u8(code, 0x48u); buf_u8(code, 0x83u); buf_u8(code, 0xC4u); buf_u8(code, 0x08u);
    buf_u8(code, 0x41u); buf_u8(code, 0x5Fu);
    buf_u8(code, 0x41u); buf_u8(code, 0x5Eu);
    buf_u8(code, 0x41u); buf_u8(code, 0x5Du);
    buf_u8(code, 0x41u); buf_u8(code, 0x5Cu);
    buf_u8(code, 0x5Du);
    buf_u8(code, 0x5Bu);
    buf_u8(code, 0xC3u);
    return wrap_off;
}

typedef struct {
    uint32_t offset;
    uint32_t sym_kind; /* 0 = ixos_yield, 1 = ixos_slab_alloc */
} ExtReloc;

typedef struct {
    char    *name;
    uint32_t offset;
} ExportSym;

static void clean_symbol_name(const char *root_name, char *out, size_t out_sz) {
    char clean[256];
    size_t j = 0u;
    for (size_t i = 0u; root_name[i] != '\0' && j + 1u < sizeof(clean); i++) {
        char c = root_name[i];
        bool ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                  (c >= '0' && c <= '9') || c == '_';
        clean[j++] = ok ? c : '_';
    }
    clean[j] = '\0';
    if (strcmp(clean, "init") == 0) {
        snprintf(out, out_sz, "cx_root_init");
    } else {
        snprintf(out, out_sz, "cx_%s", clean);
    }
}

/* Emit canonical 8-section ELF64 `.o` matching `IxCC.X86.ELF.write` & `StageExe.parseObjectClean`! */
static void build_elf64_object(const uint8_t root_addr[64],
                               const uint8_t *text, size_t text_len,
                               const ExportSym *exports, size_t n_exports,
                               const ExtReloc *relocs, size_t n_relocs,
                               Buf *out_elf) {
    bool has_yield = false, has_slab = false;
    for (size_t i = 0u; i < n_relocs; i++) {
        if (relocs[i].sym_kind == 0u) has_yield = true;
        else has_slab = true;
    }

    /* Build .strtab */
    Buf strtab;
    buf_init(&strtab, 512u);
    buf_u8(&strtab, 0u);
    uint32_t *exp_str_offs = (uint32_t *)malloc((n_exports ? n_exports : 1u) * sizeof(uint32_t));
    for (size_t i = 0u; i < n_exports; i++) {
        exp_str_offs[i] = (uint32_t)strtab.len;
        buf_bytes(&strtab, exports[i].name, strlen(exports[i].name) + 1u);
    }
    uint32_t yield_sym_idx = 0u, slab_sym_idx = 0u;
    uint32_t yield_str_off = 0u, slab_str_off = 0u;
    uint32_t next_sym_idx = 2u + (uint32_t)n_exports;
    if (has_yield) {
        yield_sym_idx = next_sym_idx++;
        yield_str_off = (uint32_t)strtab.len;
        buf_bytes(&strtab, "ixos_yield", 11u);
    }
    if (has_slab) {
        slab_sym_idx = next_sym_idx++;
        slab_str_off = (uint32_t)strtab.len;
        buf_bytes(&strtab, "ixos_slab_alloc", 16u);
    }

    /* Build .symtab: [0]=null, [1]=.text section, [2..]=global exports, then undef externs */
    Buf symtab;
    buf_init(&symtab, (size_t)next_sym_idx * 24u);
    buf_zeros(&symtab, 24u); /* nullSymbol */
    /* textSectionSymbol */
    buf_u32(&symtab, 0u); buf_u8(&symtab, 0x03u); buf_u8(&symtab, 0u); buf_u16(&symtab, 1u);
    buf_u64(&symtab, 0ULL); buf_u64(&symtab, 0ULL);
    for (size_t i = 0u; i < n_exports; i++) {
        buf_u32(&symtab, exp_str_offs[i]);
        buf_u8(&symtab, 0x12u); /* STB_GLOBAL | STT_FUNC */
        buf_u8(&symtab, 0u);
        buf_u16(&symtab, 1u);   /* .text */
        buf_u64(&symtab, (uint64_t)exports[i].offset);
        buf_u64(&symtab, (uint64_t)(text_len - exports[i].offset));
    }
    if (has_yield) {
        buf_u32(&symtab, yield_str_off); buf_u8(&symtab, 0x12u); buf_u8(&symtab, 0u); buf_u16(&symtab, 0u);
        buf_u64(&symtab, 0ULL); buf_u64(&symtab, 0ULL);
    }
    if (has_slab) {
        buf_u32(&symtab, slab_str_off); buf_u8(&symtab, 0x12u); buf_u8(&symtab, 0u); buf_u16(&symtab, 0u);
        buf_u64(&symtab, 0ULL); buf_u64(&symtab, 0ULL);
    }
    free(exp_str_offs);

    /* Build .rela.text */
    Buf rela;
    buf_init(&rela, n_relocs * 24u + 16u);
    for (size_t i = 0u; i < n_relocs; i++) {
        uint32_t sidx = (relocs[i].sym_kind == 0u) ? yield_sym_idx : slab_sym_idx;
        buf_u64(&rela, (uint64_t)relocs[i].offset);
        buf_u64(&rela, ((uint64_t)sidx << 32) | 4ULL); /* R_X86_64_PLT32 */
        buf_u64(&rela, (uint64_t)(int64_t)-4);
    }

    /* Build .note.ixcc (exact `IxCC.X86.ELF.provenanceNote (.ixir2 root)`) */
    Buf note;
    buf_init(&note, 128u);
    const char *dom = "ixcc/x86-object-provenance/1";
    uint32_t name_sz = 5u;  /* "IXCC\0" */
    uint32_t desc_sz = 29u + 1u + 64u; /* 94B */
    buf_u32(&note, name_sz);
    buf_u32(&note, desc_sz);
    buf_u32(&note, 0x43495801u);
    buf_bytes(&note, "IXCC\0\0\0\0", 8u);
    buf_bytes(&note, dom, 29u); /* includes NUL */
    buf_u8(&note, 1u);          /* RootKind.ixir2 */
    buf_bytes(&note, root_addr, 64u);
    buf_align(&note, 4u, 0u);   /* 94 -> 96 bytes */

    /* Build .shstrtab (exact 7 section names) */
    Buf shstr;
    buf_init(&shstr, 128u);
    buf_u8(&shstr, 0u);
    uint32_t sh_text = (uint32_t)shstr.len; buf_bytes(&shstr, ".text", 6u);
    uint32_t sh_rela = (uint32_t)shstr.len; buf_bytes(&shstr, ".rela.text", 11u);
    uint32_t sh_note = (uint32_t)shstr.len; buf_bytes(&shstr, ".note.ixcc", 11u);
    uint32_t sh_sym  = (uint32_t)shstr.len; buf_bytes(&shstr, ".symtab", 8u);
    uint32_t sh_str  = (uint32_t)shstr.len; buf_bytes(&shstr, ".strtab", 8u);
    uint32_t sh_gnu  = (uint32_t)shstr.len; buf_bytes(&shstr, ".note.GNU-stack", 16u);
    uint32_t sh_shst = (uint32_t)shstr.len; buf_bytes(&shstr, ".shstrtab", 10u);

    size_t text_off  = 64u;
    size_t rela_off  = (text_off + text_len + 7u) & ~(size_t)7u;
    size_t note_off  = (rela_off + rela.len + 3u) & ~(size_t)3u;
    size_t sym_off   = (note_off + note.len + 7u) & ~(size_t)7u;
    size_t str_off   = sym_off + symtab.len;
    size_t shstr_off = str_off + strtab.len;
    size_t shdrs_off = (shstr_off + shstr.len + 7u) & ~(size_t)7u;

    buf_init(out_elf, shdrs_off + 8u * 64u + 16u);
    /* ELF64 header */
    static const uint8_t e_ident[16] = { 0x7F,'E','L','F', 2, 1, 1, 0, 0,0,0,0,0,0,0,0 };
    buf_bytes(out_elf, e_ident, 16u);
    buf_u16(out_elf, 1u);  /* ET_REL */
    buf_u16(out_elf, 62u); /* EM_X86_64 */
    buf_u32(out_elf, 1u);  /* EV_CURRENT */
    buf_u64(out_elf, 0ULL);
    buf_u64(out_elf, 0ULL);
    buf_u64(out_elf, (uint64_t)shdrs_off);
    buf_u32(out_elf, 0u);
    buf_u16(out_elf, 64u);
    buf_u16(out_elf, 0u);
    buf_u16(out_elf, 0u);
    buf_u16(out_elf, 64u);
    buf_u16(out_elf, 8u);
    buf_u16(out_elf, 7u);

    buf_pad_to(out_elf, text_off, 0u);  buf_bytes(out_elf, text, text_len);
    buf_pad_to(out_elf, rela_off, 0u);  buf_bytes(out_elf, rela.data, rela.len);
    buf_pad_to(out_elf, note_off, 0u);  buf_bytes(out_elf, note.data, note.len);
    buf_pad_to(out_elf, sym_off, 0u);   buf_bytes(out_elf, symtab.data, symtab.len);
    buf_pad_to(out_elf, str_off, 0u);   buf_bytes(out_elf, strtab.data, strtab.len);
    buf_pad_to(out_elf, shstr_off, 0u); buf_bytes(out_elf, shstr.data, shstr.len);
    buf_pad_to(out_elf, shdrs_off, 0u);

    /* [0] NULL */
    buf_zeros(out_elf, 64u);
    /* [1] .text */
    buf_u32(out_elf, sh_text); buf_u32(out_elf, 1u); buf_u64(out_elf, 6ULL); buf_u64(out_elf, 0ULL);
    buf_u64(out_elf, text_off); buf_u64(out_elf, text_len); buf_u32(out_elf, 0u); buf_u32(out_elf, 0u);
    buf_u64(out_elf, 16ULL); buf_u64(out_elf, 0ULL);
    /* [2] .rela.text */
    buf_u32(out_elf, sh_rela); buf_u32(out_elf, 4u); buf_u64(out_elf, 0ULL); buf_u64(out_elf, 0ULL);
    buf_u64(out_elf, rela_off); buf_u64(out_elf, rela.len); buf_u32(out_elf, 4u); buf_u32(out_elf, 1u);
    buf_u64(out_elf, 8ULL); buf_u64(out_elf, 24ULL);
    /* [3] .note.ixcc */
    buf_u32(out_elf, sh_note); buf_u32(out_elf, 7u); buf_u64(out_elf, 0ULL); buf_u64(out_elf, 0ULL);
    buf_u64(out_elf, note_off); buf_u64(out_elf, note.len); buf_u32(out_elf, 0u); buf_u32(out_elf, 0u);
    buf_u64(out_elf, 4ULL); buf_u64(out_elf, 0ULL);
    /* [4] .symtab */
    buf_u32(out_elf, sh_sym); buf_u32(out_elf, 2u); buf_u64(out_elf, 0ULL); buf_u64(out_elf, 0ULL);
    buf_u64(out_elf, sym_off); buf_u64(out_elf, symtab.len); buf_u32(out_elf, 5u); buf_u32(out_elf, 2u);
    buf_u64(out_elf, 8ULL); buf_u64(out_elf, 24ULL);
    /* [5] .strtab */
    buf_u32(out_elf, sh_str); buf_u32(out_elf, 3u); buf_u64(out_elf, 0ULL); buf_u64(out_elf, 0ULL);
    buf_u64(out_elf, str_off); buf_u64(out_elf, strtab.len); buf_u32(out_elf, 0u); buf_u32(out_elf, 0u);
    buf_u64(out_elf, 1ULL); buf_u64(out_elf, 0ULL);
    /* [6] .note.GNU-stack */
    buf_u32(out_elf, sh_gnu); buf_u32(out_elf, 1u); buf_u64(out_elf, 0ULL); buf_u64(out_elf, 0ULL);
    buf_u64(out_elf, shstr_off); buf_u64(out_elf, 0ULL); buf_u32(out_elf, 0u); buf_u32(out_elf, 0u);
    buf_u64(out_elf, 1ULL); buf_u64(out_elf, 0ULL);
    /* [7] .shstrtab */
    buf_u32(out_elf, sh_shst); buf_u32(out_elf, 3u); buf_u64(out_elf, 0ULL); buf_u64(out_elf, 0ULL);
    buf_u64(out_elf, shstr_off); buf_u64(out_elf, shstr.len); buf_u32(out_elf, 0u); buf_u32(out_elf, 0u);
    buf_u64(out_elf, 1ULL); buf_u64(out_elf, 0ULL);

    buf_free(&strtab);
    buf_free(&symtab);
    buf_free(&rela);
    buf_free(&note);
    buf_free(&shstr);
}

/* Classify root 0's return type (`0 = Nat/UInt*`, `1 = enum` with `enum_ctors`) for `--exe`. */
static void classify_root_result(IxeEnv *env, int32_t root_ci,
                                 uint8_t *out_res_kind, uint32_t *out_enum_ctors) {
    *out_res_kind = 0u;
    *out_enum_ctors = 0u;
    if (!ensure_const_meta(env, root_ci)) return;
    const ConstMeta *m = &env->metas[root_ci];
    const uint8_t *buf = env->consts[root_ci].data;
    size_t end = env->consts[root_ci].len;
    Span typ_span = m->typ;
    if (m->kind == CK_DPRJ && ensure_const_meta(env, m->prj_blk_ci)) {
        int32_t blk_ci = m->prj_blk_ci;
        uint32_t pidx = m->prj_idx;
        const ConstMeta *bm = &env->metas[blk_ci];
        if (bm->kind == CK_MUTS && pidx < bm->n_muts) {
            m = bm;
            buf = env->consts[blk_ci].data;
            end = env->consts[blk_ci].len;
            typ_span = bm->muts[pidx].typ;
        }
    }
    uint32_t k = 0u, t = 0u; uint64_t mk = 0ULL; size_t ret_off = 0u;
    extract_telescope_mask(env, buf, end, m, 0ULL, typ_span, 9u, &k, &t, &mk, &ret_off);

    size_t p = ret_off;
    for (int g = 0; g < 16; g++) {
        uint8_t fl = 0u; uint64_t vl = 0ULL;
        if (!read_tagn4(buf, end, &p, &fl, &vl)) return;
        if (fl == 11u && vl < m->n_sharing) { p = m->sharing[vl].off; continue; }
        if (fl == 7u) { /* app spine -> inspect head */ continue; }
        if (fl != 2u) return;
        uint64_t ridx = 0ULL;
        if (!read_tagn0(buf, end, &p, &ridx) || ridx >= m->n_refs) return;
        int32_t rci = m->refs[ridx].const_idx;
        if (rci < 0) return;
        if (rci == env->nat_ind_ci) { *out_res_kind = 0u; return; }
        if (rci == env->bool_ind_ci) { *out_res_kind = 1u; *out_enum_ctors = 2u; return; }
        const char *nm = env->const_names[rci];
        if (nm && (strcmp(nm, "Nat") == 0 || strcmp(nm, "UInt8") == 0 ||
                   strcmp(nm, "UInt16") == 0 || strcmp(nm, "UInt32") == 0 ||
                   strcmp(nm, "UInt64") == 0 || strcmp(nm, "Char") == 0)) {
            *out_res_kind = 0u;
            return;
        }
        if (nm && strcmp(nm, "Bool") == 0) {
            *out_res_kind = 1u; *out_enum_ctors = 2u;
            return;
        }
        if (ensure_const_meta(env, rci) && env->metas[rci].kind == CK_IPRJ) {
            int32_t blk_ci = env->metas[rci].prj_blk_ci;
            uint32_t midx = env->metas[rci].prj_idx;
            if (ensure_const_meta(env, blk_ci) && midx < env->metas[blk_ci].n_muts) {
                const MutMemberMeta *im = &env->metas[blk_ci].muts[midx];
                if (im->mut_kind == 1u && im->n_ctors > 0u) {
                    bool all_zero_fields = true;
                    for (uint32_t c = 0u; c < im->n_ctors; c++) {
                        if (im->ctors[c].fields != 0u) { all_zero_fields = false; break; }
                    }
                    if (all_zero_fields) {
                        *out_res_kind = 1u;
                        *out_enum_ctors = im->n_ctors;
                        return;
                    }
                }
            }
        }
        return;
    }
}

/* Resolve `--root` arguments against the indexed `.ixe`. */
typedef struct {
    int32_t ci;
    char   *name;
} ResolvedRoot;

static bool resolve_roots(const IxeEnv *env, const CliOpts *opts,
                          ResolvedRoot *out_roots, size_t *out_n) {
    *out_n = 0u;
    if (opts->n_roots == 0u) {
        /* Try 'entry', then `main_addr` */
        for (size_t i = 0u; i < env->n_named; i++) {
            if (strcmp(env->named_full[i], "entry") == 0 && env->named_rank[i] >= 0) {
                out_roots[0].ci = env->named_rank[i];
                out_roots[0].name = strdup("entry");
                *out_n = 1u;
                return true;
            }
        }
        if (env->has_main) {
            int32_t ci = bsearch_obj(env->consts, env->n_consts, env->main_addr);
            if (ci >= 0) {
                out_roots[0].ci = ci;
                out_roots[0].name = strdup("main");
                *out_n = 1u;
                return true;
            }
        }
        fprintf(stderr, "ixcc-dev: no --root given and neither 'entry' nor 'main' found\n");
        return false;
    }

    for (size_t r = 0u; r < opts->n_roots; r++) {
        const char *spec = opts->roots[r];
        const char *eq = strchr(spec, '=');
        if (eq) {
            size_t nlen = (size_t)(eq - spec);
            uint8_t addr[64];
            if (nlen == 0u || !parse_hex_bytes(eq + 1, strlen(eq + 1), addr, 64u)) {
                fprintf(stderr, "ixcc-dev: invalid --root '%s'\n", spec);
                return false;
            }
            int32_t ci = bsearch_obj(env->consts, env->n_consts, addr);
            if (ci < 0) {
                fprintf(stderr, "ixcc-dev: root address in '%s' not found\n", spec);
                return false;
            }
            char *nm = (char *)malloc(nlen + 1u);
            memcpy(nm, spec, nlen); nm[nlen] = '\0';
            out_roots[*out_n].ci = ci;
            out_roots[*out_n].name = nm;
            (*out_n)++;
        } else {
            uint8_t addr[64];
            if (strlen(spec) == 128u && parse_hex_bytes(spec, 128u, addr, 64u)) {
                int32_t ci = bsearch_obj(env->consts, env->n_consts, addr);
                if (ci < 0) {
                    fprintf(stderr, "ixcc-dev: root address '%s' not found\n", spec);
                    return false;
                }
                char nm[32];
                snprintf(nm, sizeof(nm), "root%zu", *out_n);
                out_roots[*out_n].ci = ci;
                out_roots[*out_n].name = strdup(nm);
                (*out_n)++;
            } else {
                int32_t found = -1;
                for (size_t i = 0u; i < env->n_named; i++) {
                    if (strcmp(env->named_full[i], spec) == 0 && env->named_rank[i] >= 0) {
                        found = env->named_rank[i];
                        break;
                    }
                }
                if (found < 0) {
                    fprintf(stderr, "ixcc-dev: root '%s' not found in .ixe metadata\n", spec);
                    return false;
                }
                out_roots[*out_n].ci = found;
                out_roots[*out_n].name = strdup(spec);
                (*out_n)++;
            }
        }
    }
    return true;
}

/* =========================== StagePack / StageExe Helpers =========================== */

static bool invoke_stage_tail_and_elf(const char *stage_name,
                                      void (*init_fn)(void), void (*run_fn)(void),
                                      const uint8_t *tail, size_t tail_len,
                                      const uint8_t *elf, size_t elf_len,
                                      bool emit_stats,
                                      uint8_t **out_payload, size_t *out_payload_len) {
    Buf req;
    buf_init(&req, tail_len + elf_len + 32u);
    buf_leb128(&req, (uint64_t)tail_len);
    buf_bytes(&req, tail, tail_len);
    buf_leb128(&req, (uint64_t)elf_len);
    buf_bytes(&req, elf, elf_len);

    void *arena = mmap(NULL, (size_t)STAGE_ARENA_BYTES, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (arena == MAP_FAILED) {
        buf_free(&req);
        return false;
    }

    uint8_t *resp = NULL;
    size_t   resp_len = 0u;
    bool ok = run_ixcc_bytes_fn(stage_name, init_fn, run_fn,
                                arena, (size_t)STAGE_ARENA_BYTES, (size_t)(256ULL * 1024ULL * 1024ULL),
                                req.data, req.len, &resp, &resp_len);
    munmap(arena, (size_t)STAGE_ARENA_BYTES);
    buf_free(&req);
    if (!ok || resp_len < 5u) {
        free(resp);
        return false;
    }
    uint8_t status = resp[0];
    uint32_t msg_len = get_u32_le(resp + 1u);
    if (5u + (size_t)msg_len > resp_len) {
        free(resp);
        return false;
    }
    if (status != 0u) {
        fprintf(stderr, "ixcc-dev (%s): ", stage_name);
        if (msg_len > 0u) (void)fwrite(resp + 5u, 1u, msg_len, stderr);
        fprintf(stderr, "\n");
        free(resp);
        return false;
    }
    if (emit_stats && msg_len > 0u) {
        (void)fwrite(resp + 5u, 1u, msg_len, stdout);
        fprintf(stdout, "\n");
    }
    size_t plen = resp_len - 5u - (size_t)msg_len;
    uint8_t *pl = (uint8_t *)malloc(plen ? plen : 1u);
    if (plen > 0u) memcpy(pl, resp + 5u + msg_len, plen);
    free(resp);
    *out_payload = pl;
    *out_payload_len = plen;
    return true;
}

/* =========================== Main Pipeline =========================== */

int main(int argc, char **argv) {
    CliOpts opts;
    int prc = parse_cli(argc, argv, &opts);
    if (prc == -1) return 0;
    if (prc != 0)  return prc;

    uint64_t t_start = monotonic_us();

    /* Ensure cache directories exist */
    if (!opts.no_cache) {
        char d_obj[1024], d_addr[1024];
        snprintf(d_obj, sizeof(d_obj), "%s/obj", opts.cache_dir);
        snprintf(d_addr, sizeof(d_addr), "%s/addr", opts.cache_dir);
        if (!mkdir_p(d_obj) || !mkdir_p(d_addr)) {
            fprintf(stderr, "ixcc-dev: warning: cannot create cache dir '%s', running --no-cache\n",
                    opts.cache_dir);
            opts.no_cache = true;
        }
    }

    /* 1. Fast mmap index of `.ixe` */
    IxeEnv env;
    if (!index_ixe_file(opts.in_path, &env)) {
        return 1;
    }
    ResolvedRoot roots[MAX_ROOTS];
    size_t n_roots = 0u;
    if (!resolve_roots(&env, &opts, roots, &n_roots)) {
        return 1;
    }
    uint64_t t_indexed = monotonic_us();

    /* 2. Demand-driven BFS compilation + two-level content cache */
    CompileGraph cg;
    cg_init(&cg);

    size_t wave_cap = 256u;
    int32_t *cur_wave  = (int32_t *)malloc(wave_cap * sizeof(int32_t));
    int32_t *next_wave = (int32_t *)malloc(wave_cap * sizeof(int32_t));
    int32_t *miss_uids = (int32_t *)malloc(wave_cap * sizeof(int32_t));
    size_t cur_n = 0u;

    int32_t  root_unit_ids[MAX_ROOTS];
    uint32_t root_sub_idxs[MAX_ROOTS];
    for (size_t r = 0u; r < n_roots; r++) {
        int32_t uci = -1; uint32_t sidx = 0u;
        canonicalize_target(&env, roots[r].ci, &uci, &sidx);
        bool added = false;
        int32_t uid = cg_get_or_add(&cg, uci, 0ULL, &added);
        root_unit_ids[r] = uid;
        root_sub_idxs[r] = sidx;
        if (added) {
            if (cur_n >= wave_cap) {
                wave_cap *= 2u;
                cur_wave  = (int32_t *)realloc(cur_wave, wave_cap * sizeof(int32_t));
                next_wave = (int32_t *)realloc(next_wave, wave_cap * sizeof(int32_t));
                miss_uids = (int32_t *)realloc(miss_uids, wave_cap * sizeof(int32_t));
            }
            cur_wave[cur_n++] = uid;
        }
    }

    uint64_t wave_id = 0ULL;
    while (cur_n > 0u) {
        size_t n_miss = 0u;
        for (size_t i = 0u; i < cur_n; i++) {
            bool is_miss = false;
            if (!prepare_unit(&env, &opts, &cg, cur_wave[i], &is_miss)) {
                return 1;
            }
            if (is_miss) {
                if (n_miss >= wave_cap) {
                    wave_cap *= 2u;
                    cur_wave  = (int32_t *)realloc(cur_wave, wave_cap * sizeof(int32_t));
                    next_wave = (int32_t *)realloc(next_wave, wave_cap * sizeof(int32_t));
                    miss_uids = (int32_t *)realloc(miss_uids, wave_cap * sizeof(int32_t));
                }
                miss_uids[n_miss++] = cur_wave[i];
            }
        }

        if (n_miss > 0u) {
            if (!run_wave_misses(&env, &opts, &cg, miss_uids, n_miss, wave_id)) {
                return 1;
            }
        }

        /* Collect next BFS wave directly from `fixups[]` of all units finished in `cur_wave`! */
        size_t next_n = 0u;
        for (size_t i = 0u; i < cur_n; i++) {
            int32_t uid = cur_wave[i];
            if (cg.units[uid].kind != UK_COMPILED) continue;
            int32_t sci = cg.units[uid].src_ci;
            if (!ensure_const_meta(&env, sci)) return 1;
            const ConstMeta *m = &env.metas[sci];
            /* Copy stable heap pointers BEFORE `cg_get_or_add` (which may `realloc(cg.units)`)! */
            const IxObjFixup *fixups    = cg.units[uid].obj.fixups;
            uint32_t          n_fixups  = cg.units[uid].obj.n_fixups;
            const uint32_t   *ref_map   = cg.units[uid].ref_map;
            uint32_t          n_ref_map = cg.units[uid].n_ref_map;
            for (uint32_t f = 0u; f < n_fixups; f++) {
                uint8_t fk = fixups[f].kind;
                if (fk == FIX_CALL_REF || fk == FIX_JMP_REF || fk == FIX_FNID_REF) {
                    uint32_t cridx = fixups[f].target_idx;
                    uint32_t ridx = (cridx < n_ref_map) ? ref_map[cridx] : cridx;
                    if (ridx >= m->n_refs) {
                        fprintf(stderr, "ixcc-dev: ref index %u (canon %u) out of range in const %d\n", ridx, cridx, sci);
                        return 1;
                    }
                    int32_t target_ci = m->refs[ridx].const_idx;
                    if (target_ci < 0) continue;
                    int32_t t_uci = -1; uint32_t t_sidx = 0u;
                    canonicalize_target(&env, target_ci, &t_uci, &t_sidx);
                    bool added = false;
                    int32_t t_uid = cg_get_or_add(&cg, t_uci, fixups[f].callee_prof, &added);
                    if (added) {
                        if (next_n >= wave_cap) {
                            wave_cap *= 2u;
                            cur_wave  = (int32_t *)realloc(cur_wave, wave_cap * sizeof(int32_t));
                            next_wave = (int32_t *)realloc(next_wave, wave_cap * sizeof(int32_t));
                            miss_uids = (int32_t *)realloc(miss_uids, wave_cap * sizeof(int32_t));
                        }
                        next_wave[next_n++] = t_uid;
                    }
                }
            }
        }

        int32_t *tmp = cur_wave; cur_wave = next_wave; next_wave = tmp;
        cur_n = next_n;
        wave_id++;
    }
    free(cur_wave);
    free(next_wave);
    free(miss_uids);
    uint64_t t_compiled = monotonic_us();

    /* 3. Single-pass fast linker! */
    Buf text;
    buf_init(&text, IXDEV_RT_TEXT_LEN + cg.n_units * 1024u + 8192u);
    buf_bytes(&text, IXDEV_RT_TEXT, IXDEV_RT_TEXT_LEN);

    uint32_t rt_offsets[IXDEV_RT_COUNT];
    memcpy(rt_offsets, IXDEV_RT_OFFSETS, sizeof(rt_offsets));

    ExtReloc *ext_relocs = NULL;
    size_t n_ext_relocs = 0u, cap_ext_relocs = 0u;
    #define ADD_EXT_RELOC(OFF, KIND) do { \
        if (n_ext_relocs >= cap_ext_relocs) { \
            cap_ext_relocs = cap_ext_relocs ? cap_ext_relocs * 2u : 64u; \
            ext_relocs = (ExtReloc *)realloc(ext_relocs, cap_ext_relocs * sizeof(ExtReloc)); \
        } \
        ext_relocs[n_ext_relocs].offset = (OFF); \
        ext_relocs[n_ext_relocs].sym_kind = (KIND); \
        n_ext_relocs++; \
    } while (0)

    /* Configure `--ixos-slab` vs normal bump slow path in `IXDEV_RT_TEXT`! */
    bool use_slab = (opts.flags & DEV_FLAG_IXOS_SLAB) != 0u;
    if (use_slab) {
        rt_offsets[RT_ALLOC_SLOW] = IXDEV_RT_ALLOC_SLAB_OFF;
        for (size_t i = 0u; i < IXDEV_RT_ALLOC_SLOW_PATCHES_COUNT; i++) {
            uint32_t off = IXDEV_RT_ALLOC_SLOW_PATCHES[i].offset;
            int32_t addend = IXDEV_RT_ALLOC_SLOW_PATCHES[i].addend;
            int32_t disp = (int32_t)((int64_t)IXDEV_RT_ALLOC_SLAB_OFF + (int64_t)addend - (int64_t)off);
            put_i32_le(text.data + off, disp);
        }
        for (size_t i = 0u; i < IXDEV_RT_SLAB_PATCHES_COUNT; i++) {
            uint32_t off = IXDEV_RT_SLAB_PATCHES[i].offset;
            put_u32_le(text.data + off, 0u);
            ADD_EXT_RELOC(off, 1u); /* ixos_slab_alloc */
        }
    } else {
        /* Patch dead `ixos_slab_alloc` reference in `ixdev_alloc_slow_slab` to `ixdev_unwind` so `.rela.text` is 0! */
        for (size_t i = 0u; i < IXDEV_RT_SLAB_PATCHES_COUNT; i++) {
            uint32_t off = IXDEV_RT_SLAB_PATCHES[i].offset;
            int32_t addend = IXDEV_RT_SLAB_PATCHES[i].addend;
            int32_t disp = (int32_t)((int64_t)IXDEV_RT_UNWIND_OFF + (int64_t)addend - (int64_t)off);
            put_i32_le(text.data + off, disp);
        }
    }

    /* Emit primitive thunks & unit `.text`s, building the global `fn_entries[]` table! */
    size_t fn_cap = cg.n_units * 2u + 32u;
    FnEntry *fn_entries = (FnEntry *)malloc(fn_cap * sizeof(FnEntry));
    size_t n_fns = 0u;
    uint32_t next_fn_id = 1u;

    for (size_t uid = 0u; uid < cg.n_units; uid++) {
        CompiledUnit *u = &cg.units[uid];
        if (u->kind == UK_PRIM_THUNK) {
            uint32_t target_rt_off = (u->prim_rt_id < IXDEV_RT_COUNT) ? rt_offsets[u->prim_rt_id] : IXDEV_RT_OFFSETS[RT_TRAP];
            if (u->prim_word_bits == 0u) {
                u->prim_text_off = target_rt_off;
            } else {
                buf_align(&text, 16u, 0x90u);
                u->prim_text_off = (uint32_t)text.len;
                if (u->prim_arity == 1u) {
                    /* mov rsi, rdi (48 89 FE); mov edi, bits (BF imm32); jmp target */
                    buf_u8(&text, 0x48u); buf_u8(&text, 0x89u); buf_u8(&text, 0xFEu);
                    buf_u8(&text, 0xBFu); buf_u32(&text, u->prim_word_bits);
                } else {
                    /* mov rdx, rsi (48 89 F2); mov rsi, rdi (48 89 FE); mov edi, bits (BF imm32); jmp target */
                    buf_u8(&text, 0x48u); buf_u8(&text, 0x89u); buf_u8(&text, 0xF2u);
                    buf_u8(&text, 0x48u); buf_u8(&text, 0x89u); buf_u8(&text, 0xFEu);
                    buf_u8(&text, 0xBFu); buf_u32(&text, u->prim_word_bits);
                }
                buf_u8(&text, 0xE9u);
                int32_t disp = (int32_t)((int64_t)target_rt_off - (int64_t)(text.len + 4u));
                buf_u32(&text, (uint32_t)disp);
            }
            u->prim_fn_id = next_fn_id++;
            if (n_fns >= fn_cap) {
                fn_cap *= 2u;
                fn_entries = (FnEntry *)realloc(fn_entries, fn_cap * sizeof(FnEntry));
            }
            fn_entries[n_fns].fn_id    = u->prim_fn_id;
            fn_entries[n_fns].text_off = u->prim_text_off;
            fn_entries[n_fns].arity    = u->prim_arity;
            n_fns++;
        } else {
            buf_align(&text, 16u, 0x90u);
            u->text_base = (uint32_t)text.len;
            buf_bytes(&text, u->obj.text, u->obj.text_len);
            u->entry_fn_ids   = (uint32_t *)malloc((u->obj.n_entries ? u->obj.n_entries : 1u) * sizeof(uint32_t));
            u->entry_abs_offs = (uint32_t *)malloc((u->obj.n_entries ? u->obj.n_entries : 1u) * sizeof(uint32_t));
            for (uint32_t e = 0u; e < u->obj.n_entries; e++) {
                u->entry_abs_offs[e] = u->text_base + u->obj.entries[e].text_off;
                u->entry_fn_ids[e]   = next_fn_id++;
                if (n_fns >= fn_cap) {
                    fn_cap *= 2u;
                    fn_entries = (FnEntry *)realloc(fn_entries, fn_cap * sizeof(FnEntry));
                }
                fn_entries[n_fns].fn_id    = u->entry_fn_ids[e];
                fn_entries[n_fns].text_off = u->entry_abs_offs[e];
                fn_entries[n_fns].arity    = u->obj.entries[e].arity;
                n_fns++;
            }
        }
    }

    /* Synthesize D20 balanced binary-search `ixdev_dispatch` & patch runtime calls to it! */
    buf_align(&text, 16u, 0x90u);
    uint32_t dispatch_off = (uint32_t)text.len;
    emit_dispatch_tree(&text, fn_entries, 0u, n_fns, rt_offsets[RT_TRAP]);
    free(fn_entries);
    for (size_t i = 0u; i < IXDEV_RT_DISPATCH_PATCHES_COUNT; i++) {
        uint32_t off = IXDEV_RT_DISPATCH_PATCHES[i].offset;
        int32_t addend = IXDEV_RT_DISPATCH_PATCHES[i].addend;
        int32_t disp = (int32_t)((int64_t)dispatch_off + (int64_t)addend - (int64_t)off);
        put_i32_le(text.data + off, disp);
    }

    /* Emit SysV root wrappers & collect ELF exported symbols (`cx_init`, `cx_drop`, `cx_<root>`, `cx_<root>.placed`). */
    ExportSym exports[2 + MAX_ROOTS * 2u];
    size_t n_exports = 0u;
    exports[n_exports].name = strdup("cx_init");
    exports[n_exports].offset = IXDEV_RT_CX_INIT_OFF;
    n_exports++;
    exports[n_exports].name = strdup("cx_drop");
    exports[n_exports].offset = IXDEV_RT_CX_DROP_OFF;
    n_exports++;

    uint32_t root0_arity = 0u;
    char     root0_base_sym[300];
    root0_base_sym[0] = '\0';

    for (size_t r = 0u; r < n_roots; r++) {
        CompiledUnit *ru = &cg.units[root_unit_ids[r]];
        uint32_t target_off = 0u;
        uint32_t arity = 0u;
        if (ru->kind == UK_PRIM_THUNK) {
            target_off = ru->prim_text_off;
            arity = ru->prim_arity;
        } else {
            bool found_ent = false;
            for (uint32_t e = 0u; e < ru->obj.n_entries; e++) {
                if (ru->obj.entries[e].is_local == 0u &&
                    ru->obj.entries[e].sub_idx == root_sub_idxs[r]) {
                    target_off = ru->entry_abs_offs[e];
                    arity = ru->obj.entries[e].arity;
                    found_ent = true;
                    break;
                }
            }
            if (!found_ent && ru->obj.n_entries > 0u) {
                target_off = ru->entry_abs_offs[0];
                arity = ru->obj.entries[0].arity;
            }
        }
        uint32_t wrap_off = emit_root_wrapper(&text, target_off, IXDEV_RT_MAT_RET_OFF);
        char base_sym[300], placed_sym[320];
        clean_symbol_name(roots[r].name, base_sym, sizeof(base_sym));
        snprintf(placed_sym, sizeof(placed_sym), "%s.placed", base_sym);
        if (r == 0u) {
            root0_arity = arity;
            snprintf(root0_base_sym, sizeof(root0_base_sym), "%s", base_sym);
        }
        exports[n_exports].name = strdup(base_sym);
        exports[n_exports].offset = wrap_off;
        n_exports++;
        exports[n_exports].name = strdup(placed_sym);
        exports[n_exports].offset = wrap_off;
        n_exports++;
    }

    /* Append all unit `.rodata` (8-byte aligned at end of `.text`, zero relocations!). */
    for (size_t uid = 0u; uid < cg.n_units; uid++) {
        CompiledUnit *u = &cg.units[uid];
        if (u->kind == UK_COMPILED && u->obj.rodata_len > 0u) {
            buf_align(&text, 8u, 0u);
            u->rodata_base = (uint32_t)text.len;
            buf_bytes(&text, u->obj.rodata, u->obj.rodata_len);
        }
    }

    /* Patch ALL `UnitFixup`s across all compiled units in ONE linear pass! */
    for (size_t uid = 0u; uid < cg.n_units; uid++) {
        CompiledUnit *u = &cg.units[uid];
        if (u->kind != UK_COMPILED) continue;
        const ConstMeta *m = &env.metas[u->src_ci];
        /* Count public entries (`is_local == 0`) for exact `fixLocalFnId` matching. */
        uint32_t n_pub = 0u;
        for (uint32_t e = 0u; e < u->obj.n_entries; e++) {
            if (u->obj.entries[e].is_local == 0u) n_pub++;
        }
        for (uint32_t f = 0u; f < u->obj.n_fixups; f++) {
            const IxObjFixup *fx = &u->obj.fixups[f];
            uint32_t p_off = u->text_base + fx->patch_off;
            if (p_off + 4u > text.len) {
                fprintf(stderr, "ixcc-dev: fixup patch out of range\n");
                return 1;
            }
            switch (fx->kind) {
            case FIX_CALL_REF:
            case FIX_JMP_REF:
            case FIX_FNID_REF: {
                uint32_t cridx = fx->target_idx;
                uint32_t ridx = (cridx < u->n_ref_map) ? u->ref_map[cridx] : cridx;
                if (ridx >= m->n_refs) {
                    fprintf(stderr, "ixcc-dev: bad ref fixup index\n");
                    return 1;
                }
                int32_t target_ci = m->refs[ridx].const_idx;
                int32_t t_uci = -1; uint32_t t_sidx = 0u;
                canonicalize_target(&env, target_ci, &t_uci, &t_sidx);
                int32_t t_uid = cg_find(&cg, t_uci, fx->callee_prof);
                if (t_uid < 0) {
                    fprintf(stderr, "ixcc-dev: unresolved ref target const %d\n", target_ci);
                    return 1;
                }
                const CompiledUnit *tu = &cg.units[t_uid];
                uint32_t t_off = 0u, t_fnid = 0u;
                if (tu->kind == UK_PRIM_THUNK) {
                    t_off = tu->prim_text_off;
                    t_fnid = tu->prim_fn_id;
                } else {
                    bool found = false;
                    for (uint32_t e = 0u; e < tu->obj.n_entries; e++) {
                        if (tu->obj.entries[e].is_local == 0u &&
                            tu->obj.entries[e].sub_idx == t_sidx) {
                            t_off = tu->entry_abs_offs[e];
                            t_fnid = tu->entry_fn_ids[e];
                            found = true;
                            break;
                        }
                    }
                    if (!found && tu->obj.n_entries > 0u) {
                        t_off = tu->entry_abs_offs[0];
                        t_fnid = tu->entry_fn_ids[0];
                    }
                }
                if (fx->kind == FIX_FNID_REF) {
                    put_u32_le(text.data + p_off, t_fnid);
                } else {
                    int32_t disp = (int32_t)((int64_t)t_off - (int64_t)(p_off + 4u));
                    put_i32_le(text.data + p_off, disp);
                }
                break;
            }
            case FIX_LOCAL_FNID: {
                uint32_t tidx = fx->target_idx;
                uint32_t fnid = 0u;
                if (tidx < n_pub) {
                    uint32_t seen_pub = 0u;
                    for (uint32_t e = 0u; e < u->obj.n_entries; e++) {
                        if (u->obj.entries[e].is_local == 0u) {
                            if (seen_pub == tidx) { fnid = u->entry_fn_ids[e]; break; }
                            seen_pub++;
                        }
                    }
                } else {
                    for (uint32_t e = 0u; e < u->obj.n_entries; e++) {
                        if (u->obj.entries[e].is_local == 1u &&
                            u->obj.entries[e].sub_idx == tidx) {
                            fnid = u->entry_fn_ids[e];
                            break;
                        }
                    }
                }
                put_u32_le(text.data + p_off, fnid);
                break;
            }
            case FIX_RODATA_REL: {
                uint32_t target_ro = u->rodata_base + fx->target_idx;
                int32_t disp = (int32_t)((int64_t)target_ro - (int64_t)(p_off + 4u));
                put_i32_le(text.data + p_off, disp);
                break;
            }
            case FIX_RT_CALL:
            case FIX_RT_JMP: {
                uint32_t rtid = fx->target_idx;
                if (rtid == RT_IXOS_YIELD) {
                    put_u32_le(text.data + p_off, 0u);
                    ADD_EXT_RELOC(p_off, 0u);
                } else if (rtid == RT_IXOS_SLAB_ALLOC) {
                    put_u32_le(text.data + p_off, 0u);
                    ADD_EXT_RELOC(p_off, 1u);
                } else if (rtid < IXDEV_RT_COUNT) {
                    int32_t disp = (int32_t)((int64_t)rt_offsets[rtid] - (int64_t)(p_off + 4u));
                    put_i32_le(text.data + p_off, disp);
                } else {
                    fprintf(stderr, "ixcc-dev: invalid rtId %u\n", rtid);
                    return 1;
                }
                break;
            }
            default:
                fprintf(stderr, "ixcc-dev: unknown fixup kind %u\n", fx->kind);
                return 1;
            }
        }
    }

    /* Emit canonical 8-section ELF64 `.o` */
    Buf elf_obj;
    build_elf64_object(env.root_addr, text.data, text.len,
                       exports, n_exports, ext_relocs, n_ext_relocs, &elf_obj);
    uint64_t t_linked = monotonic_us();

    /* 4. Write `-o`, `--ixsip`, and/or `--exe` */
    const char *primary_out = opts.obj_path;
    size_t primary_bytes = elf_obj.len;

    if (opts.obj_path) {
        if (!write_file_all(opts.obj_path, elf_obj.data, elf_obj.len, false)) {
            return 2;
        }
    }

    if (opts.ixsip_path) {
        Buf pack_tail;
        buf_init(&pack_tail, 256u);
        if (opts.has_pack_opts) {
            buf_u16(&pack_tail, (uint16_t)opts.n_entries);
            for (size_t i = 0u; i < opts.n_entries; i++) {
                buf_u16(&pack_tail, (uint16_t)opts.entries[i].sym_len);
                buf_bytes(&pack_tail, opts.entries[i].sym, opts.entries[i].sym_len);
                buf_bytes(&pack_tail, opts.entries[i].digest, 32u);
                buf_u8(&pack_tail, opts.entries[i].kind);
            }
            size_t ilen = opts.init_sym ? strlen(opts.init_sym) : 0u;
            buf_u16(&pack_tail, (uint16_t)ilen);
            buf_bytes(&pack_tail, opts.init_sym, ilen);
            buf_u32(&pack_tail, opts.min_stack);
        }
        uint8_t *sip = NULL;
        size_t   sip_len = 0u;
        if (!invoke_stage_tail_and_elf("pack", st30_cx_init, st30_run,
                                       pack_tail.data, pack_tail.len,
                                       elf_obj.data, elf_obj.len, opts.stats,
                                       &sip, &sip_len)) {
            return 1;
        }
        buf_free(&pack_tail);
        if (!write_file_all(opts.ixsip_path, sip, sip_len, false)) {
            free(sip);
            return 2;
        }
        primary_out = opts.ixsip_path;
        primary_bytes = sip_len;
        free(sip);
    }

    if (opts.exe_path) {
        uint8_t res_kind = 0u;
        uint32_t enum_ctors = 0u;
        classify_root_result(&env, roots[0].ci, &res_kind, &enum_ctors);
        char root_sym[340];
        uint8_t exe_kind = 0u;
        uint8_t exe_arity = (uint8_t)root0_arity;
        if (opts.stdin_mode) {
            exe_kind = 1u; /* StageExe `Bytes` shell (passes List UInt8 -> auto-converted by `ixdev_rt.c`!) */
            exe_arity = 1u;
            snprintf(root_sym, sizeof(root_sym), "%s", root0_base_sym);
        } else {
            exe_kind = 0u; /* StageExe `CellsCode` shell (passes tagged/placed BigNat words!) */
            snprintf(root_sym, sizeof(root_sym), "%s.placed", root0_base_sym);
        }
        size_t slen = strlen(root_sym);
        Buf exe_tail;
        buf_init(&exe_tail, 32u + slen);
        buf_u64(&exe_tail, opts.exe_stack);
        buf_u64(&exe_tail, opts.exe_region);
        buf_u8(&exe_tail, exe_kind);
        buf_u8(&exe_tail, exe_arity);
        buf_u8(&exe_tail, res_kind);
        buf_u32(&exe_tail, enum_ctors);
        buf_u32(&exe_tail, (uint32_t)slen);
        buf_bytes(&exe_tail, root_sym, slen);

        uint8_t *exe = NULL;
        size_t   exe_len = 0u;
        if (!invoke_stage_tail_and_elf("exe", st31_cx_init, st31_run,
                                       exe_tail.data, exe_tail.len,
                                       elf_obj.data, elf_obj.len, opts.stats,
                                       &exe, &exe_len)) {
            return 1;
        }
        buf_free(&exe_tail);
        if (!write_file_all(opts.exe_path, exe, exe_len, true)) {
            free(exe);
            return 2;
        }
        primary_out = opts.exe_path;
        primary_bytes = exe_len;
        free(exe);
    }

    uint64_t t_end = monotonic_us();
    if (opts.stats) {
        uint64_t d_idx = t_indexed - t_start;
        uint64_t d_cmp = t_compiled - t_indexed;
        uint64_t d_lnk = t_linked - t_compiled;
        uint64_t d_emt = t_end - t_linked;
        uint64_t d_tot = t_end - t_start;
        fprintf(stdout,
                "ixcc-dev: units=%zu (addrHits=%" PRIu64 " templateHits=%" PRIu64 " misses=%" PRIu64 ") "
                "text=%zuB out=%s (%zuB) "
                "[index=%" PRIu64 ".%" PRIu64 "ms compile=%" PRIu64 ".%" PRIu64 "ms "
                "link=%" PRIu64 ".%" PRIu64 "ms emit=%" PRIu64 ".%" PRIu64 "ms "
                "total=%" PRIu64 ".%" PRIu64 "ms]\n",
                cg.n_units, cg.addr_hits, cg.template_hits, cg.misses,
                text.len, primary_out ? primary_out : "<none>", primary_bytes,
                d_idx / 1000ULL, (d_idx % 1000ULL) / 100ULL,
                d_cmp / 1000ULL, (d_cmp % 1000ULL) / 100ULL,
                d_lnk / 1000ULL, (d_lnk % 1000ULL) / 100ULL,
                d_emt / 1000ULL, (d_emt % 1000ULL) / 100ULL,
                d_tot / 1000ULL, (d_tot % 1000ULL) / 100ULL);
        fflush(stdout);
    }

    buf_free(&elf_obj);
    buf_free(&text);
    free(ext_relocs);
    for (size_t i = 0u; i < n_exports; i++) free(exports[i].name);
    return 0;
}

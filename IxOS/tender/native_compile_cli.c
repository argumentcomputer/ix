/*
 * Self-Hosted Zero-Libc CLI for `ixos-compile-native`
 *
 * 100% static, zero-libc, zero-Lean-runtime drop-in replacement for
 * `IxOS/.lake/build/bin/ixos-compile` (`pack`, `elf`, `inspect`).
 *
 * All ELF64 -> `.ixsip` packaging, structural validation, `.ixsip` decoding,
 * and standalone static Linux ELF64 emission run inside the pure-Ix,
 * zero-`NatLib`, replay-verified `IxCC`-compiled `compile_core.o`
 * (`cx_IxOS_NativeCompile_nativeCompileRun.placed`, zero undefined symbols).
 *
 * This thin freestanding C11 wrapper handles only:
 *   - CLI flag parsing (exact parity with `IxOSCompile/Main.lean` + `--no-init`),
 *   - raw Linux file I/O (`open`/`fstat`/`read`/`write`/`fchmod`/`close`),
 *   - marshaling the request envelope into an immortal boxed `0x7F01` `ByteArray`
 *     cell in its own `mmap`,
 *   - invoking `cx_init` + `cx_IxOS_NativeCompile_nativeCompileRun.placed` on a
 *     64 MiB worker thread stack with a 1 GiB `MAP_NORESERVE` bump arena,
 *   - decoding the returned `0x7F01` or `0x7F02` `ByteArray` response envelope.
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
#include <unistd.h>

/* Trampoline entry points from `trampoline.S`. */
extern uint64_t ixos_call_ixcc_init(uint64_t fn, uint64_t region,
                                    uint64_t size, uint64_t budget);
extern uint64_t ixos_call_ixcc_pure(uint64_t fn, uint64_t region,
                                    const uint64_t args[4], uint64_t *out_word);

/* Exported IxCC entry points from `compile_core.o` (`IxOS.NativeCompile`). */
extern void ixos_compile_cx_init(void) __asm__("cx_init");
extern void ixos_compile_run(void)
    __asm__("cx_IxOS_NativeCompile_nativeCompileRun.placed");

/* ========================= Constants & Envelope Tags ========================= */

#define COMPILE_ARENA_BYTES   (1024ULL * 1024ULL * 1024ULL) /* 1 GiB MAP_NORESERVE */
#define COMPILE_STACK_SIZE    (64ULL * 1024ULL * 1024ULL)   /* 64 MiB worker stack */
#define COMPILE_STACK_BUDGET  (60ULL * 1024ULL * 1024ULL)   /* 60 MiB IxCC budget  */

#define COMPILE_CMD_PACK      0u
#define COMPILE_CMD_ELF       1u
#define COMPILE_CMD_INSPECT   2u

#define COMPILE_FLAG_NO_INIT  1u
#define COMPILE_FLAG_WANT_ELF 2u

#define ENTRY_KIND_PURE       0u
#define ENTRY_KIND_MONADIC    1u
#define ENTRY_KIND_STEP       2u
#define ENTRY_KIND_ACTOR      3u
#define ENTRY_KIND_AUTO_ADDR  0x80u

#define PARAM_KIND_WORD       0u
#define PARAM_KIND_FROZEN     1u
#define PARAM_KIND_OWNED      2u
#define PARAM_KIND_CHAN_SEND  3u
#define PARAM_KIND_CHAN_RECV  4u

#define ISA_BASE              0u
#define ISA_SSE42             1u
#define ISA_AVX2              2u
#define ISA_SCALAR            3u

#define POLICY_IMMORTAL       0u
#define POLICY_ZERO_RC        1u
#define POLICY_PLAIN_RC       2u

#define IXCC_TAG_BOXED_ARRAY  0x7F01ULL
#define IXCC_TAG_BYTE_ARRAY   0x7F02ULL
#define IXCC_SCAN_BOXED_ARRAY 0xFFULL
#define IXCC_SCAN_BYTE_ARRAY  0x00ULL
#define IXCC_IMMORTAL_RC      0x80000000ULL

#define IXOS_SYS_FCHMOD       91L

/* ========================= Dynamic Byte Buffer ========================= */

typedef struct {
    uint8_t *data;
    size_t   len;
    size_t   cap;
} ByteBuf;

static bool bb_reserve(ByteBuf *b, size_t extra) {
    if (extra > SIZE_MAX - b->len) return false;
    size_t need = b->len + extra;
    if (need <= b->cap) return true;
    size_t nc = (b->cap == 0u) ? 4096u : b->cap;
    while (nc < need) {
        if (nc > SIZE_MAX / 2u) {
            nc = need;
            break;
        }
        nc *= 2u;
    }
    uint8_t *nd = (uint8_t *)realloc(b->data, nc);
    if (!nd) return false;
    b->data = nd;
    b->cap  = nc;
    return true;
}

static bool bb_push_u8(ByteBuf *b, uint8_t v) {
    if (!bb_reserve(b, 1u)) return false;
    b->data[b->len++] = v;
    return true;
}

static bool bb_push_u32_le(ByteBuf *b, uint32_t v) {
    if (!bb_reserve(b, 4u)) return false;
    b->data[b->len++] = (uint8_t)(v & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 8) & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 16) & 0xFFu);
    b->data[b->len++] = (uint8_t)((v >> 24) & 0xFFu);
    return true;
}

static bool bb_push_u64_le(ByteBuf *b, uint64_t v) {
    return bb_push_u32_le(b, (uint32_t)(v & 0xFFFFFFFFULL)) &&
           bb_push_u32_le(b, (uint32_t)(v >> 32));
}

static bool bb_push_bytes(ByteBuf *b, const void *src, size_t n) {
    if (n == 0u) return true;
    if (!bb_reserve(b, n)) return false;
    memcpy(b->data + b->len, src, n);
    b->len += n;
    return true;
}

static uint32_t read_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

/* ========================= Raw File I/O Helpers ========================= */

static bool read_entire_file(const char *path, uint8_t **out_buf, size_t *out_len) {
    int fd = open(path, O_RDONLY, 0);
    if (fd < 0) {
        fprintf(stderr, "error: failed to open '%s': %s\n", path, strerror(errno));
        return false;
    }

    struct stat st;
    if (fstat(fd, &st) != 0) {
        fprintf(stderr, "error: fstat failed on '%s': %s\n", path, strerror(errno));
        close(fd);
        return false;
    }

    size_t cap = (st.st_size > 0) ? (size_t)st.st_size : 4096u;
    if ((uint64_t)cap > (uint64_t)UINT32_MAX) {
        fprintf(stderr, "error: input file '%s' exceeds 4 GiB limit\n", path);
        close(fd);
        return false;
    }

    uint8_t *buf = (uint8_t *)malloc(cap > 0u ? cap : 1u);
    if (!buf) {
        fprintf(stderr, "error: out of memory reading '%s'\n", path);
        close(fd);
        return false;
    }

    size_t len = 0u;
    for (;;) {
        if (len == cap) {
            size_t nc = (cap < 4096u) ? 4096u : (cap * 2u);
            if (nc < cap || (uint64_t)nc > (uint64_t)UINT32_MAX) {
                fprintf(stderr, "error: input file '%s' too large\n", path);
                free(buf);
                close(fd);
                return false;
            }
            uint8_t *nb = (uint8_t *)realloc(buf, nc);
            if (!nb) {
                fprintf(stderr, "error: out of memory reading '%s'\n", path);
                free(buf);
                close(fd);
                return false;
            }
            buf = nb;
            cap = nc;
        }
        ssize_t n = read(fd, buf + len, cap - len);
        if (n < 0) {
            if (errno == EINTR) continue;
            fprintf(stderr, "error: read failed on '%s': %s\n", path, strerror(errno));
            free(buf);
            close(fd);
            return false;
        }
        if (n == 0) break;
        len += (size_t)n;
    }

    close(fd);
    *out_buf = buf;
    *out_len = len;
    return true;
}

static bool write_entire_file(const char *path, const uint8_t *buf, size_t len, bool make_exec) {
    mode_t mode = make_exec ? 0755u : 0644u;
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, mode);
    if (fd < 0) {
        fprintf(stderr, "error: failed to create '%s': %s\n", path, strerror(errno));
        return false;
    }

    size_t off = 0u;
    while (off < len) {
        ssize_t n = write(fd, buf + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            fprintf(stderr, "error: write failed on '%s': %s\n", path, strerror(errno));
            close(fd);
            return false;
        }
        if (n == 0) {
            fprintf(stderr, "error: short write on '%s'\n", path);
            close(fd);
            return false;
        }
        off += (size_t)n;
    }

    if (make_exec) {
        long rc = ixos_sys2(IXOS_SYS_FCHMOD, (long)fd, 0755L);
        if (rc < 0 && rc >= -4095L) {
            fprintf(stderr, "error: fchmod 0755 failed on '%s': %s\n",
                    path, strerror((int)(-rc)));
            close(fd);
            return false;
        }
    }

    if (close(fd) != 0) {
        fprintf(stderr, "error: close failed on '%s': %s\n", path, strerror(errno));
        return false;
    }
    return true;
}

/* ========================= Hex & CLI Parsing Helpers ========================= */

typedef struct {
    uint64_t w[4];
} Digest;

typedef struct {
    uint8_t kind_tag;
    Digest  type_addr;
} ParamItem;

typedef struct {
    const char *sym;
    size_t      sym_len;
    Digest      target;
    bool        auto_target;
    uint8_t     kind_tag;
    Digest      ret_type;
    ParamItem  *params;
    size_t      n_params;
    size_t      cap_params;
} ExportItem;

static int hex_digit_val(char c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return 10 + (int)(c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (int)(c - 'A');
    return -1;
}

static bool parse_hex_u64_16(const char *s, uint64_t *out) {
    uint64_t acc = 0ULL;
    for (int i = 0; i < 16; i++) {
        int d = hex_digit_val(s[i]);
        if (d < 0) return false;
        acc = (acc << 4) | (uint64_t)d;
    }
    *out = acc;
    return true;
}

static bool parse_digest_hex_slice(const char *raw, size_t len, Digest *out) {
    if (len >= 2u && raw[0] == '0' && (raw[1] == 'x' || raw[1] == 'X')) {
        raw += 2u;
        len -= 2u;
    }
    if (len != 64u) return false;
    for (int i = 0; i < 4; i++) {
        if (!parse_hex_u64_16(raw + (size_t)(i * 16), &out->w[i])) return false;
    }
    return true;
}

static bool parse_digest_hex(const char *raw, Digest *out) {
    if (!raw) return false;
    return parse_digest_hex_slice(raw, strlen(raw), out);
}

static bool parse_u32_dec(const char *s, uint32_t *out) {
    if (!s || s[0] < '0' || s[0] > '9') return false;
    uint64_t acc = 0ULL;
    for (size_t i = 0u; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return false;
        acc = acc * 10ULL + (uint64_t)(s[i] - '0');
        if (acc > (uint64_t)UINT32_MAX) return false;
    }
    *out = (uint32_t)acc;
    return true;
}

static bool str_ends_with(const char *s, size_t len, const char *sfx, size_t sfx_len) {
    return len >= sfx_len && memcmp(s + len - sfx_len, sfx, sfx_len) == 0;
}

static bool parse_entry_arg(const char *spec, ExportItem *out) {
    memset(out, 0, sizeof(*out));
    out->ret_type.w[3] = 1ULL;

    size_t len = strlen(spec);
    size_t lhs_len = len;
    uint8_t kind = ENTRY_KIND_MONADIC;

    if (str_ends_with(spec, len, ":pure", 5u)) {
        lhs_len = len - 5u;
        kind = ENTRY_KIND_PURE;
    } else if (str_ends_with(spec, len, ":monadic", 8u)) {
        lhs_len = len - 8u;
        kind = ENTRY_KIND_MONADIC;
    } else if (str_ends_with(spec, len, ":step", 5u)) {
        lhs_len = len - 5u;
        kind = ENTRY_KIND_STEP;
    } else if (str_ends_with(spec, len, ":actor", 6u)) {
        lhs_len = len - 6u;
        kind = ENTRY_KIND_ACTOR;
    }

    const char *eq = (const char *)memchr(spec, '=', lhs_len);
    if (!eq) {
        out->sym         = spec;
        out->sym_len     = lhs_len;
        out->auto_target = true;
        out->kind_tag    = kind;
        return true;
    }

    size_t sym_len  = (size_t)(eq - spec);
    const char *hex = eq + 1;
    size_t hex_len  = lhs_len - sym_len - 1u;

    if (memchr(hex, '=', hex_len) != NULL) {
        fprintf(stderr, "error: invalid --entry syntax '%s'\n", spec);
        return false;
    }
    if (!parse_digest_hex_slice(hex, hex_len, &out->target)) {
        fprintf(stderr, "error: invalid 64-hex targetAddr '%.*s' in --entry %s\n",
                (int)hex_len, hex, spec);
        return false;
    }

    out->sym         = spec;
    out->sym_len     = sym_len;
    out->auto_target = false;
    out->kind_tag    = kind;
    return true;
}

static bool parse_param_arg(const char *spec, ParamItem *out) {
    const char *colon = strchr(spec, ':');
    if (!colon || strchr(colon + 1, ':') != NULL) {
        fprintf(stderr, "error: invalid --param syntax '%s' (expected <kind>:<hex64>)\n", spec);
        return false;
    }

    size_t klen = (size_t)(colon - spec);
    const char *hex = colon + 1;
    if (!parse_digest_hex(hex, &out->type_addr)) {
        fprintf(stderr, "error: invalid 64-hex typeAddr '%s' in --param %s\n", hex, spec);
        return false;
    }

    if (klen == 4u && memcmp(spec, "word", 4u) == 0) {
        out->kind_tag = PARAM_KIND_WORD;
    } else if (klen == 6u && memcmp(spec, "frozen", 6u) == 0) {
        out->kind_tag = PARAM_KIND_FROZEN;
    } else if (klen == 5u && memcmp(spec, "owned", 5u) == 0) {
        out->kind_tag = PARAM_KIND_OWNED;
    } else if (klen == 9u && memcmp(spec, "chan-send", 9u) == 0) {
        out->kind_tag = PARAM_KIND_CHAN_SEND;
    } else if (klen == 9u && memcmp(spec, "chan-recv", 9u) == 0) {
        out->kind_tag = PARAM_KIND_CHAN_RECV;
    } else {
        fprintf(stderr,
                "error: unknown param kind '%.*s' (expected word|frozen|owned|chan-send|chan-recv)\n",
                (int)klen, spec);
        return false;
    }
    return true;
}

/* ========================= IxCC Execution Engine ========================= */

typedef struct {
    void     *arena;
    void     *boxed_req;
    uint64_t  status;
    uint64_t  res_word;
    bool      init_failed;
} CompileThreadArgs;

static void *compile_worker_main(void *arg) {
    CompileThreadArgs *a = (CompileThreadArgs *)arg;

    uint64_t ist = ixos_call_ixcc_init((uint64_t)(uintptr_t)&ixos_compile_cx_init,
                                       (uint64_t)(uintptr_t)a->arena,
                                       COMPILE_ARENA_BYTES,
                                       COMPILE_STACK_BUDGET);
    if (ist != 0ULL) {
        a->init_failed = true;
        a->status      = ist;
        return NULL;
    }

    /* Refresh stack budget slot at `region + 16` (`ctx - 48`). */
    *(uint64_t *)((uint8_t *)a->arena + 16ULL) = COMPILE_STACK_BUDGET;

    uint64_t call_args[4] = { (uint64_t)(uintptr_t)a->boxed_req, 0ULL, 0ULL, 0ULL };
    uint64_t out_word     = 0ULL;
    uint64_t st = ixos_call_ixcc_pure((uint64_t)(uintptr_t)&ixos_compile_run,
                                      (uint64_t)(uintptr_t)a->arena,
                                      call_args, &out_word);
    a->status   = st;
    a->res_word = out_word;
    return NULL;
}

typedef struct {
    uint8_t  status;
    uint8_t *raw;
    size_t   raw_len;
    const uint8_t *msg;
    uint32_t msg_len;
    const uint8_t *primary;
    uint32_t primary_len;
    const uint8_t *secondary;
    uint32_t secondary_len;
} NativeResp;

static bool invoke_native_compile(const uint8_t *req_buf, size_t req_len, NativeResp *out) {
    memset(out, 0, sizeof(*out));

    /* 1. Allocate immortal boxed `0x7F01` `ByteArray` in its own `mmap` (zero bump overhead). */
    if (req_len > (SIZE_MAX - 24u - 4096u) / 8u) {
        fprintf(stderr, "error: request envelope too large\n");
        return false;
    }
    size_t boxed_bytes = 24u + req_len * 8u;
    size_t map_bytes   = (boxed_bytes + 4095u) & ~(size_t)4095u;
    void *boxed_mem = mmap(NULL, map_bytes, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (boxed_mem == MAP_FAILED) {
        fprintf(stderr, "error: mmap boxed request failed (%s)\n", strerror(errno));
        return false;
    }

    uint64_t *bw = (uint64_t *)boxed_mem;
    bw[0] = (IXCC_IMMORTAL_RC << 32) | (IXCC_TAG_BOXED_ARRAY << 16) | IXCC_SCAN_BOXED_ARRAY;
    bw[1] = (uint64_t)req_len;
    bw[2] = (uint64_t)req_len;
    for (size_t i = 0u; i < req_len; i++) {
        bw[3u + i] = ((uint64_t)req_buf[i] << 1) | 1ULL;
    }

    /* 2. Reserve 1 GiB `MAP_NORESERVE` bump heap arena (demand-paged by Linux). */
    void *arena = mmap(NULL, (size_t)COMPILE_ARENA_BYTES, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (arena == MAP_FAILED) {
        fprintf(stderr, "error: mmap 1 GiB compiler arena failed (%s)\n", strerror(errno));
        (void)munmap(boxed_mem, map_bytes);
        return false;
    }

    /* 3. Execute `cx_init` + `nativeCompileRun` on a dedicated 64 MiB stack pthread. */
    CompileThreadArgs targs;
    memset(&targs, 0, sizeof(targs));
    targs.arena     = arena;
    targs.boxed_req = boxed_mem;

    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0 ||
        pthread_attr_setstacksize(&attr, (size_t)COMPILE_STACK_SIZE) != 0) {
        fprintf(stderr, "error: failed to configure 64 MiB worker stack\n");
        (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
        (void)munmap(boxed_mem, map_bytes);
        return false;
    }

    pthread_t th;
    int prc = pthread_create(&th, &attr, compile_worker_main, &targs);
    pthread_attr_destroy(&attr);
    if (prc != 0) {
        fprintf(stderr, "error: pthread_create failed (%s)\n", strerror(prc));
        (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
        (void)munmap(boxed_mem, map_bytes);
        return false;
    }
    pthread_join(th, NULL);

    if (targs.init_failed) {
        fprintf(stderr, "error: IxCC cx_init failed (status=%" PRIu64 ")\n", targs.status);
        (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
        (void)munmap(boxed_mem, map_bytes);
        return false;
    }
    if (targs.status != 0ULL) {
        fprintf(stderr, "error: nativeCompileRun trapped (status=%" PRIu64 ")\n", targs.status);
        (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
        (void)munmap(boxed_mem, map_bytes);
        return false;
    }

    /* 4. Decode returned `ByteArray` cell (supports both packed `0x7F02` and boxed `0x7F01`). */
    uint64_t rw = targs.res_word;
    if (rw == 0ULL || (rw & 1ULL) != 0ULL || (rw & 7ULL) != 0ULL) {
        fprintf(stderr, "error: invalid ByteArray pointer returned by nativeCompileRun\n");
        (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
        (void)munmap(boxed_mem, map_bytes);
        return false;
    }

    const uint64_t *rc   = (const uint64_t *)(uintptr_t)rw;
    uint64_t        hdr  = rc[0];
    uint64_t        sz   = rc[1];
    uint64_t        cap  = rc[2];
    uint64_t        scan = hdr & 0xFFULL;
    uint64_t        tag  = (hdr >> 16) & 0xFFFFULL;

    if (sz > cap || sz > (uint64_t)SIZE_MAX) {
        fprintf(stderr, "error: malformed ByteArray size/cap returned by nativeCompileRun\n");
        (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
        (void)munmap(boxed_mem, map_bytes);
        return false;
    }

    uint8_t *resp_bytes = (uint8_t *)malloc((size_t)(sz > 0ULL ? sz : 1ULL));
    if (!resp_bytes) {
        fprintf(stderr, "error: out of memory copying response envelope\n");
        (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
        (void)munmap(boxed_mem, map_bytes);
        return false;
    }

    if (tag == IXCC_TAG_BYTE_ARRAY && scan == IXCC_SCAN_BYTE_ARRAY) {
        if (sz > 0ULL) {
            memcpy(resp_bytes, (const uint8_t *)(rc + 3), (size_t)sz);
        }
    } else if (tag == IXCC_TAG_BOXED_ARRAY && scan == IXCC_SCAN_BOXED_ARRAY) {
        for (uint64_t i = 0ULL; i < sz; i++) {
            uint64_t elem = rc[3ULL + i];
            if ((elem & 1ULL) == 0ULL) {
                fprintf(stderr, "error: non-immediate byte word in boxed response array\n");
                free(resp_bytes);
                (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
                (void)munmap(boxed_mem, map_bytes);
                return false;
            }
            resp_bytes[i] = (uint8_t)((elem >> 1) & 0xFFULL);
        }
    } else {
        fprintf(stderr,
                "error: unexpected ByteArray cell header (scan=0x%" PRIx64 " tag=0x%" PRIx64 ")\n",
                scan, tag);
        free(resp_bytes);
        (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
        (void)munmap(boxed_mem, map_bytes);
        return false;
    }

    (void)munmap(arena, (size_t)COMPILE_ARENA_BYTES);
    (void)munmap(boxed_mem, map_bytes);

    /* 5. Unpack canonical response envelope:
     *    u8 status, u32 msgLen + msg, u32 primaryLen + primary, u32 secondaryLen + secondary. */
    size_t pos = 0u;
    size_t total = (size_t)sz;
    if (total < 13u) {
        fprintf(stderr, "error: truncated response envelope (%zu bytes)\n", total);
        free(resp_bytes);
        return false;
    }

    out->raw     = resp_bytes;
    out->raw_len = total;
    out->status  = resp_bytes[pos++];

    out->msg_len = read_u32_le(resp_bytes + pos);
    pos += 4u;
    if ((size_t)out->msg_len > total - pos) goto truncated;
    out->msg = resp_bytes + pos;
    pos += (size_t)out->msg_len;

    if (total - pos < 4u) goto truncated;
    out->primary_len = read_u32_le(resp_bytes + pos);
    pos += 4u;
    if ((size_t)out->primary_len > total - pos) goto truncated;
    out->primary = resp_bytes + pos;
    pos += (size_t)out->primary_len;

    if (total - pos < 4u) goto truncated;
    out->secondary_len = read_u32_le(resp_bytes + pos);
    pos += 4u;
    if ((size_t)out->secondary_len > total - pos) goto truncated;
    out->secondary = resp_bytes + pos;
    pos += (size_t)out->secondary_len;

    if (pos != total) {
        fprintf(stderr, "error: trailing bytes in response envelope (%zu vs %zu)\n", pos, total);
        free(resp_bytes);
        memset(out, 0, sizeof(*out));
        return false;
    }
    return true;

truncated:
    fprintf(stderr, "error: truncated response envelope payload\n");
    free(resp_bytes);
    memset(out, 0, sizeof(*out));
    return false;
}

static bool build_request_envelope(ByteBuf *out,
                                   uint8_t cmd,
                                   uint32_t flags,
                                   uint32_t min_stack,
                                   uint32_t entry_idx,
                                   uint8_t isa_tag,
                                   uint8_t policy_tag,
                                   const char *init_sym,
                                   const ExportItem *exports,
                                   size_t n_exports,
                                   const uint8_t *payload,
                                   size_t payload_len) {
    memset(out, 0, sizeof(*out));

    size_t init_len = init_sym ? strlen(init_sym) : 0u;
    if (init_len > (size_t)UINT32_MAX ||
        n_exports > (size_t)UINT32_MAX ||
        payload_len > (size_t)UINT32_MAX) {
        return false;
    }

    if (!bb_push_u8(out, cmd) ||
        !bb_push_u32_le(out, flags) ||
        !bb_push_u32_le(out, min_stack) ||
        !bb_push_u32_le(out, entry_idx) ||
        !bb_push_u8(out, isa_tag) ||
        !bb_push_u8(out, policy_tag) ||
        !bb_push_u32_le(out, (uint32_t)init_len) ||
        !bb_push_bytes(out, init_sym, init_len) ||
        !bb_push_u32_le(out, (uint32_t)n_exports)) {
        free(out->data);
        memset(out, 0, sizeof(*out));
        return false;
    }

    for (size_t i = 0u; i < n_exports; i++) {
        const ExportItem *ex = &exports[i];
        uint8_t kb = ex->kind_tag | (ex->auto_target ? ENTRY_KIND_AUTO_ADDR : 0u);
        if (ex->sym_len > (size_t)UINT32_MAX || ex->n_params > (size_t)UINT32_MAX ||
            !bb_push_u32_le(out, (uint32_t)ex->sym_len) ||
            !bb_push_bytes(out, ex->sym, ex->sym_len) ||
            !bb_push_u64_le(out, ex->target.w[0]) ||
            !bb_push_u64_le(out, ex->target.w[1]) ||
            !bb_push_u64_le(out, ex->target.w[2]) ||
            !bb_push_u64_le(out, ex->target.w[3]) ||
            !bb_push_u8(out, kb) ||
            !bb_push_u64_le(out, ex->ret_type.w[0]) ||
            !bb_push_u64_le(out, ex->ret_type.w[1]) ||
            !bb_push_u64_le(out, ex->ret_type.w[2]) ||
            !bb_push_u64_le(out, ex->ret_type.w[3]) ||
            !bb_push_u32_le(out, (uint32_t)ex->n_params)) {
            free(out->data);
            memset(out, 0, sizeof(*out));
            return false;
        }
        for (size_t j = 0u; j < ex->n_params; j++) {
            const ParamItem *pm = &ex->params[j];
            if (!bb_push_u8(out, pm->kind_tag) ||
                !bb_push_u64_le(out, pm->type_addr.w[0]) ||
                !bb_push_u64_le(out, pm->type_addr.w[1]) ||
                !bb_push_u64_le(out, pm->type_addr.w[2]) ||
                !bb_push_u64_le(out, pm->type_addr.w[3])) {
                free(out->data);
                memset(out, 0, sizeof(*out));
                return false;
            }
        }
    }

    if (!bb_push_u32_le(out, (uint32_t)payload_len) ||
        !bb_push_bytes(out, payload, payload_len)) {
        free(out->data);
        memset(out, 0, sizeof(*out));
        return false;
    }
    return true;
}

static void free_exports(ExportItem *exports, size_t n_exports) {
    for (size_t i = 0u; i < n_exports; i++) {
        free(exports[i].params);
    }
    free(exports);
}

/* ========================= Subcommand Handlers ========================= */

static int cmd_pack(int argc, char **argv) {
    if (argc < 1) {
        fprintf(stderr,
                "usage: ixos-compile pack <in.o> -o <out.ixsip> "
                "[--entry sym[=hex64][:pure|:monadic]] [--standalone-elf <out.elf>]\n");
        return 2;
    }

    const char *in_path   = argv[0];
    const char *out_path  = NULL;
    const char *elf_path  = NULL;
    const char *init_sym  = NULL;
    bool        no_init   = false;
    uint32_t    min_stack = 65536u;
    uint8_t     isa_tag   = ISA_BASE;
    uint8_t     pol_tag   = POLICY_PLAIN_RC;

    ExportItem *exports     = NULL;
    size_t      n_exports   = 0u;
    size_t      cap_exports = 0u;

    for (int i = 1; i < argc; i++) {
        const char *flag = argv[i];
        if (strcmp(flag, "-o") == 0 || strcmp(flag, "--out") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "error: unknown flag '%s'\n", flag);
                free_exports(exports, n_exports);
                return 2;
            }
            out_path = argv[++i];
        } else if (strcmp(flag, "--standalone-elf") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "error: unknown flag '%s'\n", flag);
                free_exports(exports, n_exports);
                return 2;
            }
            elf_path = argv[++i];
        } else if (strcmp(flag, "--entry") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "error: unknown flag '%s'\n", flag);
                free_exports(exports, n_exports);
                return 2;
            }
            ExportItem item;
            if (!parse_entry_arg(argv[++i], &item)) {
                free_exports(exports, n_exports);
                return 2;
            }
            if (n_exports >= cap_exports) {
                size_t nc = (cap_exports == 0u) ? 8u : (cap_exports * 2u);
                ExportItem *ne = (ExportItem *)realloc(exports, nc * sizeof(ExportItem));
                if (!ne) {
                    fprintf(stderr, "error: out of memory\n");
                    free_exports(exports, n_exports);
                    return 1;
                }
                exports     = ne;
                cap_exports = nc;
            }
            exports[n_exports++] = item;
        } else if (strcmp(flag, "--param") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "error: unknown flag '%s'\n", flag);
                free_exports(exports, n_exports);
                return 2;
            }
            ParamItem pm;
            if (!parse_param_arg(argv[++i], &pm)) {
                free_exports(exports, n_exports);
                return 2;
            }
            if (n_exports == 0u) {
                fprintf(stderr, "error: --param must follow an --entry flag\n");
                free_exports(exports, n_exports);
                return 2;
            }
            ExportItem *last = &exports[n_exports - 1u];
            if (last->n_params >= last->cap_params) {
                size_t nc = (last->cap_params == 0u) ? 4u : (last->cap_params * 2u);
                ParamItem *np = (ParamItem *)realloc(last->params, nc * sizeof(ParamItem));
                if (!np) {
                    fprintf(stderr, "error: out of memory\n");
                    free_exports(exports, n_exports);
                    return 1;
                }
                last->params     = np;
                last->cap_params = nc;
            }
            last->params[last->n_params++] = pm;
        } else if (strcmp(flag, "--ret") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "error: unknown flag '%s'\n", flag);
                free_exports(exports, n_exports);
                return 2;
            }
            const char *hex = argv[++i];
            Digest d;
            if (!parse_digest_hex(hex, &d)) {
                fprintf(stderr, "error: invalid 64-hex typeAddr '%s' in --ret\n", hex);
                free_exports(exports, n_exports);
                return 2;
            }
            if (n_exports == 0u) {
                fprintf(stderr, "error: --ret must follow an --entry flag\n");
                free_exports(exports, n_exports);
                return 2;
            }
            exports[n_exports - 1u].ret_type = d;
        } else if (strcmp(flag, "--init") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "error: unknown flag '%s'\n", flag);
                free_exports(exports, n_exports);
                return 2;
            }
            init_sym = argv[++i];
            no_init  = false;
        } else if (strcmp(flag, "--no-init") == 0) {
            init_sym = NULL;
            no_init  = true;
        } else if (strcmp(flag, "--min-stack") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "error: unknown flag '%s'\n", flag);
                free_exports(exports, n_exports);
                return 2;
            }
            const char *nstr = argv[++i];
            if (!parse_u32_dec(nstr, &min_stack)) {
                fprintf(stderr, "error: invalid --min-stack '%s'\n", nstr);
                free_exports(exports, n_exports);
                return 2;
            }
        } else if (strcmp(flag, "--isa") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "error: unknown flag '%s'\n", flag);
                free_exports(exports, n_exports);
                return 2;
            }
            const char *s = argv[++i];
            if (strcmp(s, "base") == 0)        isa_tag = ISA_BASE;
            else if (strcmp(s, "sse42") == 0)  isa_tag = ISA_SSE42;
            else if (strcmp(s, "avx2") == 0)   isa_tag = ISA_AVX2;
            else if (strcmp(s, "scalar") == 0) isa_tag = ISA_SCALAR;
            else {
                fprintf(stderr, "error: invalid --isa '%s'\n", s);
                free_exports(exports, n_exports);
                return 2;
            }
        } else if (strcmp(flag, "--policy") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "error: unknown flag '%s'\n", flag);
                free_exports(exports, n_exports);
                return 2;
            }
            const char *s = argv[++i];
            if (strcmp(s, "immortal") == 0)      pol_tag = POLICY_IMMORTAL;
            else if (strcmp(s, "zero-rc") == 0)  pol_tag = POLICY_ZERO_RC;
            else if (strcmp(s, "plain-rc") == 0) pol_tag = POLICY_PLAIN_RC;
            else {
                fprintf(stderr, "error: invalid --policy '%s'\n", s);
                free_exports(exports, n_exports);
                return 2;
            }
        } else {
            fprintf(stderr, "error: unknown flag '%s'\n", flag);
            free_exports(exports, n_exports);
            return 2;
        }
    }

    if (!out_path) {
        fprintf(stderr, "error: missing required -o <out.ixsip>\n");
        free_exports(exports, n_exports);
        return 2;
    }

    uint8_t *obj_buf = NULL;
    size_t   obj_len = 0u;
    if (!read_entire_file(in_path, &obj_buf, &obj_len)) {
        free_exports(exports, n_exports);
        return 1;
    }

    uint32_t flags = 0u;
    if (no_init)  flags |= COMPILE_FLAG_NO_INIT;
    if (elf_path) flags |= COMPILE_FLAG_WANT_ELF;

    ByteBuf req;
    bool ok = build_request_envelope(&req, COMPILE_CMD_PACK, flags, min_stack, 0u,
                                     isa_tag, pol_tag, no_init ? NULL : init_sym,
                                     exports, n_exports, obj_buf, obj_len);
    free(obj_buf);
    free_exports(exports, n_exports);
    if (!ok) {
        fprintf(stderr, "error: failed to build native compile request envelope\n");
        return 1;
    }

    NativeResp resp;
    if (!invoke_native_compile(req.data, req.len, &resp)) {
        free(req.data);
        return 1;
    }
    free(req.data);

    if (resp.status != 0u) {
        fprintf(stderr, "%.*s\n", (int)resp.msg_len, (const char *)resp.msg);
        free(resp.raw);
        return 1;
    }

    if (!write_entire_file(out_path, resp.primary, (size_t)resp.primary_len, false)) {
        free(resp.raw);
        return 1;
    }

    printf("Wrote %s ", out_path);
    if (resp.msg_len > 0u) {
        (void)fwrite(resp.msg, 1u, (size_t)resp.msg_len, stdout);
    }

    if (elf_path) {
        if (!write_entire_file(elf_path, resp.secondary, (size_t)resp.secondary_len, true)) {
            free(resp.raw);
            return 1;
        }
        printf("Wrote standalone static ELF64 %s (%u bytes)\n", elf_path, resp.secondary_len);
    }

    fflush(stdout);
    free(resp.raw);
    return 0;
}

static int cmd_elf(int argc, char **argv) {
    if (argc < 3 || (strcmp(argv[1], "-o") != 0 && strcmp(argv[1], "--out") != 0)) {
        fprintf(stderr, "usage: ixos-compile elf <in.ixsip> -o <out.elf> [--entry-idx N]\n");
        return 2;
    }

    const char *in_path   = argv[0];
    const char *out_path  = argv[2];
    uint32_t    entry_idx = 0u;

    if (argc == 5 && strcmp(argv[3], "--entry-idx") == 0) {
        uint32_t v = 0u;
        if (parse_u32_dec(argv[4], &v)) {
            entry_idx = v;
        } else {
            entry_idx = 0u;
        }
    } else if (argc != 3) {
        fprintf(stderr, "usage: ixos-compile elf <in.ixsip> -o <out.elf> [--entry-idx N]\n");
        return 2;
    }

    uint8_t *raw_buf = NULL;
    size_t   raw_len = 0u;
    if (!read_entire_file(in_path, &raw_buf, &raw_len)) {
        return 1;
    }

    ByteBuf req;
    bool ok = build_request_envelope(&req, COMPILE_CMD_ELF, 0u, 65536u, entry_idx,
                                     ISA_BASE, POLICY_PLAIN_RC, NULL,
                                     NULL, 0u, raw_buf, raw_len);
    free(raw_buf);
    if (!ok) {
        fprintf(stderr, "error: failed to build native compile request envelope\n");
        return 1;
    }

    NativeResp resp;
    if (!invoke_native_compile(req.data, req.len, &resp)) {
        free(req.data);
        return 1;
    }
    free(req.data);

    if (resp.status != 0u) {
        static const char decode_err[] = "error: failed to decode .ixsip";
        if (resp.msg_len == (uint32_t)(sizeof(decode_err) - 1u) &&
            memcmp(resp.msg, decode_err, sizeof(decode_err) - 1u) == 0) {
            fprintf(stderr, "error: failed to decode .ixsip '%s'\n", in_path);
        } else {
            fprintf(stderr, "%.*s\n", (int)resp.msg_len, (const char *)resp.msg);
        }
        free(resp.raw);
        return 1;
    }

    if (!write_entire_file(out_path, resp.primary, (size_t)resp.primary_len, true)) {
        free(resp.raw);
        return 1;
    }

    printf("Wrote standalone static ELF64 %s (%u bytes)\n", out_path, resp.primary_len);
    fflush(stdout);
    free(resp.raw);
    return 0;
}

static int cmd_inspect(int argc, char **argv) {
    if (argc != 1) {
        fprintf(stderr, "usage: ixos-compile inspect <in.ixsip>\n");
        return 2;
    }

    const char *in_path = argv[0];
    uint8_t    *raw_buf = NULL;
    size_t      raw_len = 0u;
    if (!read_entire_file(in_path, &raw_buf, &raw_len)) {
        return 1;
    }

    ByteBuf req;
    bool ok = build_request_envelope(&req, COMPILE_CMD_INSPECT, 0u, 65536u, 0u,
                                     ISA_BASE, POLICY_PLAIN_RC, NULL,
                                     NULL, 0u, raw_buf, raw_len);
    free(raw_buf);
    if (!ok) {
        fprintf(stderr, "error: failed to build native compile request envelope\n");
        return 1;
    }

    NativeResp resp;
    if (!invoke_native_compile(req.data, req.len, &resp)) {
        free(req.data);
        return 1;
    }
    free(req.data);

    if (resp.status != 0u) {
        static const char bad_fmt[] = "invalid .ixsip wire format";
        if (resp.msg_len == (uint32_t)(sizeof(bad_fmt) - 1u) &&
            memcmp(resp.msg, bad_fmt, sizeof(bad_fmt) - 1u) == 0) {
            fprintf(stderr, "invalid .ixsip wire format: %s\n", in_path);
        } else {
            fprintf(stderr, "%.*s\n", (int)resp.msg_len, (const char *)resp.msg);
        }
        free(resp.raw);
        return 1;
    }

    printf("file: %s (%zu bytes)\n", in_path, raw_len);
    if (resp.msg_len > 0u) {
        (void)fwrite(resp.msg, 1u, (size_t)resp.msg_len, stdout);
    }
    fflush(stdout);
    free(resp.raw);
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2) {
        if (strcmp(argv[1], "pack") == 0) {
            return cmd_pack(argc - 2, argv + 2);
        }
        if (strcmp(argv[1], "elf") == 0) {
            return cmd_elf(argc - 2, argv + 2);
        }
        if (strcmp(argv[1], "inspect") == 0) {
            return cmd_inspect(argc - 2, argv + 2);
        }
    }

    fprintf(stderr, "ixos-compile: .ixsip compiler & standalone static ELF64 emitter\n");
    fprintf(stderr,
            "  ixos-compile pack <in.o> -o <out.ixsip> "
            "[--entry sym[=hex64][:pure|:monadic]] [--standalone-elf <out.elf>]\n");
    fprintf(stderr, "  ixos-compile elf <in.ixsip> -o <out.elf> [--entry-idx N]\n");
    fprintf(stderr, "  ixos-compile inspect <in.ixsip>\n");
    return 2;
}

/*
 * Freestanding Zero-Libc Native CLI Host for the Self-Hosted Lean -> PreIxon -> Ixon Frontend
 * (`lean-frontend-native`)
 *
 * Links the 3 pure-Ix self-hosted frontend stages into ONE 100% static, zero-libc,
 * zero-Lean-runtime native x86-64 executable (`IxOS/.lake/build/bin/lean-frontend-native`):
 *
 *   Stage F0 (`fe0_`, `StageLeanToPreIxon`): Lean UTF-8 source -> PreIxon (`.ixp` binary or S-expr)
 *   Stage F1 (`fe1_`, `StagePreIxonElab`):   PreIxon (`.ixp` or S-expr) -> `LiteEnvWire` (IxonLite)
 *   Stage F2 (`fe2_`, `StageIxeEmit`):       `LiteEnvWire` -> role-bound authenticated `.ixe` (0xE5/0xE4)
 *
 * Each stage `.o` is compiled natively (ZERO undefined symbols, `nm -u` completely empty),
 * symbol-prefixed with `objcopy --prefix-symbols=fe<k>_`, and linked alongside
 * `start_x86_64.o`, `nolibc_pthread.o`, `nolibc_libc.o`, and `trampoline.o`.
 */

/* Prevent GCC's freestanding <limits.h> from #include_next'ing glibc under -nostdinc. */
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

/* External trampoline entrypoints from `IxOS/tender/trampoline.S`. */
extern uint64_t ixos_call_ixcc_init(uint64_t fn, uint64_t region,
                                    uint64_t size, uint64_t budget);
extern uint64_t ixos_call_ixcc_pure(uint64_t fn, uint64_t region,
                                    const uint64_t args[4], uint64_t *out_word);

/* Exported IxCC symbols from the 3 symbol-prefixed frontend stage object files (`fe0_`, `fe1_`, `fe2_`). */
extern void fe0_cx_init(void) __asm__("fe0_cx_init");
extern void fe0_run(void)     __asm__("fe0_cx_IxOS_SelfHost_StageLeanToPreIxon_stageLeanToPreIxonRun.placed");

extern void fe1_cx_init(void) __asm__("fe1_cx_init");
extern void fe1_run(void)     __asm__("fe1_cx_IxOS_SelfHost_StagePreIxonElab_stagePreIxonElabRun.placed");

extern void fe2_cx_init(void) __asm__("fe2_cx_init");
extern void fe2_run(void)     __asm__("fe2_cx_IxOS_SelfHost_StageIxeEmit_stageIxeEmitRun.placed");

/* IxCC array header constants (`IxCC.Rt.Rc.Array.Layout`). */
#define IXCC_TAG_BOXED_ARR  0x7F01u
#define IXCC_TAG_BYTE_ARR   0x7F02u
#define IXCC_IMMORTAL_BOXED ((0x80000000ULL << 32) | ((uint64_t)IXCC_TAG_BOXED_ARR << 16) | 0xFFULL)

/* Frontend wire flags bitmask (`StageLeanToPreIxon` / `StagePreIxonElab`). */
#define FE_FLAG_PRELUDE     0x01u
#define FE_FLAG_STRICT      0x02u
#define FE_FLAG_EMIT_PRE    0x04u
#define FE_FLAG_SHOW_PRE    0x08u
#define FE_FLAG_FROM_SEXPR  0x10u

#define DEFAULT_HEAP_MB     4096ULL
#define MIN_HEAP_MB         64ULL
#define MAX_HEAP_MB         65536ULL
#define WORKER_STACK_BYTES  (512ULL * 1024ULL * 1024ULL)
#define WORKER_STACK_BUDGET (480ULL * 1024ULL * 1024ULL)
#define MAX_SRC_BYTES       (32ULL * 1024ULL * 1024ULL)
#define MAX_MAIN_NAME_LEN   4096u

typedef enum {
    MODE_FULL_LEAN = 0,     /* Lean text -> PreIxon (.ixp) -> Ixon (.ixe) */
    MODE_EMIT_PRE,          /* Lean text -> canonical binary PreIxon (.ixp) */
    MODE_SHOW_PRE,          /* Lean text -> readable PreIxon S-expr */
    MODE_FROM_PRE_BIN,      /* PreIxon binary (.ixp) -> Ixon (.ixe), bypasses Lean parser */
    MODE_FROM_PRE_SEXPR     /* PreIxon S-expr text -> Ixon (.ixe), bypasses Lean parser */
} FeMode;

typedef struct {
    const char *in_path;
    const char *out_path;
    const char *main_name;
    uint8_t     flags;
    FeMode      mode;
    bool        stats;
    uint64_t    heap_mb;
} FeOpts;

static void print_usage(FILE *f) {
    fprintf(f,
        "Usage: lean-frontend-native <input> [-o <output>] [OPTIONS]\n"
        "\n"
        "Self-hosted 100%% static zero-libc Lean -> PreIxon (.ixp) -> Ixon (.ixe) pipeline.\n"
        "\n"
        "Pipeline Modes (default: Lean .lean -> PreIxon -> authenticated Ixon .ixe):\n"
        "  --emit-pre           Lower Lean source to canonical binary PreIxon (.ixp) and write to -o\n"
        "  --show-pre           Lower Lean source to readable PreIxon S-expr (stdout or -o)\n"
        "  --from-pre           Elaborate binary PreIxon (.ixp) directly to .ixe (no Lean parser)\n"
        "  --from-pre-sexpr     Elaborate PreIxon S-expr text directly to .ixe (no Lean parser)\n"
        "\n"
        "Options:\n"
        "  -o <path>            Output file path (required except for --show-pre)\n"
        "  --main <NAME>        Mark declaration NAME as the .ixe main entrypoint\n"
        "  --no-prelude         Do not seed core prelude (Bool, Nat, Eq, List, computable Nat.*)\n"
        "  --strict             Reject bidi/invisible control characters (Pollack safety)\n"
        "  --heap-mb N          Per-stage virtual arena size in MiB (default: %" PRIu64 ", MAP_NORESERVE)\n"
        "  --stats              Print per-stage statistics and wall-clock time\n"
        "  -h, --help           Show this help message\n",
        DEFAULT_HEAP_MB);
}

static uint64_t monotonic_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0ULL;
    }
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)(ts.tv_nsec / 1000000L);
}

static bool parse_u64_arg(const char *s, uint64_t *out) {
    if (!s || !*s) return false;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (!end || *end != '\0') return false;
    *out = (uint64_t)v;
    return true;
}

static int parse_cli(int argc, char **argv, FeOpts *opts) {
    memset(opts, 0, sizeof(*opts));
    opts->flags   = FE_FLAG_PRELUDE;
    opts->mode    = MODE_FULL_LEAN;
    opts->heap_mb = DEFAULT_HEAP_MB;
    int mode_count = 0;

    if (argc < 2) {
        print_usage(stderr);
        return 2;
    }
    for (int i = 1; i < argc; i++) {
        const char *arg = argv[i];
        if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
            print_usage(stdout);
            return -1;
        } else if (strcmp(arg, "-o") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "lean-frontend-native: -o requires an output path\n");
                return 2;
            }
            opts->out_path = argv[++i];
        } else if (strcmp(arg, "--main") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "lean-frontend-native: --main requires a declaration name\n");
                return 2;
            }
            opts->main_name = argv[++i];
        } else if (strcmp(arg, "--no-prelude") == 0) {
            opts->flags = (uint8_t)(opts->flags & (uint8_t)(~FE_FLAG_PRELUDE));
        } else if (strcmp(arg, "--strict") == 0) {
            opts->flags |= FE_FLAG_STRICT;
        } else if (strcmp(arg, "--emit-pre") == 0) {
            opts->mode = MODE_EMIT_PRE;
            mode_count++;
        } else if (strcmp(arg, "--show-pre") == 0) {
            opts->mode = MODE_SHOW_PRE;
            mode_count++;
        } else if (strcmp(arg, "--from-pre") == 0) {
            opts->mode = MODE_FROM_PRE_BIN;
            mode_count++;
        } else if (strcmp(arg, "--from-pre-sexpr") == 0) {
            opts->mode = MODE_FROM_PRE_SEXPR;
            mode_count++;
        } else if (strcmp(arg, "--stats") == 0) {
            opts->stats = true;
        } else if (strcmp(arg, "--heap-mb") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "lean-frontend-native: --heap-mb requires a number\n");
                return 2;
            }
            uint64_t mb = 0ULL;
            if (!parse_u64_arg(argv[++i], &mb) || mb < MIN_HEAP_MB || mb > MAX_HEAP_MB) {
                fprintf(stderr, "lean-frontend-native: invalid --heap-mb (expected %" PRIu64 "..%" PRIu64 ")\n",
                        MIN_HEAP_MB, MAX_HEAP_MB);
                return 2;
            }
            opts->heap_mb = mb;
        } else if (arg[0] == '-') {
            fprintf(stderr, "lean-frontend-native: unknown option '%s'\n", arg);
            return 2;
        } else {
            if (opts->in_path != NULL) {
                fprintf(stderr, "lean-frontend-native: multiple input files ('%s' and '%s')\n",
                        opts->in_path, arg);
                return 2;
            }
            opts->in_path = arg;
        }
    }

    if (mode_count > 1) {
        fprintf(stderr, "lean-frontend-native: specify at most one of --emit-pre, --show-pre, --from-pre, --from-pre-sexpr\n");
        return 2;
    }
    if (opts->in_path == NULL) {
        fprintf(stderr, "lean-frontend-native: missing input file\n");
        return 2;
    }
    if (opts->out_path == NULL && opts->mode != MODE_SHOW_PRE) {
        fprintf(stderr, "lean-frontend-native: missing required -o <output>\n");
        return 2;
    }
    if (opts->main_name != NULL && strlen(opts->main_name) > MAX_MAIN_NAME_LEN) {
        fprintf(stderr, "lean-frontend-native: --main name too long\n");
        return 2;
    }

    if (opts->mode == MODE_EMIT_PRE) {
        opts->flags |= FE_FLAG_EMIT_PRE;
    } else if (opts->mode == MODE_SHOW_PRE) {
        opts->flags |= FE_FLAG_SHOW_PRE;
    } else if (opts->mode == MODE_FROM_PRE_SEXPR) {
        opts->flags |= FE_FLAG_FROM_SEXPR;
    }
    return 0;
}

static bool read_file_all(const char *path, uint8_t **out_buf, size_t *out_len, size_t *out_map_len) {
    int fd = open(path, O_RDONLY, 0);
    if (fd < 0) {
        fprintf(stderr, "lean-frontend-native: cannot open '%s': errno=%d\n", path, errno);
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size < 0 || (uint64_t)st.st_size > MAX_SRC_BYTES) {
        fprintf(stderr, "lean-frontend-native: invalid size for '%s'\n", path);
        close(fd);
        return false;
    }
    size_t len = (size_t)st.st_size;
    size_t map_len = (len == 0u) ? 4096u : ((len + 4095u) & ~(size_t)4095u);
    uint8_t *buf = (uint8_t *)mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buf == MAP_FAILED) {
        fprintf(stderr, "lean-frontend-native: mmap failed for input (%zu bytes)\n", map_len);
        close(fd);
        return false;
    }
    size_t pos = 0u;
    while (pos < len) {
        ssize_t n = read(fd, buf + pos, len - pos);
        if (n < 0) {
            if (errno == EINTR) continue;
            fprintf(stderr, "lean-frontend-native: read error on '%s': errno=%d\n", path, errno);
            munmap(buf, map_len);
            close(fd);
            return false;
        }
        if (n == 0) break;
        pos += (size_t)n;
    }
    close(fd);
    if (pos != len) {
        fprintf(stderr, "lean-frontend-native: short read on '%s' (%zu of %zu bytes)\n",
                path, pos, len);
        munmap(buf, map_len);
        return false;
    }
    *out_buf     = buf;
    *out_len     = len;
    *out_map_len = map_len;
    return true;
}

static bool write_fd_all(int fd, const char *label, const uint8_t *data, size_t len) {
    size_t pos = 0u;
    while (pos < len) {
        ssize_t n = write(fd, data + pos, len - pos);
        if (n < 0) {
            if (errno == EINTR) continue;
            fprintf(stderr, "lean-frontend-native: write error on '%s': errno=%d\n", label, errno);
            return false;
        }
        pos += (size_t)n;
    }
    return true;
}

static bool write_file_all(const char *path, const uint8_t *data, size_t len) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        fprintf(stderr, "lean-frontend-native: cannot create '%s': errno=%d\n", path, errno);
        return false;
    }
    bool ok = write_fd_all(fd, path, data, len);
    if (close(fd) != 0) {
        fprintf(stderr, "lean-frontend-native: close error on '%s': errno=%d\n", path, errno);
        return false;
    }
    return ok;
}

static inline void put_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
}

static inline uint32_t get_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static bool build_boxed_request(const uint8_t *req_bytes, size_t req_len,
                                void **out_map, size_t *out_map_len, uint64_t *out_word) {
    if (req_len == 0u) {
        *out_map     = NULL;
        *out_map_len = 0u;
        *out_word    = 1ULL;
        return true;
    }
    size_t cell_bytes = 24u + req_len * 8u;
    size_t map_len    = (cell_bytes + 4095u) & ~(size_t)4095u;
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) {
        return false;
    }
    uint64_t *words = (uint64_t *)mem;
    words[0] = IXCC_IMMORTAL_BOXED;
    words[1] = (uint64_t)req_len;
    words[2] = (uint64_t)req_len;
    for (size_t i = 0u; i < req_len; i++) {
        words[3u + i] = ((uint64_t)req_bytes[i] << 1) | 1ULL;
    }
    *out_map     = mem;
    *out_map_len = map_len;
    *out_word    = (uint64_t)(uintptr_t)mem;
    return true;
}

static bool decode_output_bytearray(const char *stage_name, uint64_t word,
                                    uint8_t **out_bytes, size_t *out_len, size_t *out_map_len) {
    if (word == 1ULL) {
        *out_bytes   = NULL;
        *out_len     = 0u;
        *out_map_len = 0u;
        return true;
    }
    if ((word & 1ULL) != 0ULL || word == 0ULL) {
        fprintf(stderr, "lean-frontend-native (%s): invalid ByteArray word 0x%" PRIx64 "\n",
                stage_name, word);
        return false;
    }
    const uint64_t *hdr_words = (const uint64_t *)(uintptr_t)word;
    uint64_t hdr = hdr_words[0];
    uint64_t tag = (hdr >> 16) & 0xFFFFULL;
    uint64_t sz  = hdr_words[1];
    if (sz > (256ULL * 1024ULL * 1024ULL)) {
        fprintf(stderr, "lean-frontend-native (%s): output size %" PRIu64 " out of bounds\n",
                stage_name, sz);
        return false;
    }
    size_t len     = (size_t)sz;
    size_t map_len = (len == 0u) ? 4096u : ((len + 4095u) & ~(size_t)4095u);
    uint8_t *buf = (uint8_t *)mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (buf == MAP_FAILED) {
        fprintf(stderr, "lean-frontend-native (%s): mmap failed for output (%zu bytes)\n",
                stage_name, map_len);
        return false;
    }
    if (tag == IXCC_TAG_BYTE_ARR) {
        const uint8_t *src = (const uint8_t *)(uintptr_t)(word + 24ULL);
        if (len > 0u) {
            memcpy(buf, src, len);
        }
    } else if (tag == IXCC_TAG_BOXED_ARR) {
        const uint64_t *src = (const uint64_t *)(uintptr_t)(word + 24ULL);
        for (size_t i = 0u; i < len; i++) {
            buf[i] = (uint8_t)((src[i] >> 1) & 0xFFULL);
        }
    } else {
        fprintf(stderr, "lean-frontend-native (%s): unexpected array tag 0x%" PRIx64 "\n",
                stage_name, tag);
        munmap(buf, map_len);
        return false;
    }
    *out_bytes   = buf;
    *out_len     = len;
    *out_map_len = map_len;
    return true;
}

typedef struct {
    uint8_t       *map_base;
    size_t         map_len;
    const uint8_t *payload;
    size_t         payload_len;
} StageOutput;

static void free_stage_output(StageOutput *o) {
    if (o->map_base != NULL && o->map_len > 0u) {
        munmap(o->map_base, o->map_len);
    }
    memset(o, 0, sizeof(*o));
}

static bool run_stage(const char *name,
                      void (*init_fn)(void),
                      void (*run_fn)(void),
                      uint64_t heap_mb,
                      const uint8_t *in_bytes,
                      size_t in_len,
                      bool emit_stats,
                      FILE *stats_stream,
                      StageOutput *out,
                      int *err_code) {
    memset(out, 0, sizeof(*out));

    void    *boxed_map     = NULL;
    size_t   boxed_map_len = 0u;
    uint64_t req_word      = 1ULL;
    if (!build_boxed_request(in_bytes, in_len, &boxed_map, &boxed_map_len, &req_word)) {
        fprintf(stderr, "lean-frontend-native (%s): failed to allocate boxed input\n", name);
        *err_code = 4;
        return false;
    }

    uint64_t heap_bytes = heap_mb * 1024ULL * 1024ULL;
    void *region = mmap(NULL, (size_t)heap_bytes, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (region == MAP_FAILED) {
        fprintf(stderr, "lean-frontend-native (%s): failed to reserve %" PRIu64 " MiB arena\n",
                name, heap_mb);
        if (boxed_map) munmap(boxed_map, boxed_map_len);
        *err_code = 4;
        return false;
    }

    uint64_t t0 = monotonic_ms();
    uint64_t init_rc = ixos_call_ixcc_init((uint64_t)(uintptr_t)init_fn,
                                           (uint64_t)(uintptr_t)region,
                                           heap_bytes, WORKER_STACK_BUDGET);
    if (init_rc != 0ULL) {
        fprintf(stderr, "lean-frontend-native (%s): cx_init failed (status=%" PRIu64 ")\n",
                name, init_rc);
        munmap(region, (size_t)heap_bytes);
        if (boxed_map) munmap(boxed_map, boxed_map_len);
        *err_code = 4;
        return false;
    }

    uint64_t args[4]  = { req_word, 0ULL, 0ULL, 0ULL };
    uint64_t out_word = 0ULL;
    uint64_t rc = ixos_call_ixcc_pure((uint64_t)(uintptr_t)run_fn,
                                      (uint64_t)(uintptr_t)region,
                                      args, &out_word);
    uint64_t elapsed_ms = monotonic_ms() - t0;

    if (boxed_map) {
        munmap(boxed_map, boxed_map_len);
    }

    if (rc != 0ULL) {
        const char *why = (rc == 1ULL) ? "heap exhausted (try --heap-mb N)"
                        : (rc == 2ULL) ? "stack exhausted"
                        : (rc == 3ULL) ? "natOverflow"
                        : (rc == 4ULL) ? "trap"
                                       : "unknown runtime stop";
        fprintf(stderr, "lean-frontend-native (%s): runtime stop status=%" PRIu64 " (%s)\n",
                name, rc, why);
        munmap(region, (size_t)heap_bytes);
        *err_code = 4;
        return false;
    }

    uint8_t *resp     = NULL;
    size_t   resp_len = 0u;
    size_t   resp_map = 0u;
    if (!decode_output_bytearray(name, out_word, &resp, &resp_len, &resp_map)) {
        munmap(region, (size_t)heap_bytes);
        *err_code = 4;
        return false;
    }
    munmap(region, (size_t)heap_bytes);

    if (resp_len < 5u) {
        fprintf(stderr, "lean-frontend-native (%s): truncated response (%zu bytes)\n",
                name, resp_len);
        if (resp) munmap(resp, resp_map);
        *err_code = 4;
        return false;
    }

    uint8_t  status  = resp[0];
    uint32_t msg_len = get_u32_le(resp + 1u);
    if ((size_t)5u + (size_t)msg_len > resp_len) {
        fprintf(stderr, "lean-frontend-native (%s): malformed response msg_len=%" PRIu32 "\n",
                name, msg_len);
        munmap(resp, resp_map);
        *err_code = 4;
        return false;
    }

    const uint8_t *msg_ptr     = resp + 5u;
    const uint8_t *payload_ptr = resp + 5u + (size_t)msg_len;
    size_t         payload_len = resp_len - (size_t)5u - (size_t)msg_len;

    if (status != 0u) {
        fprintf(stderr, "lean-frontend-native (%s): ", name);
        if (msg_len > 0u) {
            (void)fwrite(msg_ptr, 1u, (size_t)msg_len, stderr);
        }
        fprintf(stderr, "\n");
        munmap(resp, resp_map);
        *err_code = (int)status;
        return false;
    }

    if (emit_stats && msg_len > 0u) {
        (void)fwrite(msg_ptr, 1u, (size_t)msg_len, stats_stream);
        fprintf(stats_stream, " (%" PRIu64 " ms)\n", elapsed_ms);
        fflush(stats_stream);
    }

    out->map_base    = resp;
    out->map_len     = resp_map;
    out->payload     = payload_ptr;
    out->payload_len = payload_len;
    return true;
}

typedef struct {
    const FeOpts  *opts;
    const uint8_t *req_buf;
    size_t         req_len;
    int            exit_code;
} WorkerTask;

static void *frontend_worker(void *arg) {
    WorkerTask *task = (WorkerTask *)arg;
    const FeOpts *opts = task->opts;
    uint64_t t_all = monotonic_ms();
    int err = 0;

    bool to_stdout = (opts->mode == MODE_SHOW_PRE && opts->out_path == NULL);
    FILE *stats_stream = to_stdout ? stderr : stdout;

    const uint8_t *elab_in_ptr = task->req_buf;
    size_t         elab_in_len = task->req_len;
    StageOutput st0;
    memset(&st0, 0, sizeof(st0));
    bool ran_st0 = false;

    if (opts->mode == MODE_FULL_LEAN || opts->mode == MODE_EMIT_PRE ||
        opts->mode == MODE_SHOW_PRE || opts->mode == MODE_FROM_PRE_SEXPR) {
        if (!run_stage("preixon", fe0_cx_init, fe0_run, opts->heap_mb,
                       task->req_buf, task->req_len, opts->stats, stats_stream, &st0, &err)) {
            task->exit_code = err;
            return NULL;
        }
        ran_st0 = true;

        if (opts->mode == MODE_EMIT_PRE || opts->mode == MODE_SHOW_PRE) {
            bool ok = false;
            if (to_stdout) {
                ok = write_fd_all(1, "stdout", st0.payload, st0.payload_len);
            } else {
                ok = write_file_all(opts->out_path, st0.payload, st0.payload_len);
            }
            if (ok && opts->stats) {
                fprintf(stats_stream, "lean-frontend-native: wrote %s (%zu bytes) in %" PRIu64 " ms\n",
                        to_stdout ? "stdout" : opts->out_path, st0.payload_len, monotonic_ms() - t_all);
            }
            free_stage_output(&st0);
            task->exit_code = ok ? 0 : 1;
            return NULL;
        }
        elab_in_ptr = st0.payload;
        elab_in_len = st0.payload_len;
    }

    StageOutput st1;
    bool elab_ok = run_stage("elab", fe1_cx_init, fe1_run, opts->heap_mb,
                             elab_in_ptr, elab_in_len, opts->stats, stats_stream, &st1, &err);
    if (ran_st0) {
        free_stage_output(&st0);
    }
    if (!elab_ok) {
        task->exit_code = err;
        return NULL;
    }

    StageOutput st2;
    bool emit_ok = run_stage("emit", fe2_cx_init, fe2_run, opts->heap_mb,
                             st1.payload, st1.payload_len, opts->stats, stats_stream, &st2, &err);
    free_stage_output(&st1);
    if (!emit_ok) {
        task->exit_code = err;
        return NULL;
    }

    bool wrote = write_file_all(opts->out_path, st2.payload, st2.payload_len);
    if (wrote && opts->stats) {
        fprintf(stats_stream, "lean-frontend-native: wrote %s (%zu bytes) in %" PRIu64 " ms\n",
                opts->out_path, st2.payload_len, monotonic_ms() - t_all);
    }
    free_stage_output(&st2);
    task->exit_code = wrote ? 0 : 1;
    return NULL;
}

int main(int argc, char **argv) {
    FeOpts opts;
    int pr = parse_cli(argc, argv, &opts);
    if (pr < 0) return 0;
    if (pr != 0) return pr;

    uint8_t *src_buf     = NULL;
    size_t   src_len     = 0u;
    size_t   src_map_len = 0u;
    if (!read_file_all(opts.in_path, &src_buf, &src_len, &src_map_len)) {
        return 1;
    }

    size_t main_len = opts.main_name ? strlen(opts.main_name) : 0u;
    size_t req_len  = 3u + main_len + src_len;
    size_t req_map  = (req_len + 4095u) & ~(size_t)4095u;
    uint8_t *req_buf = (uint8_t *)mmap(NULL, req_map, PROT_READ | PROT_WRITE,
                                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (req_buf == MAP_FAILED) {
        fprintf(stderr, "lean-frontend-native: mmap failed for request buffer\n");
        munmap(src_buf, src_map_len);
        return 4;
    }

    req_buf[0] = opts.flags;
    put_u16_le(req_buf + 1u, (uint16_t)main_len);
    if (main_len > 0u) {
        memcpy(req_buf + 3u, opts.main_name, main_len);
    }
    if (src_len > 0u) {
        memcpy(req_buf + 3u + main_len, src_buf, src_len);
    }
    munmap(src_buf, src_map_len);

    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0 ||
        pthread_attr_setstacksize(&attr, (size_t)WORKER_STACK_BYTES) != 0) {
        fprintf(stderr, "lean-frontend-native: failed to configure worker thread stack\n");
        munmap(req_buf, req_map);
        return 4;
    }

    WorkerTask task = {
        .opts      = &opts,
        .req_buf   = req_buf,
        .req_len   = req_len,
        .exit_code = 4,
    };
    pthread_t th;
    int cr = pthread_create(&th, &attr, frontend_worker, &task);
    pthread_attr_destroy(&attr);
    if (cr != 0) {
        fprintf(stderr, "lean-frontend-native: pthread_create failed (err=%d)\n", cr);
        munmap(req_buf, req_map);
        return 4;
    }
    (void)pthread_join(th, NULL);
    munmap(req_buf, req_map);
    return task.exit_code;
}

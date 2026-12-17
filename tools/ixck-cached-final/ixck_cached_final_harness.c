/*
 * Production Option-A C11 + pthread `mprotect(PROT_READ)` host runner for
 * IxCC-x86 (`--nat-cells`) compiled `CachedFinal` (`ixck_cached_final.o`).
 *
 * 4-root placed ABI (`-DIXCC_NAT_CELLS`):
 *   - `cx_cached_final_env_empty.placed(region, cap_tagged) -> PhaseAEnv`
 *   - `cx_cached_final_env_add_batch.placed(region, env, words_arr, byte_len_tagged) -> PhaseAEnv`
 *   - `cx_cached_final_check_batch.placed(region, env, lo_tagged, hi_tagged, fuel_tagged) -> Nat`
 *       returns `hi - lo` on 100% accept, or `0x80000000 | failedIdx` on first rejection
 *   - `cx_cached_final_selftest.placed(region, case_tagged) -> Nat`
 *       `case 0`: positive check -> `1`; `case 1`: adversarial reject -> `0`
 *
 * Architecture:
 *   Phase A (serial, single `env_region`):
 *     1. `mmap(MAP_NORESERVE)` + `MADV_HUGEPAGE` + `cx_init`.
 *     2. Call `cx_cached_final_env_empty.placed`, then stream all bounded chunks
 *        (`.cfk1`, `.cfkc`, `.ixk1`, `.ixkc`, or `.ixe` framed into `IXEB` batches)
 *        into `cx_cached_final_env_add_batch.placed`.
 *     3. Release raw Phase-A input chunk buffers to minimize peak RSS.
 *     4. Walk all live heap cells reachable from `env_word` inside `env_region`,
 *        marking every cell immortal (`rc := INT32_MIN`), and hardware-seal the
 *        entire region with `mprotect(env_region, env_region_bytes, PROT_READ)`.
 *
 *   Phase B (`W` pthread workers, per-worker private regions):
 *     1. Each worker maps its own private `worker_region` and calls `cx_init` once.
 *     2. Workers dynamically claim `[lo, hi)` task ranges (`--batch-size N`) via an
 *        atomic cursor and call `cx_cached_final_check_batch.placed` over the
 *        `PROT_READ`-sealed `PhaseAEnv` with zero Phase-B decoding and warm caches.
 *     3. Reports `phase_a_s`, `immortal_s`, `immortal_cells`, `env_bump_bytes`,
 *        `phase_b_wall_s`, `phase_b_cpu_s`, `user_cpu_s`, `sys_cpu_s`, `proc_cpu_s`,
 *        `peak_rss_mib`, `max_worker_bump`, and top-20 slowest chunks.
 *
 * Build:
 *   cc -O3 -std=c11 -Wall -Wextra -Werror -pthread -DIXCC_NAT_CELLS \
 *      tools/ixck-cached-final/ixck_cached_final_harness.c \
 *      tools/ixck-cached-final/ixe_loader.c \
 *      ixck_cached_final.o -o ixck_cached_final_driver
 */

#define _GNU_SOURCE
#include "ixe_loader.h"

#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef struct {
  uint64_t status;
  uint64_t value;
} cx_result;

extern cx_result cx_init(void *region, uint64_t size, uint64_t stack_budget);
extern cx_result cx_drop(void *region, uint64_t word);

#ifdef IXCC_NAT_CELLS
extern cx_result cx_cf_env_empty_placed(void *region, uint64_t cap_tagged)
    __asm__("cx_cached_final_env_empty.placed");
extern cx_result cx_cf_env_add_batch_placed(void *region, uint64_t env_word,
                                            uint64_t words_arr, uint64_t byte_len_tagged)
    __asm__("cx_cached_final_env_add_batch.placed");
extern cx_result cx_cf_check_batch_placed(void *region, uint64_t env_word,
                                          uint64_t lo_tagged, uint64_t hi_tagged,
                                          uint64_t fuel_tagged)
    __asm__("cx_cached_final_check_batch.placed");
extern cx_result cx_cf_selftest_placed(void *region, uint64_t case_tagged)
    __asm__("cx_cached_final_selftest.placed");
#else
extern cx_result cx_cf_env_empty_placed(void *region, uint64_t cap_tagged)
    __asm__("cx_cached_final_env_empty");
extern cx_result cx_cf_env_add_batch_placed(void *region, uint64_t env_word,
                                            uint64_t words_arr, uint64_t byte_len_tagged)
    __asm__("cx_cached_final_env_add_batch");
extern cx_result cx_cf_check_batch_placed(void *region, uint64_t env_word,
                                          uint64_t lo_tagged, uint64_t hi_tagged,
                                          uint64_t fuel_tagged)
    __asm__("cx_cached_final_check_batch");
extern cx_result cx_cf_selftest_placed(void *region, uint64_t case_tagged)
    __asm__("cx_cached_final_selftest");
#endif

/* Context block offsets matching `IxCC/Rt/Layout.lean` (`ctx = region + 64`). */
#define CX_BUDGET_OFFSET (64u - 48u)
#define CX_BUMP_OFFSET   (64u - 40u)

/* Rejection sentinel returned by `cx_cached_final_check_batch.placed`:
 * bit 31 set => `failedIdx = result & 0x7FFFFFFF`. */
#define CF_CHECK_ERR_BIT  0x80000000ULL
#define CF_CHECK_ERR_MASK 0x7FFFFFFFULL

static inline uint64_t tag_nat(uint64_t n) {
  return (n << 1) | 1ULL;
}

#ifdef IXCC_NAT_CELLS
#define ARG_NAT(n) tag_nat((uint64_t)(n))
#else
#define ARG_NAT(n) ((uint64_t)(n))
#endif

static uint64_t untag_nat_or_die(uint64_t w, const char *ctx) {
  if ((w & 1ULL) != 0ULL) {
    return w >> 1;
  }
  if (w == 0ULL) {
    fprintf(stderr, "%s: expected immediate/BigNat Nat, got NULL word\n", ctx);
    exit(4);
  }
  /* 1-limb BigNat cell (`scan = 0`, `nlimbs = 1`): payload limb sits at `cell[3]`. */
  const uint64_t *cell = (const uint64_t *)(uintptr_t)w;
  uint64_t scan = cell[0] & 0xFFULL;
  uint64_t nlimbs = cell[1];
  if (scan == 0ULL && nlimbs == 1ULL) {
    return cell[3];
  }
  fprintf(stderr, "%s: expected Nat, got word %#" PRIx64 " (scan=%" PRIu64 ", nlimbs=%" PRIu64 ")\n",
          ctx, w, scan, nlimbs);
  exit(4);
}

static const char *status_name(uint64_t st) {
  static const char *const names[] = {
      "ok", "heap exhausted", "stack exhausted", "natOverflow", "trap"};
  return st < 5u ? names[st] : "unknown";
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
  uint8_t *region = mmap(NULL, (size_t)size_bytes, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (region == MAP_FAILED) {
    perror("mmap region");
    exit(2);
  }
#ifdef MADV_HUGEPAGE
  (void)madvise(region, (size_t)size_bytes, MADV_HUGEPAGE);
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
 * Graph-walk immortalizer over all live cells reachable from `root` inside `[lo, hi)`.
 * Sets `rc := INT32_MIN` (`0x80000000`) in bits 63..32 of every reachable header word
 * so IxCC's `inc`, `dec`, `decArr`, and `isUnique` treat the graph as strictly read-only.
 *
 * Skips child scans on BOTH `scan == 0` (packed arrays & leaves) AND `cls == 0x7E`
 * (BigNat cells), scanning children only when `scan != 0`.
 */
static size_t ixcc_mark_immortal(uint64_t root, uint8_t *lo, uint8_t *hi) {
  if ((root & 1ULL) != 0ULL || root == 0ULL) {
    return 0;
  }
  size_t cap = 65536u;
  size_t sp = 0u;
  uint64_t *stack = malloc(cap * sizeof(uint64_t));
  if (!stack) {
    perror("malloc immortalizer worklist");
    exit(2);
  }
  stack[sp++] = root;
  size_t marked = 0u;

  while (sp > 0u) {
    uint64_t w = stack[--sp];
    if ((w & 1ULL) != 0ULL || w == 0ULL) continue;
    uint8_t *p = (uint8_t *)(uintptr_t)w;
    if (p < lo || p >= hi) continue;

    uint64_t *cell = (uint64_t *)(uintptr_t)w;
    uint64_t h = cell[0];
    if ((h & IXCC_RC_IMMORTAL_MASK) != 0ULL) continue;

    cell[0] = (h & 0x00000000FFFFFFFFULL) | IXCC_RC_IMMORTAL_MASK;
    marked++;

    uint64_t scan = h & 0xFFULL;
    uint64_t cls = (h >> 8) & 0xFFULL;
    if (scan == 0ULL || cls == 0x7EULL) {
      continue; /* leaf / packed array / BigNat limb cell */
    }
    uint64_t count = 0u;
    const uint64_t *children = NULL;
    if (scan == 0xFFULL) {
      count = cell[1];
      children = cell + 3;
    } else {
      count = scan;
      children = cell + 1;
    }

    for (uint64_t i = 0; i < count; i++) {
      uint64_t child = children[i];
      if ((child & 1ULL) == 0ULL && child != 0ULL) {
        if (sp == cap) {
          size_t new_cap = cap * 2u;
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

/* Hardware `mprotect(PROT_READ)` negative control: fork a child process and attempt
 * a 1-byte write to the sealed `env_region` (targeting the live `env_word` cell when
 * in-region); verify the kernel terminates the child with `SIGSEGV`. */
static int verify_mprotect_sigsegv(uint8_t *env_region, uint64_t env_region_bytes,
                                   uint64_t env_word) {
  fflush(stdout);
  fflush(stderr);
  pid_t pid = fork();
  if (pid < 0) {
    perror("fork for mprotect negative control");
    return -1;
  }
  if (pid == 0) {
    struct rlimit no_core = {0, 0};
    (void)setrlimit(RLIMIT_CORE, &no_core);
    volatile uint8_t *probe = (volatile uint8_t *)env_region;
    if ((env_word & 1ULL) == 0ULL && env_word != 0ULL) {
      uint8_t *p = (uint8_t *)(uintptr_t)env_word;
      if (p >= env_region && p < env_region + env_region_bytes) {
        probe = (volatile uint8_t *)p;
      }
    }
    *probe = 0x5Au; /* MUST fault with SIGSEGV under PROT_READ */
    _exit(0);
  }
  int wstatus = 0;
  while (waitpid(pid, &wstatus, 0) < 0) {
    if (errno == EINTR) continue;
    perror("waitpid mprotect negative control");
    return -1;
  }
  if (WIFSIGNALED(wstatus) && WTERMSIG(wstatus) == SIGSEGV) {
    return 0;
  }
  fprintf(stderr, "verify-mprotect FAILED: child write to PROT_READ region did NOT SIGSEGV "
                  "(wstatus=0x%x)\n", wstatus);
  return -1;
}

/* ---- Phase-B dynamic work-stealing pthread pool ---- */

typedef struct {
  uint64_t lo;
  uint64_t hi;
} task_slice;

typedef struct {
  uint64_t          env_word;
  const task_slice *slices;
  size_t            num_slices;
  double           *slice_cpu_sec;
  uint64_t          total_jobs;
  uint64_t          fuel;
  uint64_t          worker_region_bytes;
  uint64_t          stack_budget;
  uint64_t          next_job;
  uint64_t          done_jobs;
  double            phase_b_t0;
  int               any_error;
} pool_shared;

typedef struct {
  int          tid;
  pool_shared *shared;
  uint64_t     checked_tasks;
  uint64_t     jobs_done;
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
  while (1) {
    uint64_t job = __atomic_fetch_add(&sh->next_job, 1ULL, __ATOMIC_RELAXED);
    if (job >= sh->total_jobs) break;
    size_t sidx = (size_t)(job % (uint64_t)sh->num_slices);
    task_slice sl = sh->slices[sidx];
    uint64_t expected = sl.hi - sl.lo;

    double tc0 = sh->slice_cpu_sec ? now_thread_cpu_sec() : 0.0;
    cx_result r = cx_cf_check_batch_placed(region, sh->env_word,
                                           ARG_NAT(sl.lo), ARG_NAT(sl.hi), fuel_t);
    if (sh->slice_cpu_sec && job < (uint64_t)sh->num_slices) {
      sh->slice_cpu_sec[sidx] = now_thread_cpu_sec() - tc0;
    }
    if (r.status != 0) {
      fprintf(stderr, "[worker %d] cx_cached_final_check_batch [%" PRIu64 ", %" PRIu64
                      ") failed: status=%" PRIu64 " (%s)\n",
              wa->tid, sl.lo, sl.hi, r.status, status_name(r.status));
      __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
      break;
    }
    uint64_t ret = untag_nat_or_die(r.value, "cx_cached_final_check_batch");
    if ((ret & CF_CHECK_ERR_BIT) != 0ULL) {
      uint64_t failed_idx = ret & CF_CHECK_ERR_MASK;
      fprintf(stderr, "[worker %d] slice %zu [%" PRIu64 ", %" PRIu64
                      ") rejected at task_idx=%" PRIu64 "\n",
              wa->tid, sidx, sl.lo, sl.hi, failed_idx);
      __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
      break;
    }
    if (ret != expected) {
      fprintf(stderr, "[worker %d] slice %zu [%" PRIu64 ", %" PRIu64
                      ") accepted %" PRIu64 " / %" PRIu64 "\n",
              wa->tid, sidx, sl.lo, sl.hi, ret, expected);
      __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
      break;
    }
    wa->checked_tasks += ret;
    wa->jobs_done++;
    uint64_t done = __atomic_add_fetch(&sh->done_jobs, 1ULL, __ATOMIC_RELAXED);
    if (sh->total_jobs >= 200u && (done % 200u == 0u || done == sh->total_jobs)) {
      fprintf(stderr, "  [phase_b] slices %" PRIu64 "/%" PRIu64 " s=%.2f\n",
              done, sh->total_jobs, now_mono_sec() - sh->phase_b_t0);
    }
  }
  double c1 = now_thread_cpu_sec();
  wa->cpu_sec = c1 - c0;
  wa->bump_bytes = read_region_bump(region) - bump0;
  munmap(region, (size_t)sh->worker_region_bytes);
  return NULL;
}

/* ---- Threaded selftest benchmark worker ---- */

typedef struct {
  int      tid;
  uint64_t reps;
  uint64_t case_id;
  uint64_t region_bytes;
  uint64_t stack_budget;
  uint64_t accepted;
  double   cpu_sec;
  uint64_t bump_bytes;
  int      error;
} selftest_worker_arg;

static void *selftest_bench_worker(void *raw_arg) {
  selftest_worker_arg *wa = (selftest_worker_arg *)raw_arg;
  uint8_t *region = alloc_and_init_region(wa->region_bytes, wa->stack_budget);
  cx_result rw = cx_cf_selftest_placed(region, ARG_NAT(wa->case_id));
  if (rw.status != 0) {
    fprintf(stderr, "[selftest worker %d] warmup status=%" PRIu64 " (%s)\n",
            wa->tid, rw.status, status_name(rw.status));
    wa->error = 1;
    munmap(region, (size_t)wa->region_bytes);
    return NULL;
  }
  uint64_t b0 = read_region_bump(region);
  double c0 = now_thread_cpu_sec();
  uint64_t ok = 0;
  for (uint64_t i = 0; i < wa->reps; i++) {
    cx_result r = cx_cf_selftest_placed(region, ARG_NAT(wa->case_id));
    if (r.status != 0) {
      fprintf(stderr, "[selftest worker %d] iter %" PRIu64 " status=%" PRIu64 " (%s)\n",
              wa->tid, i, r.status, status_name(r.status));
      wa->error = 1;
      break;
    }
    ok += untag_nat_or_die(r.value, "cx_cached_final_selftest");
  }
  double c1 = now_thread_cpu_sec();
  wa->accepted = ok;
  wa->cpu_sec = c1 - c0;
  wa->bump_bytes = read_region_bump(region) - b0;
  munmap(region, (size_t)wa->region_bytes);
  return NULL;
}

static void print_hex32(const uint8_t h[32]) {
  for (int i = 0; i < 32; i++) {
    printf("%02x", (unsigned)h[i]);
  }
}

static void print_usage(const char *prog) {
  fprintf(stderr,
          "usage:\n"
          "  %s --selftest <caseId>\n"
          "  %s --bench-selftest <reps_per_worker> [--case <id>] [-t <workers>]\n"
          "  %s --ixe-info <file.ixe>\n"
          "  %s --verify-mprotect [-t <workers>] [--reps <R>] [--fuel <F>] [--boxed-w32|--packed-w32]\n"
          "  %s --env <file.cfk1|.cfkc|.ixk1|.ixkc|.ixe> [-t <workers>] [--reps <R>]\n"
          "     [--batch-size <N>] [--fuel <F>] [--max-chunks <C>] [--max-chunk-mib <M>]\n"
          "     [--env-region-gib <G>] [--worker-region-gib <G>] [--boxed-w32|--packed-w32]\n",
          prog, prog, prog, prog, prog);
}

int main(int argc, char **argv) {
  const char *env_path = NULL;
  const char *ixe_info_path = NULL;
  int mode_selftest = 0;
  int mode_bench_selftest = 0;
  int mode_verify_mprotect = 0;
  int packed_w32 =
#ifdef IXCC_PACKED_W32
      1;
#else
      0; /* Default `.boxed` for `--nat-cells` export params */
#endif
  uint64_t selftest_arg = 0;
  uint64_t bench_case_id = 0;
  int workers = 1;
  uint64_t reps = 1;
  uint64_t batch_size = 256;
  uint64_t fuel = 100000;
  uint64_t max_chunks = 0;
  uint64_t max_chunk_mib = 16;
  uint64_t env_region_gib = 32;
  uint64_t worker_region_gib = 8;

  const char *env_gib = getenv("IXCK_CF_REGION_GIB");
  if (env_gib && *env_gib) {
    uint64_t g = strtoull(env_gib, NULL, 10);
    if (g >= 1u) {
      env_region_gib = g;
      worker_region_gib = g;
    }
  }

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--selftest") == 0 && i + 1 < argc) {
      mode_selftest = 1;
      selftest_arg = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--bench-selftest") == 0 && i + 1 < argc) {
      mode_bench_selftest = 1;
      selftest_arg = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--case") == 0 && i + 1 < argc) {
      bench_case_id = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--ixe-info") == 0 && i + 1 < argc) {
      ixe_info_path = argv[++i];
    } else if (strcmp(argv[i], "--verify-mprotect") == 0) {
      mode_verify_mprotect = 1;
    } else if (strcmp(argv[i], "--packed-w32") == 0) {
      packed_w32 = 1;
    } else if (strcmp(argv[i], "--boxed-w32") == 0) {
      packed_w32 = 0;
    } else if (strcmp(argv[i], "--env") == 0 && i + 1 < argc) {
      env_path = argv[++i];
    } else if ((strcmp(argv[i], "-t") == 0 || strcmp(argv[i], "--workers") == 0) && i + 1 < argc) {
      workers = atoi(argv[++i]);
      if (workers < 1) workers = 1;
    } else if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      reps = strtoull(argv[++i], NULL, 10);
      if (reps < 1u) reps = 1u;
    } else if (strcmp(argv[i], "--batch-size") == 0 && i + 1 < argc) {
      batch_size = strtoull(argv[++i], NULL, 10);
      if (batch_size < 1u) batch_size = 1u;
    } else if (strcmp(argv[i], "--fuel") == 0 && i + 1 < argc) {
      fuel = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--max-chunks") == 0 && i + 1 < argc) {
      max_chunks = strtoull(argv[++i], NULL, 10);
    } else if (strcmp(argv[i], "--max-chunk-mib") == 0 && i + 1 < argc) {
      max_chunk_mib = strtoull(argv[++i], NULL, 10);
      if (max_chunk_mib < 1u) max_chunk_mib = 1u;
      if (max_chunk_mib > 64u) max_chunk_mib = 64u;
    } else if (strcmp(argv[i], "--env-region-gib") == 0 && i + 1 < argc) {
      env_region_gib = strtoull(argv[++i], NULL, 10);
      if (env_region_gib < 1u) env_region_gib = 1u;
    } else if (strcmp(argv[i], "--worker-region-gib") == 0 && i + 1 < argc) {
      worker_region_gib = strtoull(argv[++i], NULL, 10);
      if (worker_region_gib < 1u) worker_region_gib = 1u;
    } else {
      print_usage(argv[0]);
      return 2;
    }
  }

  /* Mode 0: Pure-C `.ixe` header & section validator */
  if (ixe_info_path) {
    double t0 = now_mono_sec();
    ixe_summary s;
    if (ixe_inspect_file(ixe_info_path, &s) != 0) {
      return 1;
    }
    double t1 = now_mono_sec();
    printf("ixe_ok=1 path=%s version=%" PRIu64 " file_bytes=%" PRIu64 " parse_s=%.6f "
           "assumptions=%" PRIu64 " has_main=%d has_binding=%d binding_bytes=%" PRIu64
           " blobs=%" PRIu64 " blob_bytes=%" PRIu64 " consts=%" PRIu64 " const_bytes=%" PRIu64
           " anon_hints=%" PRIu64 " names=%" PRIu64 " named=%" PRIu64 " comms=%" PRIu64
           " has_circuit_meta=%d circuit_meta_bytes=%" PRIu64 " root=",
           ixe_info_path, s.version, s.file_bytes, t1 - t0,
           s.num_assumptions, s.has_main, s.has_binding, s.binding_bytes,
           s.num_blobs, s.total_blob_bytes, s.num_consts, s.total_const_bytes,
           s.num_anon_hints, s.num_names, s.num_named, s.num_comms,
           s.has_circuit_meta, s.circuit_meta_bytes);
    print_hex32(s.stored_root);
    printf("\n");
    return 0;
  }

  uint64_t stack_budget = query_stack_budget();
  uint64_t worker_region_bytes = worker_region_gib << 30;
  uint64_t env_region_bytes = env_region_gib << 30;

  /* Mode 1: Single self-test case */
  if (mode_selftest) {
    uint8_t *region = alloc_and_init_region(worker_region_bytes, stack_budget);
    uint64_t bump0 = read_region_bump(region);
    double w0 = now_mono_sec();
    double c0 = now_thread_cpu_sec();
    cx_result r = cx_cf_selftest_placed(region, ARG_NAT(selftest_arg));
    double c1 = now_thread_cpu_sec();
    double w1 = now_mono_sec();
    uint64_t bump1 = read_region_bump(region);
    if (r.status != 0) {
      fprintf(stderr, "selftest %" PRIu64 " failed: status=%" PRIu64 " (%s)\n",
              selftest_arg, r.status, status_name(r.status));
      munmap(region, (size_t)worker_region_bytes);
      return 10 + (int)r.status;
    }
    uint64_t val = untag_nat_or_die(r.value, "selftest");
    printf("selftest case=%" PRIu64 " result=%" PRIu64 " wall_ms=%.3f cpu_ms=%.3f bump_bytes=%" PRIu64 "\n",
           selftest_arg, val, (w1 - w0) * 1e3, (c1 - c0) * 1e3, bump1 - bump0);
    munmap(region, (size_t)worker_region_bytes);
    return 0;
  }

  /* Mode 2: Multi-threaded self-test benchmark */
  if (mode_bench_selftest) {
    pthread_t *threads = calloc((size_t)workers, sizeof(pthread_t));
    selftest_worker_arg *args = calloc((size_t)workers, sizeof(selftest_worker_arg));
    if (!threads || !args) {
      perror("calloc selftest workers");
      return 2;
    }
    double w0 = now_mono_sec();
    for (int t = 0; t < workers; t++) {
      args[t].tid = t;
      args[t].reps = selftest_arg;
      args[t].case_id = bench_case_id;
      args[t].region_bytes = worker_region_bytes;
      args[t].stack_budget = stack_budget;
      if (pthread_create(&threads[t], NULL, selftest_bench_worker, &args[t]) != 0) {
        perror("pthread_create");
        return 2;
      }
    }
    uint64_t total_ok = 0;
    uint64_t max_bump = 0;
    double sum_cpu = 0.0;
    int err = 0;
    for (int t = 0; t < workers; t++) {
      pthread_join(threads[t], NULL);
      total_ok += args[t].accepted;
      sum_cpu += args[t].cpu_sec;
      if (args[t].bump_bytes > max_bump) max_bump = args[t].bump_bytes;
      if (args[t].error) err = 1;
    }
    double w1 = now_mono_sec();
    double wall = w1 - w0;
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    printf("bench_selftest case=%" PRIu64 " workers=%d reps_per_worker=%" PRIu64
           " ok=%" PRIu64 " wall_s=%.6f cpu_s=%.6f cpu_us_per_check=%.3f checks_per_sec=%.1f"
           " max_worker_bump=%" PRIu64 " peak_rss_mib=%.2f\n",
           bench_case_id, workers, selftest_arg, total_ok, wall, sum_cpu,
           total_ok ? (sum_cpu * 1e6 / (double)total_ok) : 0.0,
           wall > 0.0 ? ((double)total_ok / wall) : 0.0,
           max_bump, (double)ru.ru_maxrss / 1024.0);
    free(threads);
    free(args);
    return err ? 1 : 0;
  }

  /* Mode 3 & 4: Full Option-A Phase A (load + immortalize + mprotect) -> Phase B (pthreads) */
#ifndef IXCC_NAT_CELLS
  if (mode_verify_mprotect || env_path) {
    fprintf(stderr,
            "error: --verify-mprotect and --env require ArgRep.word (.placed) multi-root exports\n"
            "  rebuild with -DIXCC_NAT_CELLS against a .placed --nat-cells object.\n");
    return 2;
  }
#endif

  cf_chunk_list env_chunks;
  memset(&env_chunks, 0, sizeof(env_chunks));

  if (mode_verify_mprotect) {
    env_chunks.count = 1u;
    env_chunks.items = calloc(1u, sizeof(cf_chunk));
    if (!env_chunks.items) {
      perror("calloc verify chunk");
      return 2;
    }
    env_chunks.items[0] = cf_make_builtin_verify_chunk(1, packed_w32);
    env_chunks.total_bytes = (uint64_t)env_chunks.items[0].byte_len;
    env_chunks.total_decls = env_chunks.items[0].decl_count;
    env_chunks.total_tasks = env_chunks.items[0].task_count;
    env_chunks.format = CF_FMT_CFK1;
  } else if (env_path) {
    size_t chunk_cap = (size_t)(max_chunk_mib << 20);
    if (cf_load_chunks_file(env_path, packed_w32, chunk_cap, max_chunks, &env_chunks) != 0) {
      return 2;
    }
    if (env_chunks.total_tasks == 0) {
      fprintf(stderr, "%s: loaded %zu chunks (%s) with 0 checkable tasks\n",
              env_path, env_chunks.count, cf_format_name(env_chunks.format));
      cf_free_chunk_list(&env_chunks);
      return 2;
    }
  } else {
    print_usage(argv[0]);
    return 2;
  }

  /* ---- Phase A: serial build of shared PhaseAEnv ---- */
  double t_a0 = now_mono_sec();
  uint8_t *env_region = alloc_and_init_region(env_region_bytes, stack_budget);
  uint64_t env_bump0 = read_region_bump(env_region);

  cx_result r_empty = cx_cf_env_empty_placed(env_region, ARG_NAT(env_chunks.total_decls + 128u));
  if (r_empty.status != 0) {
    fprintf(stderr, "cx_cached_final_env_empty failed: status=%" PRIu64 " (%s)\n",
            r_empty.status, status_name(r_empty.status));
    munmap(env_region, (size_t)env_region_bytes);
    cf_free_chunk_list(&env_chunks);
    return 10 + (int)r_empty.status;
  }
  uint64_t env_word = r_empty.value;

  for (size_t i = 0; i < env_chunks.count; i++) {
    const cf_chunk *ch = &env_chunks.items[i];
    cx_result r_add = cx_cf_env_add_batch_placed(env_region, env_word,
                                                 (uint64_t)(uintptr_t)ch->cell,
                                                 ARG_NAT(ch->byte_len));
    if (r_add.status != 0) {
      fprintf(stderr, "cx_cached_final_env_add_batch chunk %zu failed: status=%" PRIu64 " (%s)\n",
              i, r_add.status, status_name(r_add.status));
      munmap(env_region, (size_t)env_region_bytes);
      cf_free_chunk_list(&env_chunks);
      return 10 + (int)r_add.status;
    }
    env_word = r_add.value;
    if (env_chunks.count >= 200u && ((i + 1u) % 250u == 0u || i + 1u == env_chunks.count)) {
      fprintf(stderr, "  [phase_a] chunk %zu/%zu s=%.2f bump_mib=%.1f\n",
              i + 1u, env_chunks.count, now_mono_sec() - t_a0,
              (double)(read_region_bump(env_region) - env_bump0) / (1024.0 * 1024.0));
    }
  }
  uint64_t env_bump = read_region_bump(env_region) - env_bump0;
  uint64_t total_decls = env_chunks.total_decls;
  uint64_t total_tasks = env_chunks.total_tasks;
  cf_file_format fmt = env_chunks.format;

  /* Free raw Phase-A input buffers before sealing and launching Phase B. */
  cf_free_chunk_list(&env_chunks);

  double t_imm0 = now_mono_sec();
  size_t immortal_cells = ixcc_mark_immortal(env_word, env_region, env_region + env_region_bytes);
  if (mprotect(env_region, (size_t)env_region_bytes, PROT_READ) != 0) {
    perror("mprotect(PROT_READ) on env_region");
    munmap(env_region, (size_t)env_region_bytes);
    return 2;
  }
  double t_a1 = now_mono_sec();
  double immortal_s = t_a1 - t_imm0;

  /* ---- Negative controls in `--verify-mprotect` mode ---- */
  int hw_sigsegv_ok = 0;
  int neg_ctrl_ok = 0;
  if (mode_verify_mprotect) {
    /* 1. Hardware PROT_READ enforcement via forked child write probe -> SIGSEGV */
    if (verify_mprotect_sigsegv(env_region, env_region_bytes, env_word) != 0) {
      munmap(env_region, (size_t)env_region_bytes);
      return 1;
    }
    hw_sigsegv_ok = 1;

    /* 2a. Selftest adversarial reject control (caseId = 1 -> 0) */
    uint8_t *neg_region = alloc_and_init_region(worker_region_bytes, stack_budget);
    cx_result r_st1 = cx_cf_selftest_placed(neg_region, ARG_NAT(1u));
    if (r_st1.status != 0 || untag_nat_or_die(r_st1.value, "selftest_neg") != 0ULL) {
      fprintf(stderr, "verify-mprotect FAILED: selftest(1) negative control was not rejected\n");
      munmap(neg_region, (size_t)worker_region_bytes);
      munmap(env_region, (size_t)env_region_bytes);
      return 1;
    }

    /* 2b. Adversarial invalid chunk under sealed PROT_READ PhaseAEnv -> error bit set */
    uint8_t *bad_env_reg = alloc_and_init_region(worker_region_bytes, stack_budget);
    cx_result r_be0 = cx_cf_env_empty_placed(bad_env_reg, ARG_NAT(16u));
    cf_chunk bad_ch = cf_make_builtin_verify_chunk(0, packed_w32);
    cx_result r_be1 = (r_be0.status == 0)
                          ? cx_cf_env_add_batch_placed(bad_env_reg, r_be0.value,
                                                       (uint64_t)(uintptr_t)bad_ch.cell,
                                                       ARG_NAT(bad_ch.byte_len))
                          : r_be0;
    free(bad_ch.cell);
    if (r_be1.status != 0) {
      fprintf(stderr, "verify-mprotect FAILED: could not load negative-control chunk\n");
      munmap(bad_env_reg, (size_t)worker_region_bytes);
      munmap(neg_region, (size_t)worker_region_bytes);
      munmap(env_region, (size_t)env_region_bytes);
      return 1;
    }
    (void)ixcc_mark_immortal(r_be1.value, bad_env_reg, bad_env_reg + worker_region_bytes);
    if (mprotect(bad_env_reg, (size_t)worker_region_bytes, PROT_READ) != 0) {
      perror("mprotect(PROT_READ) on bad_env_reg");
      munmap(bad_env_reg, (size_t)worker_region_bytes);
      munmap(neg_region, (size_t)worker_region_bytes);
      munmap(env_region, (size_t)env_region_bytes);
      return 2;
    }
    cx_result r_bad = cx_cf_check_batch_placed(neg_region, r_be1.value,
                                               ARG_NAT(0u), ARG_NAT(1u), ARG_NAT(fuel));
    munmap(bad_env_reg, (size_t)worker_region_bytes);
    munmap(neg_region, (size_t)worker_region_bytes);
    if (r_bad.status != 0 ||
        (untag_nat_or_die(r_bad.value, "neg_ctrl_batch") & CF_CHECK_ERR_BIT) == 0ULL) {
      fprintf(stderr, "verify-mprotect FAILED: invalid chunk was not rejected under PROT_READ\n");
      munmap(env_region, (size_t)env_region_bytes);
      return 1;
    }
    neg_ctrl_ok = 1;
  }

  /* ---- Build Phase-B `[lo, hi)` work-stealing slices ---- */
  size_t num_slices = (size_t)((total_tasks + batch_size - 1u) / batch_size);
  task_slice *slices = calloc(num_slices, sizeof(task_slice));
  if (!slices) {
    perror("calloc task slices");
    munmap(env_region, (size_t)env_region_bytes);
    return 2;
  }
  for (size_t s = 0; s < num_slices; s++) {
    uint64_t lo = (uint64_t)s * batch_size;
    uint64_t hi = lo + batch_size;
    if (hi > total_tasks) hi = total_tasks;
    slices[s].lo = lo;
    slices[s].hi = hi;
  }

  /* ---- Phase B: parallel checking across W pthread workers over PROT_READ PhaseAEnv ---- */
  pool_shared shared;
  memset(&shared, 0, sizeof(shared));
  shared.env_word = env_word;
  shared.slices = slices;
  shared.num_slices = num_slices;
  shared.slice_cpu_sec = (reps == 1u && num_slices >= 2u)
                             ? calloc(num_slices, sizeof(double))
                             : NULL;
  if (reps > UINT64_MAX / (uint64_t)num_slices) {
    fprintf(stderr, "error: num_slices * reps overflows uint64\n");
    free(slices);
    munmap(env_region, (size_t)env_region_bytes);
    return 2;
  }
  shared.total_jobs = (uint64_t)num_slices * reps;
  shared.fuel = fuel;
  shared.worker_region_bytes = worker_region_bytes;
  shared.stack_budget = stack_budget;

  pthread_t *threads = calloc((size_t)workers, sizeof(pthread_t));
  worker_arg *wargs = calloc((size_t)workers, sizeof(worker_arg));
  if (!threads || !wargs) {
    perror("calloc phase_b threads");
    return 2;
  }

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
    total_checked += wargs[t].checked_tasks;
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

  printf("option_a_ok=%d fmt=%s workers=%d batch_size=%" PRIu64 " env_decls=%" PRIu64
         " total_tasks=%" PRIu64 " immortal_cells=%zu env_bump_bytes=%" PRIu64
         " phase_a_s=%.6f immortal_s=%.6f checked_tasks=%" PRIu64
         " phase_b_wall_s=%.6f phase_b_cpu_s=%.6f user_cpu_s=%.6f sys_cpu_s=%.6f proc_cpu_s=%.6f"
         " cpu_us_per_task=%.3f tasks_per_sec=%.1f max_worker_bump=%" PRIu64 " peak_rss_mib=%.2f",
         shared.any_error ? 0 : 1,
         cf_format_name(fmt), workers, batch_size, total_decls, total_tasks,
         immortal_cells, env_bump, wall_a, immortal_s, total_checked,
         wall_b, sum_worker_cpu, user_cpu, sys_cpu, proc_cpu,
         total_checked ? (sum_worker_cpu * 1e6 / (double)total_checked) : 0.0,
         wall_b > 0.0 ? ((double)total_checked / wall_b) : 0.0,
         max_worker_bump, (double)ru.ru_maxrss / 1024.0);
  if (mode_verify_mprotect) {
    printf(" hw_sigsegv_ok=%d neg_ctrl_ok=%d", hw_sigsegv_ok, neg_ctrl_ok);
  }
  printf("\n");

  if (shared.slice_cpu_sec) {
    size_t top_n = num_slices < 20u ? num_slices : 20u;
    int *used = calloc(num_slices, sizeof(int));
    if (used) {
      printf("top_%zu_slowest_chunks:\n", top_n);
      for (size_t k = 0; k < top_n; k++) {
        size_t best = 0;
        double best_s = -1.0;
        for (size_t i = 0; i < num_slices; i++) {
          if (!used[i] && shared.slice_cpu_sec[i] > best_s) {
            best_s = shared.slice_cpu_sec[i];
            best = i;
          }
        }
        used[best] = 1;
        uint64_t cnt = slices[best].hi - slices[best].lo;
        printf("  #%02zu chunk=%zu range=[%" PRIu64 ",%" PRIu64 ") tasks=%" PRIu64
               " cpu_s=%.6f ms_per_task=%.4f\n",
               k + 1u, best, slices[best].lo, slices[best].hi, cnt, best_s,
               cnt ? (best_s * 1e3 / (double)cnt) : 0.0);
      }
      free(used);
    }
    free(shared.slice_cpu_sec);
  }

  free(threads);
  free(wargs);
  free(slices);
  munmap(env_region, (size_t)env_region_bytes);
  return shared.any_error ? 1 : 0;
}

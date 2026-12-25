/*
 * Production Option-A C11 + pthread `mprotect(PROT_READ)` host runner for
 * IxCC-x86 (`--nat-cells`) compiled `Native` (`ixck-native`).
 *
 * 7-root placed ABI (`-DIXCC_NAT_CELLS`):
 *   - `cx_native_env_empty.placed(region, cap_tagged) -> PhaseAEnv`
 *   - `cx_native_env_add_batch.placed(region, env, words_arr, byte_len_tagged) -> PhaseAEnv`
 *   - `cx_native_check_batch.placed(region, env, lo_tagged, hi_tagged, fuel_tagged) -> Nat`
 *       returns `hi - lo` on 100% accept, or `0x80000000 + failedIdx` on first rejection/error
 *   - `cx_native_self_test.placed(region, case_tagged) -> Nat`
 *       `case 0`: valid polyId -> `1`; `case 1`: adversarial reject -> `0`;
 *       `case 2`: corrupt CFK1 magic -> `1`
 *   - `cx_native_worker_cache_empty.placed(region, small_tagged) -> WorkerCache`
 *   - `cx_native_check_batch_cached.placed(region, env, cache, lo, hi, fuel) -> WorkerBatchRes`
 *   - `cx_native_env_task_count.placed(region, env) -> Nat`
 *       returns exact queued task count, or `0x80000000` if `env.failed = true`
 *
 * Exit codes (single-file mode):
 *   0          ACCEPT (all tasks verified, uncapped)
 *   1          REJECT (kernel rejection, env.failed, task-count mismatch, or --verify-mprotect failure)
 *   2          ERROR  (bad CLI usage, file I/O, or corrupt input framing)
 *   4          PARTIAL (--max-chunks cap set; refuses exit 0)
 *   10 + st    IxCC runtime trap (11=heap, 12=stack, 13=natOverflow, 14=trap)
 *
 * Build (recommended via Makefile replay-only staging target `ixck-native`):
 *   cc -O2 -std=c11 -Wall -Wextra -Werror -pthread -DIXCC_NAT_CELLS \
 *      tools/ixck-native/ixck_native_harness.c \
 *      tools/ixck-native/ixe_loader.c \
 *      ixck_native.o -o ixck-native
 */

#define _GNU_SOURCE
#include "ixe_loader.h"

#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#if defined(__GLIBC__)
#include <malloc.h>
#endif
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
    __asm__("cx_native_env_empty.placed");
extern cx_result cx_cf_env_add_batch_placed(void *region, uint64_t env_word,
                                            uint64_t words_arr, uint64_t byte_len_tagged)
    __asm__("cx_native_env_add_batch.placed");
extern cx_result cx_cf_check_batch_placed(void *region, uint64_t env_word,
                                          uint64_t lo_tagged, uint64_t hi_tagged,
                                          uint64_t fuel_tagged)
    __asm__("cx_native_check_batch.placed");
extern cx_result cx_cf_selftest_placed(void *region, uint64_t case_tagged)
    __asm__("cx_native_self_test.placed");
extern cx_result cx_cf_worker_cache_empty_placed(void *region, uint64_t small_tagged)
    __asm__("cx_native_worker_cache_empty.placed");
extern cx_result cx_cf_check_batch_cached_placed(void *region, uint64_t env_word,
                                                 uint64_t cache_word, uint64_t lo_tagged,
                                                 uint64_t hi_tagged, uint64_t fuel_tagged)
    __asm__("cx_native_check_batch_cached.placed");
extern cx_result cx_cf_env_task_count_placed(void *region, uint64_t env_word)
    __asm__("cx_native_env_task_count.placed");
#else
extern cx_result cx_cf_env_empty_placed(void *region, uint64_t cap_tagged)
    __asm__("cx_native_env_empty");
extern cx_result cx_cf_env_add_batch_placed(void *region, uint64_t env_word,
                                            uint64_t words_arr, uint64_t byte_len_tagged)
    __asm__("cx_native_env_add_batch");
extern cx_result cx_cf_check_batch_placed(void *region, uint64_t env_word,
                                          uint64_t lo_tagged, uint64_t hi_tagged,
                                          uint64_t fuel_tagged)
    __asm__("cx_native_check_batch");
extern cx_result cx_cf_selftest_placed(void *region, uint64_t case_tagged)
    __asm__("cx_native_self_test");
extern cx_result cx_cf_worker_cache_empty_placed(void *region, uint64_t small_tagged)
    __asm__("cx_native_worker_cache_empty");
extern cx_result cx_cf_check_batch_cached_placed(void *region, uint64_t env_word,
                                                 uint64_t cache_word, uint64_t lo_tagged,
                                                 uint64_t hi_tagged, uint64_t fuel_tagged)
    __asm__("cx_native_check_batch_cached");
extern cx_result cx_cf_env_task_count_placed(void *region, uint64_t env_word)
    __asm__("cx_native_env_task_count");
#endif

/* Context block offsets matching `IxCC/Rt/Layout.lean` (`ctx = region + 64`). */
#define CX_BUDGET_OFFSET (64u - 48u)
#define CX_BUMP_OFFSET   (64u - 40u)

/* BigNat limb-array header tag (`IxCC.X86.ELFRodata.tagLimbArray`). */
#define IXCC_TAG_BIGNAT 0x7F03ULL

/* Rejection sentinel returned by `cx_native_check_batch.placed`:
 * bit 31 set => `failedIdx = result & 0x7FFFFFFF`. */
#define CF_CHECK_ERR_BIT  0x80000000ULL
#define CF_CHECK_ERR_MASK 0x7FFFFFFFULL

static inline uint64_t tag_nat(uint64_t n) {
  if (n >= (1ULL << 63)) {
    fprintf(stderr, "error: Nat argument %" PRIu64 " exceeds 63-bit immediate range\n", n);
    exit(2);
  }
  return (n << 1) | 1ULL;
}

static int parse_u64_strict(const char *s, uint64_t *out) {
  if (!s || s[0] < '0' || s[0] > '9') {
    return -1;
  }
  errno = 0;
  char *end = NULL;
  unsigned long long v = strtoull(s, &end, 10);
  if (errno != 0 || end == s || *end != '\0') {
    return -1;
  }
#if ULLONG_MAX > UINT64_MAX
  if (v > (unsigned long long)UINT64_MAX) {
    return -1;
  }
#endif
  *out = (uint64_t)v;
  return 0;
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
    exit(14);
  }
  /* 1-limb BigNat cell (`scan = 0`, `tag = 0x7F03`, `nlimbs = 1`): limb sits at `cell[3]`. */
  const uint64_t *cell = (const uint64_t *)(uintptr_t)w;
  uint64_t scan = cell[0] & 0xFFULL;
  uint64_t tag = (cell[0] >> 16) & 0xFFFFULL;
  uint64_t nlimbs = cell[1];
  if (scan == 0ULL && tag == IXCC_TAG_BIGNAT && nlimbs == 1ULL) {
    return cell[3];
  }
  fprintf(stderr, "%s: expected Nat, got word %#" PRIx64
                  " (scan=%" PRIu64 ", tag=%#" PRIx64 ", nlimbs=%" PRIu64 ")\n",
          ctx, w, scan, tag, nlimbs);
  exit(14);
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
 * Skips child scans on BOTH `scan == 0` (packed arrays & BigNat leaves) AND `cls == 0x7E`,
 * scanning children only when `scan != 0`.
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

  uintptr_t lo_addr = (uintptr_t)lo;
  uintptr_t hi_addr = (uintptr_t)hi;
  while (sp > 0u) {
    uint64_t w = stack[--sp];
    if ((w & 1ULL) != 0ULL || w == 0ULL) continue;
    uintptr_t wa = (uintptr_t)w;
    if (wa < lo_addr || wa >= hi_addr) continue;
    if ((wa & 7u) != 0u) {
      fprintf(stderr, "immortalizer: unaligned cell pointer %#" PRIx64 "\n", w);
      free(stack);
      exit(2);
    }
    size_t avail = (size_t)(hi_addr - wa);
    if (avail < 8u) {
      fprintf(stderr, "immortalizer: truncated cell header at %#" PRIx64 " (avail=%zu)\n",
              w, avail);
      free(stack);
      exit(2);
    }

    uint64_t *cell = (uint64_t *)wa;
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
      if (avail < 24u) {
        fprintf(stderr, "immortalizer: truncated array header at %#" PRIx64 " (avail=%zu)\n",
                w, avail);
        free(stack);
        exit(2);
      }
      count = cell[1];
      if (count > (uint64_t)((avail - 24u) / 8u)) {
        fprintf(stderr, "immortalizer: array child count %" PRIu64 " out of bounds at %#" PRIx64 "\n",
                count, w);
        free(stack);
        exit(2);
      }
      children = cell + 3;
    } else {
      count = scan;
      if (count > (uint64_t)((avail - 8u) / 8u)) {
        fprintf(stderr, "immortalizer: ctor child count %" PRIu64 " out of bounds at %#" PRIx64 "\n",
                count, w);
        free(stack);
        exit(2);
      }
      children = cell + 1;
    }

    for (uint64_t i = 0; i < count; i++) {
      uint64_t child = children[i];
      if ((child & 1ULL) == 0ULL && child != 0ULL) {
        if (sp == cap) {
          if (cap > SIZE_MAX / (2u * sizeof(uint64_t))) {
            fprintf(stderr, "immortalizer worklist overflow\n");
            free(stack);
            exit(2);
          }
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
  uint64_t          worker_reset_bytes;
  uint64_t          stack_budget;
  uint64_t          next_job;
  uint64_t          done_jobs;
  double            phase_b_t0;
  int               small_cache;
  int               quiet;
  int               any_error;
  uint64_t          first_trap_status;
  int64_t           first_failed_idx;
} pool_shared;

typedef struct {
  int          tid;
  pool_shared *shared;
  uint64_t     checked_tasks;
  uint64_t     jobs_done;
  uint64_t     arena_resets;
  double       cpu_sec;
  uint64_t     bump_bytes;
} worker_arg;

static void record_failure_idx(pool_shared *sh, int64_t idx) {
  int64_t expected = -1;
  __atomic_compare_exchange_n(&sh->first_failed_idx, &expected, idx, 0,
                              __ATOMIC_RELAXED, __ATOMIC_RELAXED);
}

static void record_trap_status(pool_shared *sh, uint64_t status) {
  uint64_t expected = 0;
  __atomic_compare_exchange_n(&sh->first_trap_status, &expected, status, 0,
                              __ATOMIC_RELAXED, __ATOMIC_RELAXED);
}

/* Fail-closed unpack of `WorkerBatchRes := ⟨result : Nat, cache : CheckCache⟩`
 * (2-field ctor: `scan == 2`, `tag == 0`, `cell[1] == result`, `cell[2] == cache'`). */
static int unpack_worker_batch_res(uint64_t word, uint64_t *out_ret, uint64_t *out_cache,
                                   const char *ctx) {
  if ((word & 1ULL) != 0ULL || word == 0ULL) {
    fprintf(stderr, "%s: expected WorkerBatchRes ptr, got %#" PRIx64 "\n", ctx, word);
    return 0;
  }
  const uint64_t *cell = (const uint64_t *)(uintptr_t)word;
  uint64_t scan = cell[0] & 0xFFULL;
  uint64_t tag = (cell[0] >> 16) & 0xFFFFULL;
  if (scan != 2ULL || tag != 0ULL) {
    fprintf(stderr, "%s: unexpected WorkerBatchRes header (scan=%" PRIu64 ", tag=%#" PRIx64 ")\n",
            ctx, scan, tag);
    return 0;
  }
  *out_ret = untag_nat_or_die(cell[1], ctx);
  *out_cache = cell[2];
  return 1;
}

static void *phase_b_worker(void *raw_arg) {
  worker_arg *wa = (worker_arg *)raw_arg;
  pool_shared *sh = wa->shared;
  uint8_t *region = alloc_and_init_region(sh->worker_region_bytes, sh->stack_budget);
  uint64_t bump0 = read_region_bump(region);
  uint64_t peak_bump = 0;
  uint64_t fuel_t = ARG_NAT(sh->fuel);
  uint64_t small_t = ARG_NAT((uint64_t)(sh->small_cache ? 1u : 0u));
  uint64_t prog_step = sh->total_jobs / 20u;
  if (prog_step < 200u) prog_step = 200u;

  double c0 = now_thread_cpu_sec();
  cx_result cr0 = cx_cf_worker_cache_empty_placed(region, small_t);
  if (cr0.status != 0) {
    if (!sh->quiet) {
      fprintf(stderr, "[worker %d] cx_native_worker_cache_empty failed: status=%" PRIu64
                      " (%s)\n",
              wa->tid, cr0.status, status_name(cr0.status));
    }
    record_trap_status(sh, cr0.status);
    __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
    wa->cpu_sec = now_thread_cpu_sec() - c0;
    munmap(region, (size_t)sh->worker_region_bytes);
    return NULL;
  }
  uint64_t cache_word = cr0.value;

  while (1) {
    uint64_t job = __atomic_fetch_add(&sh->next_job, 1ULL, __ATOMIC_RELAXED);
    if (job >= sh->total_jobs) break;
    size_t sidx = (size_t)(job % (uint64_t)sh->num_slices);
    task_slice sl = sh->slices[sidx];
    uint64_t expected = sl.hi - sl.lo;

    double tc0 = sh->slice_cpu_sec ? now_thread_cpu_sec() : 0.0;
    cx_result r = cx_cf_check_batch_cached_placed(region, sh->env_word, cache_word,
                                                  ARG_NAT(sl.lo), ARG_NAT(sl.hi), fuel_t);
    if (sh->slice_cpu_sec && job < (uint64_t)sh->num_slices) {
      sh->slice_cpu_sec[sidx] = now_thread_cpu_sec() - tc0;
    }
    if (r.status != 0) {
      if (!sh->quiet) {
        fprintf(stderr, "[worker %d] cx_native_check_batch_cached [%" PRIu64 ", %" PRIu64
                        ") failed: status=%" PRIu64 " (%s)\n",
                wa->tid, sl.lo, sl.hi, r.status, status_name(r.status));
      }
      record_trap_status(sh, r.status);
      __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
      break;
    }
    uint64_t ret = 0;
    if (!unpack_worker_batch_res(r.value, &ret, &cache_word,
                                 "cx_native_check_batch_cached")) {
      record_trap_status(sh, 4u);
      __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
      break;
    }
    if ((ret & CF_CHECK_ERR_BIT) != 0ULL) {
      uint64_t failed_idx = ret & CF_CHECK_ERR_MASK;
      if (!sh->quiet) {
        fprintf(stderr, "[worker %d] slice %zu [%" PRIu64 ", %" PRIu64
                        ") rejected at task_idx=%" PRIu64 "\n",
                wa->tid, sidx, sl.lo, sl.hi, failed_idx);
      }
      record_failure_idx(sh, (int64_t)failed_idx);
      __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
      break;
    }
    if (ret != expected) {
      if (!sh->quiet) {
        fprintf(stderr, "[worker %d] slice %zu [%" PRIu64 ", %" PRIu64
                        ") accepted %" PRIu64 " / %" PRIu64 "\n",
                wa->tid, sidx, sl.lo, sl.hi, ret, expected);
      }
      record_failure_idx(sh, (int64_t)sl.lo);
      __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
      break;
    }
    wa->checked_tasks += ret;
    wa->jobs_done++;

    uint64_t cur_bump = read_region_bump(region) - bump0;
    if (cur_bump > peak_bump) peak_bump = cur_bump;

    /* Bounded worker memory: if arena bump exceeds `worker_reset_bytes`, trim any
     * spike above the cap via `madvise(MADV_DONTNEED)` and O(1)-reset the private
     * heap via `cx_init` (zero `rt_dec(CheckCache)` pointer-chasing!). */
    if (sh->worker_reset_bytes > 0u && cur_bump >= sh->worker_reset_bytes) {
      uint64_t used_end = sh->worker_region_bytes;
      if (bump0 <= sh->worker_region_bytes && cur_bump <= sh->worker_region_bytes - bump0) {
        uint64_t raw_used = bump0 + cur_bump;
        if (raw_used <= UINT64_MAX - 4095u) {
          used_end = (raw_used + 4095u) & ~4095ULL;
          if (used_end > sh->worker_region_bytes) used_end = sh->worker_region_bytes;
        }
      }
      uint64_t keep_end = sh->worker_region_bytes;
      if (bump0 <= sh->worker_region_bytes &&
          sh->worker_reset_bytes <= sh->worker_region_bytes - bump0) {
        uint64_t raw_keep = bump0 + sh->worker_reset_bytes;
        if (raw_keep <= UINT64_MAX - 4095u) {
          keep_end = (raw_keep + 4095u) & ~4095ULL;
          if (keep_end > sh->worker_region_bytes) keep_end = sh->worker_region_bytes;
        }
      }
      if (used_end > keep_end) {
        (void)madvise(region + keep_end, (size_t)(used_end - keep_end), MADV_DONTNEED);
      }
      memcpy(region + CX_BUDGET_OFFSET, &sh->stack_budget, 8);
      cx_result ir = cx_init(region, sh->worker_region_bytes, sh->stack_budget);
      if (ir.status != 0) {
        if (!sh->quiet) {
          fprintf(stderr, "[worker %d] arena reset cx_init failed: status=%" PRIu64 " (%s)\n",
                  wa->tid, ir.status, status_name(ir.status));
        }
        record_trap_status(sh, ir.status);
        __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
        break;
      }
      bump0 = read_region_bump(region);
      cx_result cr = cx_cf_worker_cache_empty_placed(region, small_t);
      if (cr.status != 0) {
        if (!sh->quiet) {
          fprintf(stderr, "[worker %d] arena reset cache_empty failed: status=%" PRIu64 " (%s)\n",
                  wa->tid, cr.status, status_name(cr.status));
        }
        record_trap_status(sh, cr.status);
        __atomic_store_n(&sh->any_error, 1, __ATOMIC_RELAXED);
        break;
      }
      cache_word = cr.value;
      wa->arena_resets++;
    }

    uint64_t done = __atomic_add_fetch(&sh->done_jobs, 1ULL, __ATOMIC_RELAXED);
    if (!sh->quiet && sh->total_jobs >= 200u &&
        (done % prog_step == 0u || done == sh->total_jobs)) {
      fprintf(stderr, "  [phase_b] slices %" PRIu64 "/%" PRIu64 " s=%.2f\n",
              done, sh->total_jobs, now_mono_sec() - sh->phase_b_t0);
    }
  }
  double c1 = now_thread_cpu_sec();
  wa->cpu_sec = c1 - c0;
  uint64_t final_bump = read_region_bump(region) - bump0;
  if (final_bump > peak_bump) peak_bump = final_bump;
  wa->bump_bytes = peak_bump;
  munmap(region, (size_t)sh->worker_region_bytes);
  return NULL;
}

/* ---- Unified single-input Option-A execution engine ---- */

typedef struct {
  int      workers;
  uint64_t reps;
  uint64_t batch_size;
  uint64_t fuel;
  uint64_t max_chunks;
  uint64_t max_chunk_mib;
  uint64_t env_region_bytes;
  uint64_t worker_region_bytes;
  uint64_t worker_reset_bytes;
  uint64_t stack_budget;
  int      packed_w32;
  int      quiet;
  int      show_stats;
  int      verify_mprotect;
} run_opts;

typedef struct {
  int            exit_code; /* 0=ACCEPT, 1=REJECT, 2=IO/format, 10+st=IxCC trap */
  int            ok;
  cf_file_format fmt;
  uint64_t       file_bytes;
  size_t         num_chunks;
  size_t         num_slices;
  uint64_t       env_decls;
  uint64_t       total_tasks;
  uint64_t       checked_tasks;
  int64_t        failed_idx;
  size_t         immortal_cells;
  uint64_t       env_bump_bytes;
  uint64_t       max_worker_bump;
  uint64_t       worker_resets;
  double         load_s;
  double         env_empty_s;
  double         env_add_s;
  double         immortal_s;
  double         phase_a_s;
  double         phase_b_wall_s;
  double         phase_b_cpu_s;
  double         total_wall_s;
  int            hw_sigsegv_ok;
  int            neg_ctrl_ok;
} run_metrics;

/* Execute one Option-A Phase-A -> immortalize -> mprotect(PROT_READ) -> Phase-B run
 * with isolated `mmap`/`munmap` regions (guaranteed clean state between batch items). */
static void run_option_a_input(const char *env_path, const run_opts *opts, run_metrics *out) {
  memset(out, 0, sizeof(*out));
  out->failed_idx = -1;
  out->fmt = CF_FMT_UNKNOWN;

  double t_total0 = now_mono_sec();
  cf_chunk_list env_chunks;
  memset(&env_chunks, 0, sizeof(env_chunks));

  double t_load0 = now_mono_sec();
  if (opts->verify_mprotect) {
    env_chunks.count = 1u;
    env_chunks.items = calloc(1u, sizeof(cf_chunk));
    if (!env_chunks.items) {
      perror("calloc verify chunk");
      out->exit_code = 2;
      return;
    }
    env_chunks.items[0] = cf_make_builtin_verify_chunk(1, opts->packed_w32);
    env_chunks.file_bytes = (uint64_t)env_chunks.items[0].byte_len;
    env_chunks.total_bytes = (uint64_t)env_chunks.items[0].byte_len;
    env_chunks.total_decls = env_chunks.items[0].decl_count;
    env_chunks.total_tasks = env_chunks.items[0].task_count;
    env_chunks.format = CF_FMT_CFK1;
  } else {
    size_t chunk_cap = (size_t)(opts->max_chunk_mib << 20);
    if (cf_load_chunks_file(env_path, opts->packed_w32, chunk_cap,
                            opts->max_chunks, &env_chunks) != 0) {
      out->exit_code = 2;
      return;
    }
    if (env_chunks.count == 0u) {
      if (!opts->quiet) {
        fprintf(stderr, "%s: loaded 0 chunks (%s)\n", env_path, cf_format_name(env_chunks.format));
      }
      cf_free_chunk_list(&env_chunks);
      out->exit_code = 2;
      return;
    }
  }
  double t_load1 = now_mono_sec();
  out->load_s = t_load1 - t_load0;
  out->fmt = env_chunks.format;
  out->file_bytes = env_chunks.file_bytes;
  out->num_chunks = env_chunks.count;
  out->env_decls = env_chunks.total_decls;
  out->total_tasks = env_chunks.total_tasks;
  if (out->total_tasks >= CF_CHECK_ERR_BIT) {
    if (!opts->quiet) {
      fprintf(stderr, "%s: total_tasks %" PRIu64 " >= %" PRIu64 " (CF_CHECK_ERR_BIT collision)\n",
              env_path ? env_path : "<builtin>", out->total_tasks, (uint64_t)CF_CHECK_ERR_BIT);
    }
    cf_free_chunk_list(&env_chunks);
    out->exit_code = 2;
    return;
  }
  if (env_chunks.total_decls >= (1ULL << 63) - 128u) {
    if (!opts->quiet) {
      fprintf(stderr, "%s: env_decls %" PRIu64 " exceeds 63-bit Nat capacity\n",
              env_path ? env_path : "<builtin>", env_chunks.total_decls);
    }
    cf_free_chunk_list(&env_chunks);
    out->exit_code = 2;
    return;
  }

  /* ---- Phase A: serial build of shared PhaseAEnv ---- */
  double t_a0 = now_mono_sec();
  uint8_t *env_region = alloc_and_init_region(opts->env_region_bytes, opts->stack_budget);
  uint64_t env_bump0 = read_region_bump(env_region);

  double t_e0 = now_mono_sec();
  cx_result r_empty = cx_cf_env_empty_placed(env_region, ARG_NAT(env_chunks.total_decls + 128u));
  double t_e1 = now_mono_sec();
  out->env_empty_s = t_e1 - t_e0;
  if (r_empty.status != 0) {
    if (!opts->quiet) {
      fprintf(stderr, "cx_native_env_empty failed: status=%" PRIu64 " (%s)\n",
              r_empty.status, status_name(r_empty.status));
    }
    munmap(env_region, (size_t)opts->env_region_bytes);
    cf_free_chunk_list(&env_chunks);
    out->exit_code = 10 + (int)r_empty.status;
    return;
  }
  uint64_t env_word = r_empty.value;

  double t_add0 = now_mono_sec();
  for (size_t i = 0; i < env_chunks.count; i++) {
    const cf_chunk *ch = &env_chunks.items[i];
    cx_result r_add = cx_cf_env_add_batch_placed(env_region, env_word,
                                                 (uint64_t)(uintptr_t)ch->cell,
                                                 ARG_NAT(ch->byte_len));
    if (r_add.status != 0) {
      if (!opts->quiet) {
        fprintf(stderr, "cx_native_env_add_batch chunk %zu failed: status=%" PRIu64 " (%s)\n",
                i, r_add.status, status_name(r_add.status));
      }
      munmap(env_region, (size_t)opts->env_region_bytes);
      cf_free_chunk_list(&env_chunks);
      out->exit_code = 10 + (int)r_add.status;
      return;
    }
    env_word = r_add.value;
    /* Release each consumed Phase-A input chunk immediately so raw input buffers
     * do not overlap with peak `env_region` RSS at the end of Phase A. */
    free(env_chunks.items[i].cell);
    env_chunks.items[i].cell = NULL;
#if defined(__GLIBC__)
    if (((i + 1u) & 127u) == 0u) {
      (void)malloc_trim(0);
    }
#endif
    if (!opts->quiet && env_chunks.count >= 200u &&
        ((i + 1u) % 250u == 0u || i + 1u == env_chunks.count)) {
      fprintf(stderr, "  [phase_a] chunk %zu/%zu s=%.2f bump_mib=%.1f\n",
              i + 1u, env_chunks.count, now_mono_sec() - t_a0,
              (double)(read_region_bump(env_region) - env_bump0) / (1024.0 * 1024.0));
    }
  }
  double t_add1 = now_mono_sec();
  out->env_add_s = t_add1 - t_add0;
  out->env_bump_bytes = read_region_bump(env_region) - env_bump0;

  /* Release Phase-A chunk metadata array before sealing and launching Phase B. */
  cf_free_chunk_list(&env_chunks);
#if defined(__GLIBC__)
  (void)malloc_trim(0);
#endif

  double t_imm0 = now_mono_sec();
  out->immortal_cells = ixcc_mark_immortal(env_word, env_region,
                                           env_region + opts->env_region_bytes);
  if (mprotect(env_region, (size_t)opts->env_region_bytes, PROT_READ) != 0) {
    perror("mprotect(PROT_READ) on env_region");
    munmap(env_region, (size_t)opts->env_region_bytes);
    out->exit_code = 2;
    return;
  }
  double t_a1 = now_mono_sec();
  out->immortal_s = t_a1 - t_imm0;
  out->phase_a_s = t_a1 - t_a0;

  /* ---- Fail-closed task-count check under sealed PROT_READ PhaseAEnv ---- */
  {
    uint64_t chk_region_bytes = 1ULL << 20;
    uint8_t *chk_region = alloc_and_init_region(chk_region_bytes, opts->stack_budget);
    cx_result r_tc = cx_cf_env_task_count_placed(chk_region, env_word);
    munmap(chk_region, (size_t)chk_region_bytes);
    if (r_tc.status != 0) {
      if (!opts->quiet) {
        fprintf(stderr, "cx_native_env_task_count failed: status=%" PRIu64 " (%s)\n",
                r_tc.status, status_name(r_tc.status));
      }
      munmap(env_region, (size_t)opts->env_region_bytes);
      out->exit_code = 10 + (int)r_tc.status;
      return;
    }
    uint64_t actual_tasks = untag_nat_or_die(r_tc.value, "env_task_count");
    if ((actual_tasks & CF_CHECK_ERR_BIT) != 0ULL) {
      if (!opts->quiet) {
        fprintf(stderr, "Phase-A env.failed=true (env_task_count returned error sentinel)\n");
      }
      munmap(env_region, (size_t)opts->env_region_bytes);
      out->exit_code = 1;
      return;
    }
    if (actual_tasks != out->total_tasks) {
      if (!opts->quiet) {
        fprintf(stderr, "task count mismatch: header total_tasks=%" PRIu64
                        " != actual env tasks=%" PRIu64 "\n",
                out->total_tasks, actual_tasks);
      }
      munmap(env_region, (size_t)opts->env_region_bytes);
      out->exit_code = 1;
      return;
    }
  }

  /* ---- Negative controls in `--verify-mprotect` mode ---- */
  if (opts->verify_mprotect) {
    /* 1. Hardware PROT_READ enforcement via forked child write probe -> SIGSEGV */
    if (verify_mprotect_sigsegv(env_region, opts->env_region_bytes, env_word) != 0) {
      munmap(env_region, (size_t)opts->env_region_bytes);
      out->exit_code = 1;
      return;
    }
    out->hw_sigsegv_ok = 1;

    /* 2a. Selftest controls: case 0 -> 1, case 1 -> 0, case 2 -> 1 */
    uint8_t *neg_region = alloc_and_init_region(opts->worker_region_bytes, opts->stack_budget);
    cx_result r_st0 = cx_cf_selftest_placed(neg_region, ARG_NAT(0u));
    cx_result r_st1 = cx_cf_selftest_placed(neg_region, ARG_NAT(1u));
    cx_result r_st2 = cx_cf_selftest_placed(neg_region, ARG_NAT(2u));
    if (r_st0.status != 0 || untag_nat_or_die(r_st0.value, "selftest_0") != 1ULL ||
        r_st1.status != 0 || untag_nat_or_die(r_st1.value, "selftest_1") != 0ULL ||
        r_st2.status != 0 || untag_nat_or_die(r_st2.value, "selftest_2") != 1ULL) {
      fprintf(stderr, "verify-mprotect FAILED: selftest(0/1/2) controls failed\n");
      munmap(neg_region, (size_t)opts->worker_region_bytes);
      munmap(env_region, (size_t)opts->env_region_bytes);
      out->exit_code = 1;
      return;
    }

    /* 2b. Adversarial invalid chunk under sealed PROT_READ PhaseAEnv -> error bit set */
    uint8_t *bad_env_reg = alloc_and_init_region(opts->worker_region_bytes, opts->stack_budget);
    cx_result r_be0 = cx_cf_env_empty_placed(bad_env_reg, ARG_NAT(16u));
    cf_chunk bad_ch = cf_make_builtin_verify_chunk(0, opts->packed_w32);
    cx_result r_be1 = (r_be0.status == 0)
                          ? cx_cf_env_add_batch_placed(bad_env_reg, r_be0.value,
                                                       (uint64_t)(uintptr_t)bad_ch.cell,
                                                       ARG_NAT(bad_ch.byte_len))
                          : r_be0;
    free(bad_ch.cell);
    if (r_be1.status != 0) {
      fprintf(stderr, "verify-mprotect FAILED: could not load negative-control chunk\n");
      munmap(bad_env_reg, (size_t)opts->worker_region_bytes);
      munmap(neg_region, (size_t)opts->worker_region_bytes);
      munmap(env_region, (size_t)opts->env_region_bytes);
      out->exit_code = 1;
      return;
    }
    (void)ixcc_mark_immortal(r_be1.value, bad_env_reg, bad_env_reg + opts->worker_region_bytes);
    if (mprotect(bad_env_reg, (size_t)opts->worker_region_bytes, PROT_READ) != 0) {
      perror("mprotect(PROT_READ) on bad_env_reg");
      munmap(bad_env_reg, (size_t)opts->worker_region_bytes);
      munmap(neg_region, (size_t)opts->worker_region_bytes);
      munmap(env_region, (size_t)opts->env_region_bytes);
      out->exit_code = 2;
      return;
    }
    cx_result r_bad = cx_cf_check_batch_placed(neg_region, r_be1.value,
                                               ARG_NAT(0u), ARG_NAT(1u), ARG_NAT(opts->fuel));
    cx_result r_neg_c0 = cx_cf_worker_cache_empty_placed(neg_region, ARG_NAT(1u));
    cx_result r_bad_cached =
        (r_neg_c0.status == 0)
            ? cx_cf_check_batch_cached_placed(neg_region, r_be1.value, r_neg_c0.value,
                                              ARG_NAT(0u), ARG_NAT(1u), ARG_NAT(opts->fuel))
            : r_neg_c0;
    uint64_t bad_cached_ret = 0;
    uint64_t bad_cached_next = 0;
    int bad_cached_ok = (r_bad_cached.status == 0) &&
                        unpack_worker_batch_res(r_bad_cached.value, &bad_cached_ret,
                                                &bad_cached_next, "neg_ctrl_batch_cached") &&
                        ((bad_cached_ret & CF_CHECK_ERR_BIT) != 0ULL);
    munmap(bad_env_reg, (size_t)opts->worker_region_bytes);
    munmap(neg_region, (size_t)opts->worker_region_bytes);
    if (r_bad.status != 0 ||
        (untag_nat_or_die(r_bad.value, "neg_ctrl_batch") & CF_CHECK_ERR_BIT) == 0ULL ||
        !bad_cached_ok) {
      fprintf(stderr, "verify-mprotect FAILED: invalid chunk was not rejected under PROT_READ\n");
      munmap(env_region, (size_t)opts->env_region_bytes);
      out->exit_code = 1;
      return;
    }
    out->neg_ctrl_ok = 1;
  }

  /* ---- Build Phase-B `[lo, hi)` work-stealing slices ---- */
  /* For 0-task chunks (e.g. axiom/inductive-only), run 1 `[0, 0)` probe so `env.failed` is checked. */
  uint64_t num_slices_u64 = (out->total_tasks == 0u)
                                ? 1u
                                : ((out->total_tasks - 1u) / opts->batch_size + 1u);
  if (num_slices_u64 > (uint64_t)SIZE_MAX) {
    fprintf(stderr, "error: num_slices overflows size_t\n");
    munmap(env_region, (size_t)opts->env_region_bytes);
    out->exit_code = 2;
    return;
  }
  size_t num_slices = (size_t)num_slices_u64;
  out->num_slices = num_slices;
  task_slice *slices = calloc(num_slices, sizeof(task_slice));
  if (!slices) {
    perror("calloc task slices");
    munmap(env_region, (size_t)opts->env_region_bytes);
    out->exit_code = 2;
    return;
  }
  if (out->total_tasks == 0u) {
    slices[0].lo = 0u;
    slices[0].hi = 0u;
  } else {
    for (size_t s = 0; s < num_slices; s++) {
      uint64_t lo = (uint64_t)s * opts->batch_size;
      uint64_t rem = out->total_tasks - lo;
      uint64_t hi = (opts->batch_size > rem) ? out->total_tasks : (lo + opts->batch_size);
      slices[s].lo = lo;
      slices[s].hi = hi;
    }
  }

  if (opts->reps > UINT64_MAX / (uint64_t)num_slices) {
    fprintf(stderr, "error: num_slices * reps overflows uint64\n");
    free(slices);
    munmap(env_region, (size_t)opts->env_region_bytes);
    out->exit_code = 2;
    return;
  }

  /* ---- Phase B: parallel checking across W pthread workers over PROT_READ PhaseAEnv ---- */
  pool_shared shared;
  memset(&shared, 0, sizeof(shared));
  shared.env_word = env_word;
  shared.slices = slices;
  shared.num_slices = num_slices;
  shared.slice_cpu_sec = (((!opts->quiet && num_slices >= 2u) || opts->show_stats) && opts->reps == 1u)
                             ? calloc(num_slices, sizeof(double))
                             : NULL;
  shared.total_jobs = (uint64_t)num_slices * opts->reps;
  shared.fuel = opts->fuel;
  shared.worker_region_bytes = opts->worker_region_bytes;
  shared.worker_reset_bytes = opts->worker_reset_bytes;
  shared.stack_budget = opts->stack_budget;
  shared.small_cache = (out->total_tasks <= 8u) ? 1 : 0;
  shared.quiet = opts->quiet;
  shared.first_failed_idx = -1;

  pthread_t *threads = calloc((size_t)opts->workers, sizeof(pthread_t));
  worker_arg *wargs = calloc((size_t)opts->workers, sizeof(worker_arg));
  if (!threads || !wargs) {
    perror("calloc phase_b threads");
    free(shared.slice_cpu_sec);
    free(slices);
    free(threads);
    free(wargs);
    munmap(env_region, (size_t)opts->env_region_bytes);
    out->exit_code = 2;
    return;
  }

  double t_b0 = now_mono_sec();
  shared.phase_b_t0 = t_b0;
  if (opts->workers == 1) {
    wargs[0].tid = 0;
    wargs[0].shared = &shared;
    (void)phase_b_worker(&wargs[0]);
  } else {
    for (int t = 0; t < opts->workers; t++) {
      wargs[t].tid = t;
      wargs[t].shared = &shared;
      if (pthread_create(&threads[t], NULL, phase_b_worker, &wargs[t]) != 0) {
        perror("pthread_create");
        exit(2);
      }
    }
    for (int t = 0; t < opts->workers; t++) {
      pthread_join(threads[t], NULL);
    }
  }
  double t_b1 = now_mono_sec();

  uint64_t total_checked = 0;
  double sum_worker_cpu = 0.0;
  uint64_t max_worker_bump = 0;
  uint64_t total_worker_resets = 0;
  for (int t = 0; t < opts->workers; t++) {
    total_checked += wargs[t].checked_tasks;
    sum_worker_cpu += wargs[t].cpu_sec;
    if (wargs[t].bump_bytes > max_worker_bump) max_worker_bump = wargs[t].bump_bytes;
    total_worker_resets += wargs[t].arena_resets;
  }

  out->checked_tasks = total_checked;
  out->max_worker_bump = max_worker_bump;
  out->worker_resets = total_worker_resets;
  out->phase_b_wall_s = t_b1 - t_b0;
  out->phase_b_cpu_s = sum_worker_cpu;
  out->total_wall_s = t_b1 - t_total0;
  out->failed_idx = shared.first_failed_idx;

  if (shared.first_trap_status != 0u) {
    out->ok = 0;
    out->exit_code = 10 + (int)shared.first_trap_status;
  } else if (shared.any_error) {
    out->ok = 0;
    out->exit_code = 1;
  } else if (opts->max_chunks > 0u) {
    out->ok = 0;
    out->exit_code = 4; /* partial/capped run: refuse exit 0 */
    if (!opts->quiet) {
      fprintf(stderr, "partial run (--max-chunks %" PRIu64 "): refusing exit 0\n",
              opts->max_chunks);
    }
  } else {
    out->ok = 1;
    out->exit_code = 0;
  }

  if (opts->show_stats) {
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    double user_cpu = (double)ru.ru_utime.tv_sec + (double)ru.ru_utime.tv_usec * 1e-6;
    double sys_cpu  = (double)ru.ru_stime.tv_sec + (double)ru.ru_stime.tv_usec * 1e-6;
    printf("[stats] fmt=%s file_bytes=%" PRIu64 " chunks=%zu slices=%zu batch_size=%" PRIu64
           " decls=%" PRIu64 " tasks=%" PRIu64 " checked=%" PRIu64 " workers=%d"
           " worker_reset_mib=%" PRIu64 " worker_resets=%" PRIu64 "\n"
           "[stats] load_s=%.6f env_empty_s=%.6f env_add_s=%.6f immortal_s=%.6f"
           " phase_a_s=%.6f phase_b_wall_s=%.6f phase_b_cpu_s=%.6f total_wall_s=%.6f\n"
           "[stats] user_cpu_s=%.6f sys_cpu_s=%.6f proc_cpu_s=%.6f"
           " env_bump_mib=%.2f max_worker_bump_mib=%.2f peak_rss_mib=%.2f\n",
           cf_format_name(out->fmt), out->file_bytes, out->num_chunks, out->num_slices,
           opts->batch_size, out->env_decls, out->total_tasks, out->checked_tasks, opts->workers,
           opts->worker_reset_bytes >> 20, out->worker_resets,
           out->load_s, out->env_empty_s, out->env_add_s, out->immortal_s,
           out->phase_a_s, out->phase_b_wall_s, out->phase_b_cpu_s, out->total_wall_s,
           user_cpu, sys_cpu, user_cpu + sys_cpu,
           (double)out->env_bump_bytes / (1024.0 * 1024.0),
           (double)out->max_worker_bump / (1024.0 * 1024.0),
           (double)ru.ru_maxrss / 1024.0);
    for (int t = 0; t < opts->workers; t++) {
      printf("  [worker %02d] jobs=%" PRIu64 " tasks=%" PRIu64 " resets=%" PRIu64
             " cpu_s=%.6f bump_mib=%.2f\n",
             t, wargs[t].jobs_done, wargs[t].checked_tasks, wargs[t].arena_resets,
             wargs[t].cpu_sec, (double)wargs[t].bump_bytes / (1024.0 * 1024.0));
    }
  }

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
  munmap(env_region, (size_t)opts->env_region_bytes);
}

/* ---- Batch manifest runner (`--batch-manifest <file|->`) ---- */

static int run_batch_manifest(const char *manifest_path, const run_opts *opts,
                              int require_all_accept) {
  FILE *fp = (strcmp(manifest_path, "-") == 0) ? stdin : fopen(manifest_path, "r");
  if (!fp) {
    fprintf(stderr, "cannot open manifest %s: %s\n", manifest_path, strerror(errno));
    return 2;
  }

  run_opts item_opts = *opts;
  item_opts.verify_mprotect = 0;
  item_opts.show_stats = 0;

  double t_batch0 = now_mono_sec();
  uint64_t total = 0, n_accept = 0, n_reject = 0, n_error = 0, n_trap = 0;
  char line[8192];

  while (fgets(line, (int)sizeof(line), fp) != NULL) {
    size_t len = strlen(line);
    int has_nl = (len > 0u && line[len - 1u] == '\n');
    if (!has_nl && !feof(fp)) {
      int next_ch = fgetc(fp);
      if (next_ch != EOF && next_ch != '\n') {
        fprintf(stderr, "manifest %s: line exceeds %zu-byte buffer\n",
                manifest_path, sizeof(line) - 1u);
        if (fp != stdin) fclose(fp);
        return 2;
      }
    }
    while (len > 0u && (line[len - 1u] == '\n' || line[len - 1u] == '\r')) {
      line[--len] = '\0';
    }
    char *s = line;
    while (*s == ' ' || *s == '\t') s++;
    if (*s == '\0' || *s == '#') continue;

    char *tab = strchr(s, '\t');
    const char *id = NULL;
    const char *path = NULL;
    char idx_buf[32];
    if (tab) {
      *tab = '\0';
      id = s;
      path = tab + 1;
      while (*path == ' ' || *path == '\t') path++;
    } else {
      snprintf(idx_buf, sizeof(idx_buf), "%" PRIu64, total);
      id = idx_buf;
      path = s;
    }

    run_metrics m;
    run_option_a_input(path, &item_opts, &m);
    uint64_t idx = total;
    total++;
    const char *verdict = "ERROR";
    if (m.exit_code == 0) {
      n_accept++;
      verdict = "ACCEPT";
    } else if (m.exit_code == 1) {
      n_reject++;
      verdict = "REJECT";
    } else if (m.exit_code >= 10) {
      n_trap++;
      verdict = "TRAP";
    } else {
      n_error++;
      verdict = "ERROR";
    }

    printf("batch_case idx=%" PRIu64 " id=%s verdict=%s exit=%d ok=%d fmt=%s"
           " decls=%" PRIu64 " tasks=%" PRIu64 "/%" PRIu64 " failed_idx=%" PRId64
           " load_s=%.6f env_add_s=%.6f phase_a_s=%.6f check_s=%.6f phase_b_cpu_s=%.6f"
           " path=%s\n",
           idx, id, verdict, m.exit_code, m.ok, cf_format_name(m.fmt),
           m.env_decls, m.checked_tasks, m.total_tasks, m.failed_idx,
           m.load_s, m.env_add_s, m.phase_a_s, m.phase_b_wall_s, m.phase_b_cpu_s, path);
    fflush(stdout);
  }

  if (ferror(fp)) {
    fprintf(stderr, "error reading manifest %s: %s\n", manifest_path, strerror(errno));
    if (fp != stdin) fclose(fp);
    return 2;
  }
  if (fp != stdin) fclose(fp);

  double t_batch1 = now_mono_sec();
  struct rusage ru;
  getrusage(RUSAGE_SELF, &ru);
  double user_cpu = (double)ru.ru_utime.tv_sec + (double)ru.ru_utime.tv_usec * 1e-6;
  double sys_cpu  = (double)ru.ru_stime.tv_sec + (double)ru.ru_stime.tv_usec * 1e-6;

  printf("batch_summary total=%" PRIu64 " accept=%" PRIu64 " reject=%" PRIu64
         " error=%" PRIu64 " trap=%" PRIu64 " wall_s=%.6f user_cpu_s=%.6f"
         " sys_cpu_s=%.6f peak_rss_mib=%.2f\n",
         total, n_accept, n_reject, n_error, n_trap,
         t_batch1 - t_batch0, user_cpu, sys_cpu, (double)ru.ru_maxrss / 1024.0);

  if (opts->max_chunks > 0u) {
    return 4;
  }
  if (require_all_accept && n_accept != total) {
    return 1;
  }
  return 0;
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
    ok += untag_nat_or_die(r.value, "cx_native_self_test");
  }
  double c1 = now_thread_cpu_sec();
  wa->accepted = ok;
  wa->cpu_sec = c1 - c0;
  wa->bump_bytes = read_region_bump(region) - b0;
  munmap(region, (size_t)wa->region_bytes);
  return NULL;
}

static void print_hex64(const uint8_t h[IXE_ADDR_BYTES]) {
  for (size_t i = 0; i < IXE_ADDR_BYTES; i++) {
    printf("%02x", (unsigned)h[i]);
  }
}

/* Thread-aware default worker arena reset threshold (MiB):
 *   max(192, min(384, 3072 / workers)), clamped to half of `worker_region_gib`.
 * Gives 384 MiB at 1t..8t (cutting 1t resets ~14x vs 96 MiB while avoiding the
 * >=512 MiB InternCache growth cliff on unpatched 1427bcd81c) and 192 MiB at 16t
 * (keeping aggregate worker memory comfortably within Arena's 16 GiB RAM budget). */
static uint64_t default_worker_reset_mib(int workers, uint64_t worker_region_gib) {
  uint64_t w = (workers > 0) ? (uint64_t)workers : 1ULL;
  uint64_t mib = 3072ULL / w;
  if (mib < 192ULL) mib = 192ULL;
  if (mib > 384ULL) mib = 384ULL;
  if (worker_region_gib > 0ULL && worker_region_gib <= (UINT64_MAX >> 10)) {
    uint64_t half_region_mib = (worker_region_gib << 10) / 2ULL;
    if (half_region_mib > 0ULL && mib > half_region_mib) {
      mib = half_region_mib;
    }
  }
  return mib;
}

static void print_usage(const char *prog) {
  fprintf(stderr,
          "usage:\n"
          "  %s --selftest <0|1|2>\n"
          "  %s --bench-selftest <reps_per_worker> [--case <id>] [-t <workers>]\n"
          "  %s --ixe-info <file.ixe>\n"
          "  %s --verify-mprotect [-t <workers>] [--reps <R>] [--fuel <F>] [--boxed-w32|--packed-w32]\n"
          "  %s [--env] <file.cfk1|.cfkc|.ixk1|.ixkc|.ixe> [-t|--workers <N>] [--reps <R>]\n"
          "     [--batch-size <M>] [--fuel <F>] [--max-chunks <C>] [--max-chunk-mib <M>]\n"
          "     [--env-region-gib <G>] [--worker-region-gib <G>] [--worker-reset-mib <M>]\n"
          "     [--boxed-w32|--packed-w32] [--stats] [-q|--quiet]\n"
          "  %s --batch-manifest <manifest.txt|-> [-t|--workers <N>] [--batch-size <M>] [--fuel <F>]\n"
          "     [--max-chunks <C>] [--max-chunk-mib <M>] [--env-region-gib <G>]\n"
          "     [--worker-region-gib <G>] [--worker-reset-mib <M>] [--boxed-w32|--packed-w32]\n"
          "     [--require-all-accept] [-q|--quiet]\n",
          prog, prog, prog, prog, prog, prog);
}

int main(int argc, char **argv) {
  const char *env_path = NULL;
  const char *manifest_path = NULL;
  const char *ixe_info_path = NULL;
  int mode_selftest = 0;
  int mode_bench_selftest = 0;
  int mode_verify_mprotect = 0;
  int require_all_accept = 0;
  int packed_w32 =
#ifdef IXCC_PACKED_W32
      1;
#else
      0; /* Default `.boxed` for `--nat-cells` export params */
#endif
  int quiet = 0;
  int show_stats = 0;
  uint64_t selftest_arg = 0;
  uint64_t bench_case_id = 0;
  int workers = 1;
  uint64_t reps = 1;
  uint64_t batch_size = 16;
  uint64_t fuel = 100000;
  uint64_t max_chunks = 0;
  uint64_t max_chunk_mib = 16;
  uint64_t env_region_gib = 32;
  uint64_t worker_region_gib = 8;
  uint64_t worker_reset_mib = 0;
  int worker_reset_mib_explicit = 0;

  const uint64_t max_region_gib = ((uint64_t)SIZE_MAX) >> 30;
  const uint64_t max_reset_mib = ((uint64_t)SIZE_MAX) >> 20;

  const char *env_gib = getenv("IXCK_CF_REGION_GIB");
  if (env_gib && *env_gib) {
    uint64_t g = 0;
    if (parse_u64_strict(env_gib, &g) != 0 || g < 1u || g > max_region_gib) {
      fprintf(stderr, "error: invalid IXCK_CF_REGION_GIB='%s' (expected 1..%" PRIu64 ")\n",
              env_gib, max_region_gib);
      return 2;
    }
    env_region_gib = g;
    worker_region_gib = g;
  }

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
      print_usage(argv[0]);
      return 0;
    } else if (strcmp(argv[i], "--selftest") == 0 && i + 1 < argc) {
      mode_selftest = 1;
      const char *val = argv[++i];
      if (parse_u64_strict(val, &selftest_arg) != 0 || selftest_arg > 2u) {
        fprintf(stderr, "error: invalid --selftest '%s' (expected 0, 1, or 2)\n", val);
        return 2;
      }
    } else if (strcmp(argv[i], "--bench-selftest") == 0 && i + 1 < argc) {
      mode_bench_selftest = 1;
      const char *val = argv[++i];
      if (parse_u64_strict(val, &selftest_arg) != 0 || selftest_arg >= (1ULL << 63)) {
        fprintf(stderr, "error: invalid --bench-selftest '%s'\n", val);
        return 2;
      }
    } else if (strcmp(argv[i], "--case") == 0 && i + 1 < argc) {
      const char *val = argv[++i];
      if (parse_u64_strict(val, &bench_case_id) != 0 || bench_case_id >= (1ULL << 63)) {
        fprintf(stderr, "error: invalid --case '%s'\n", val);
        return 2;
      }
    } else if (strcmp(argv[i], "--ixe-info") == 0 && i + 1 < argc) {
      ixe_info_path = argv[++i];
    } else if (strcmp(argv[i], "--verify-mprotect") == 0) {
      mode_verify_mprotect = 1;
    } else if (strcmp(argv[i], "--packed-w32") == 0) {
      packed_w32 = 1;
    } else if (strcmp(argv[i], "--boxed-w32") == 0) {
      packed_w32 = 0;
    } else if (strcmp(argv[i], "-q") == 0 || strcmp(argv[i], "--quiet") == 0) {
      quiet = 1;
    } else if (strcmp(argv[i], "--stats") == 0) {
      show_stats = 1;
    } else if (strcmp(argv[i], "--require-all-accept") == 0) {
      require_all_accept = 1;
    } else if (strcmp(argv[i], "--env") == 0 && i + 1 < argc) {
      env_path = argv[++i];
    } else if (strcmp(argv[i], "--batch-manifest") == 0 && i + 1 < argc) {
      manifest_path = argv[++i];
    } else if ((strcmp(argv[i], "-t") == 0 || strcmp(argv[i], "--workers") == 0) && i + 1 < argc) {
      const char *val = argv[++i];
      uint64_t w = 0;
      if (parse_u64_strict(val, &w) != 0 || w < 1u || w > (uint64_t)INT_MAX) {
        fprintf(stderr, "error: invalid --workers '%s' (expected 1..%d)\n", val, INT_MAX);
        return 2;
      }
      workers = (int)w;
    } else if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) {
      const char *val = argv[++i];
      if (parse_u64_strict(val, &reps) != 0 || reps < 1u) {
        fprintf(stderr, "error: invalid --reps '%s' (expected >= 1)\n", val);
        return 2;
      }
    } else if (strcmp(argv[i], "--batch-size") == 0 && i + 1 < argc) {
      const char *val = argv[++i];
      if (parse_u64_strict(val, &batch_size) != 0 || batch_size < 1u ||
          batch_size >= (1ULL << 63)) {
        fprintf(stderr, "error: invalid --batch-size '%s' (expected 1..%" PRIu64 ")\n",
                val, (uint64_t)((1ULL << 63) - 1u));
        return 2;
      }
    } else if (strcmp(argv[i], "--fuel") == 0 && i + 1 < argc) {
      const char *val = argv[++i];
      if (parse_u64_strict(val, &fuel) != 0 || fuel >= (1ULL << 63)) {
        fprintf(stderr, "error: invalid --fuel '%s' (expected 0..%" PRIu64 ")\n",
                val, (uint64_t)((1ULL << 63) - 1u));
        return 2;
      }
    } else if (strcmp(argv[i], "--max-chunks") == 0 && i + 1 < argc) {
      const char *val = argv[++i];
      if (parse_u64_strict(val, &max_chunks) != 0) {
        fprintf(stderr, "error: invalid --max-chunks '%s'\n", val);
        return 2;
      }
    } else if (strcmp(argv[i], "--max-chunk-mib") == 0 && i + 1 < argc) {
      const char *val = argv[++i];
      if (parse_u64_strict(val, &max_chunk_mib) != 0 || max_chunk_mib < 1u ||
          max_chunk_mib > 64u) {
        fprintf(stderr, "error: invalid --max-chunk-mib '%s' (expected 1..64)\n", val);
        return 2;
      }
    } else if (strcmp(argv[i], "--env-region-gib") == 0 && i + 1 < argc) {
      const char *val = argv[++i];
      if (parse_u64_strict(val, &env_region_gib) != 0 || env_region_gib < 1u ||
          env_region_gib > max_region_gib) {
        fprintf(stderr, "error: invalid --env-region-gib '%s' (expected 1..%" PRIu64 ")\n",
                val, max_region_gib);
        return 2;
      }
    } else if (strcmp(argv[i], "--worker-region-gib") == 0 && i + 1 < argc) {
      const char *val = argv[++i];
      if (parse_u64_strict(val, &worker_region_gib) != 0 || worker_region_gib < 1u ||
          worker_region_gib > max_region_gib) {
        fprintf(stderr, "error: invalid --worker-region-gib '%s' (expected 1..%" PRIu64 ")\n",
                val, max_region_gib);
        return 2;
      }
    } else if (strcmp(argv[i], "--worker-reset-mib") == 0 && i + 1 < argc) {
      const char *val = argv[++i];
      if (parse_u64_strict(val, &worker_reset_mib) != 0 || worker_reset_mib > max_reset_mib) {
        fprintf(stderr, "error: invalid --worker-reset-mib '%s' (expected 0..%" PRIu64 ")\n",
                val, max_reset_mib);
        return 2;
      }
      worker_reset_mib_explicit = 1;
    } else if (argv[i][0] != '-' && !env_path) {
      env_path = argv[i];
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
      return 2;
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
    print_hex64(s.stored_root);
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
    uint64_t expected = (selftest_arg == 1ULL) ? 0ULL : 1ULL;
    printf("selftest case=%" PRIu64 " result=%" PRIu64 " expected=%" PRIu64
           " wall_ms=%.3f cpu_ms=%.3f bump_bytes=%" PRIu64 "\n",
           selftest_arg, val, expected, (w1 - w0) * 1e3, (c1 - c0) * 1e3, bump1 - bump0);
    munmap(region, (size_t)worker_region_bytes);
    if (val != expected) {
      fprintf(stderr, "selftest %" PRIu64 " MISMATCH: got %" PRIu64 ", expected %" PRIu64 "\n",
              selftest_arg, val, expected);
      return 1;
    }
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

  /* Modes 3, 4, 5: Option-A execution requires ArgRep.word (.placed) multi-root exports */
#ifndef IXCC_NAT_CELLS
  if (mode_verify_mprotect || env_path || manifest_path) {
    fprintf(stderr,
            "error: --verify-mprotect, --env, and --batch-manifest require ArgRep.word (.placed) exports\n"
            "  rebuild with -DIXCC_NAT_CELLS against a .placed --nat-cells object.\n");
    return 2;
  }
#endif

  if (!worker_reset_mib_explicit) {
    worker_reset_mib = default_worker_reset_mib(workers, worker_region_gib);
  }

  run_opts opts;
  opts.workers = workers;
  opts.reps = reps;
  opts.batch_size = batch_size;
  opts.fuel = fuel;
  opts.max_chunks = max_chunks;
  opts.max_chunk_mib = max_chunk_mib;
  opts.env_region_bytes = env_region_bytes;
  opts.worker_region_bytes = worker_region_bytes;
  opts.worker_reset_bytes = worker_reset_mib << 20;
  opts.stack_budget = stack_budget;
  opts.packed_w32 = packed_w32;
  opts.quiet = quiet;
  opts.show_stats = show_stats;
  opts.verify_mprotect = mode_verify_mprotect;

  /* Mode 3: Multi-file manifest sweep */
  if (manifest_path) {
    return run_batch_manifest(manifest_path, &opts, require_all_accept);
  }

  /* Mode 4 & 5: Single-file or --verify-mprotect */
  if (!mode_verify_mprotect && !env_path) {
    print_usage(argv[0]);
    return 2;
  }

  run_metrics m;
  run_option_a_input(env_path, &opts, &m);

  struct rusage ru;
  getrusage(RUSAGE_SELF, &ru);
  double user_cpu = (double)ru.ru_utime.tv_sec + (double)ru.ru_utime.tv_usec * 1e-6;
  double sys_cpu  = (double)ru.ru_stime.tv_sec + (double)ru.ru_stime.tv_usec * 1e-6;
  double proc_cpu = user_cpu + sys_cpu;

  printf("option_a_ok=%d rc=%d fmt=%s file_bytes=%" PRIu64 " workers=%d batch_size=%" PRIu64
         " env_decls=%" PRIu64 " total_tasks=%" PRIu64 " immortal_cells=%zu env_bump_bytes=%" PRIu64
         " load_s=%.6f env_empty_s=%.6f env_add_s=%.6f immortal_s=%.6f phase_a_s=%.6f"
         " checked_tasks=%" PRIu64 " failed_idx=%" PRId64
         " phase_b_wall_s=%.6f phase_b_cpu_s=%.6f total_wall_s=%.6f"
         " user_cpu_s=%.6f sys_cpu_s=%.6f proc_cpu_s=%.6f cpu_us_per_task=%.3f"
         " tasks_per_sec=%.1f max_worker_bump=%" PRIu64 " peak_rss_mib=%.2f"
         " worker_reset_mib=%" PRIu64 " worker_resets=%" PRIu64,
         m.ok, m.exit_code, cf_format_name(m.fmt), m.file_bytes, workers, batch_size,
         m.env_decls, m.total_tasks, m.immortal_cells, m.env_bump_bytes,
         m.load_s, m.env_empty_s, m.env_add_s, m.immortal_s, m.phase_a_s,
         m.checked_tasks, m.failed_idx,
         m.phase_b_wall_s, m.phase_b_cpu_s, m.total_wall_s,
         user_cpu, sys_cpu, proc_cpu,
         m.checked_tasks ? (m.phase_b_cpu_s * 1e6 / (double)m.checked_tasks) : 0.0,
         m.phase_b_wall_s > 0.0 ? ((double)m.checked_tasks / m.phase_b_wall_s) : 0.0,
         m.max_worker_bump, (double)ru.ru_maxrss / 1024.0,
         worker_reset_mib, m.worker_resets);
  if (mode_verify_mprotect) {
    printf(" hw_sigsegv_ok=%d neg_ctrl_ok=%d", m.hw_sigsegv_ok, m.neg_ctrl_ok);
  }
  printf("\n");
  return m.exit_code;
}

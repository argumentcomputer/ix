/*
 * Self-contained mock implementing the exact 7-root IxCC `--nat-cells` placed
 * ABI for `Native` (`cx_init`, `cx_drop`, `cx_native_*`), matching
 * `IxCK/Kernel/Checker/NativeABI.lean`.
 *
 * Allocates genuine IxCC-headered cells (ctor cells, boxed arrays, packed `.w64`
 * arrays, and `tag=0x7F03` BigNat leaf cells) inside `env_region` during Phase A
 * and reads them strictly read-only during Phase B under `mprotect(PROT_READ)`.
 *
 * Set `IXCK_CF_MOCK_FORCE_WRITE=1` to deliberately write into `env_word` during
 * Phase B and confirm `mprotect(PROT_READ)` immediately kills the process with SIGSEGV.
 */

#define _GNU_SOURCE
#include "ixe_loader.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  uint64_t status;
  uint64_t value;
} cx_result;

#define CX_BUDGET_OFFSET (64u - 48u)
#define CX_BUMP_OFFSET   (64u - 40u)
#define CX_LIMIT_OFFSET  (64u - 32u)

#define MOCK_HDR_CTOR_2_T0 0x0000000100000002ULL /* rc=1, tag=0, cls=0, scan=2 */
#define MOCK_HDR_CTOR_3    0x0000000100010003ULL /* rc=1, tag=1, cls=0, scan=3 */
#define MOCK_HDR_CTOR_2  0x0000000100020002ULL /* rc=1, tag=2, cls=0, scan=2 */
#define MOCK_HDR_BOXED   0x000000017F0100FFULL /* rc=1, tag=0x7F01, cls=0, scan=0xFF */
#define MOCK_HDR_PACKED  0x000000017F030000ULL /* rc=1, tag=0x7F03, cls=0, scan=0 */
#define MOCK_HDR_BIGNAT  0x000000017F030000ULL /* rc=1, tag=0x7F03, cls=0, scan=0 */

#define CF_CHECK_ERR_BIT 0x80000000ULL

static uint64_t *mock_bump_alloc(void *region, size_t nwords) {
  uint8_t *base = (uint8_t *)region;
  uint64_t bump = 0;
  uint64_t limit = 0;
  memcpy(&bump, base + CX_BUMP_OFFSET, 8);
  memcpy(&limit, base + CX_LIMIT_OFFSET, 8);
  size_t bytes = ((nwords * sizeof(uint64_t)) + 15u) & ~(size_t)15u;
  if (bump + bytes > limit) {
    return NULL;
  }
  uint64_t *ptr = (uint64_t *)(base + bump);
  bump += bytes;
  memcpy(base + CX_BUMP_OFFSET, &bump, 8);
  return ptr;
}

static uint32_t read_chunk_u32(const uint64_t *arr_cell, size_t word_idx) {
  uint64_t scan = arr_cell[0] & 0xFFULL;
  uint64_t len = arr_cell[1];
  if (word_idx >= len) return 0u;
  if (scan == 0xFFULL) {
    return (uint32_t)(arr_cell[3u + word_idx] >> 1);
  }
  const uint32_t *p = (const uint32_t *)(arr_cell + 3);
  return p[word_idx];
}

cx_result cx_init(void *region, uint64_t size, uint64_t stack_budget) {
  uint8_t *base = (uint8_t *)region;
  uint64_t bump = 128u;
  memcpy(base + CX_BUDGET_OFFSET, &stack_budget, 8);
  memcpy(base + CX_BUMP_OFFSET, &bump, 8);
  memcpy(base + CX_LIMIT_OFFSET, &size, 8);
  cx_result r = {0, 0};
  return r;
}

cx_result cx_drop(void *region, uint64_t word) {
  (void)region;
  (void)word;
  cx_result r = {0, 0};
  return r;
}

/*
 * Mock `PhaseAEnv` layout (a real 3-field IxCC constructor cell):
 *   cell[0] = MOCK_HDR_CTOR_3 (scan = 3)
 *   cell[1] = boxed array of chunk metadata nodes (2-field ctor holding a packed
 *             `.w64` array `[task_count, valid_flag]` and a `tag=0x7F03` BigNat leaf)
 *   cell[2] = tagged Nat holding cumulative task_count
 *   cell[3] = tagged Nat holding `failed` flag (0 = ok, 1 = failed)
 */
cx_result cx_mock_env_empty(void *region, uint64_t cap_tagged)
    __asm__("cx_native_env_empty.placed");
cx_result cx_mock_env_empty(void *region, uint64_t cap_tagged) {
  (void)cap_tagged;
  uint64_t *env = mock_bump_alloc(region, 4);
  uint64_t *arr = mock_bump_alloc(region, 3);
  if (!env || !arr) {
    cx_result err = {1, 0};
    return err;
  }
  arr[0] = MOCK_HDR_BOXED;
  arr[1] = 0;
  arr[2] = 0;

  env[0] = MOCK_HDR_CTOR_3;
  env[1] = (uint64_t)(uintptr_t)arr;
  env[2] = 1ULL; /* tagged Nat 0 */
  env[3] = 1ULL; /* failed = 0 */

  cx_result r = {0, (uint64_t)(uintptr_t)env};
  return r;
}

cx_result cx_mock_env_add_batch(void *region, uint64_t env_word,
                                uint64_t words_arr, uint64_t byte_len_tagged)
    __asm__("cx_native_env_add_batch.placed");
cx_result cx_mock_env_add_batch(void *region, uint64_t env_word,
                                uint64_t words_arr, uint64_t byte_len_tagged) {
  uint64_t byte_len = byte_len_tagged >> 1;
  const uint64_t *old_env = (const uint64_t *)(uintptr_t)env_word;
  const uint64_t *old_arr = (const uint64_t *)(uintptr_t)old_env[1];
  uint64_t old_n = old_arr[1];
  uint64_t old_tasks = old_env[2] >> 1;
  uint64_t old_failed = old_env[3] >> 1;

  if (old_failed) {
    cx_result r = {0, env_word};
    return r;
  }

  const uint64_t *in_cell = (const uint64_t *)(uintptr_t)words_arr;
  uint32_t magic = read_chunk_u32(in_cell, 0);
  uint32_t task_count = 0;
  uint32_t valid_flag = 1u;
  uint64_t failed = 0u;

  if (magic == CFK1_MAGIC) {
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
    if (byte_len < 12u || (byte_len % 4u) != 0u) {
      failed = 1u;
    } else {
      uint32_t decl_count = read_chunk_u32(in_cell, 1);
      task_count = read_chunk_u32(in_cell, 2);
      if (byte_len == 52u * 4u && decl_count == 1u && task_count == 1u) {
        int eq = 1;
        for (size_t i = 0; i < 52u; i++) {
          if (read_chunk_u32(in_cell, i) != k_valid_words[i]) {
            eq = 0;
            break;
          }
        }
        if (eq) valid_flag = 1u;
        else failed = 1u;
      } else if (byte_len == 34u * 4u && decl_count == 1u && task_count == 1u) {
        int eq = 1;
        for (size_t i = 0; i < 34u; i++) {
          if (read_chunk_u32(in_cell, i) != k_invalid_words[i]) {
            eq = 0;
            break;
          }
        }
        if (eq) valid_flag = 0u;
        else failed = 1u;
      } else if (byte_len == 12u && decl_count == 0u && task_count == 0u) {
        valid_flag = 1u;
      } else {
        failed = 1u;
      }
    }
  } else if (magic == IXEB_MAGIC) {
    task_count = read_chunk_u32(in_cell, 3);
    valid_flag = 1u;
  } else if (magic == IXK1_MAGIC) {
    task_count = read_chunk_u32(in_cell, 1);
    valid_flag = 1u;
  } else {
    failed = 1u;
  }

  uint64_t *packed = mock_bump_alloc(region, 5);
  uint64_t *bignat = mock_bump_alloc(region, 4);
  uint64_t *node = mock_bump_alloc(region, 3);
  uint64_t *new_arr = mock_bump_alloc(region, (size_t)(3u + old_n + 1u));
  uint64_t *new_env = mock_bump_alloc(region, 4);
  if (!packed || !bignat || !node || !new_arr || !new_env) {
    cx_result err = {1, 0};
    return err;
  }

  packed[0] = MOCK_HDR_PACKED;
  packed[1] = 2u;
  packed[2] = 2u;
  packed[3] = (uint64_t)task_count;
  packed[4] = (uint64_t)valid_flag;

  bignat[0] = MOCK_HDR_BIGNAT;
  bignat[1] = 1u;
  bignat[2] = 1u;
  bignat[3] = 0xDEADBEEFCAFEBABEULL;

  node[0] = MOCK_HDR_CTOR_2;
  node[1] = (uint64_t)(uintptr_t)packed;
  node[2] = (uint64_t)(uintptr_t)bignat;

  new_arr[0] = MOCK_HDR_BOXED;
  new_arr[1] = old_n + 1u;
  new_arr[2] = old_n + 1u;
  for (uint64_t i = 0; i < old_n; i++) {
    new_arr[3u + i] = old_arr[3u + i];
  }
  new_arr[3u + old_n] = (uint64_t)(uintptr_t)node;

  new_env[0] = MOCK_HDR_CTOR_3;
  new_env[1] = (uint64_t)(uintptr_t)new_arr;
  new_env[2] = ((old_tasks + (uint64_t)task_count) << 1) | 1ULL;
  new_env[3] = (failed << 1) | 1ULL;

  cx_result r = {0, (uint64_t)(uintptr_t)new_env};
  return r;
}

cx_result cx_mock_check_batch(void *region, uint64_t env_word,
                              uint64_t lo_tagged, uint64_t hi_tagged,
                              uint64_t fuel_tagged)
    __asm__("cx_native_check_batch.placed");
cx_result cx_mock_check_batch(void *region, uint64_t env_word,
                              uint64_t lo_tagged, uint64_t hi_tagged,
                              uint64_t fuel_tagged) {
  (void)fuel_tagged;
  uint64_t lo = lo_tagged >> 1;
  uint64_t hi = hi_tagged >> 1;

  const char *force_write = getenv("IXCK_CF_MOCK_FORCE_WRITE");
  if (force_write && force_write[0] == '1') {
    uint64_t *bad_ptr = (uint64_t *)(uintptr_t)env_word;
    bad_ptr[0] = 0ULL;
  }

  const uint64_t *env = (const uint64_t *)(uintptr_t)env_word;
  const uint64_t *arr = (const uint64_t *)(uintptr_t)env[1];
  uint64_t n = arr[1];
  uint64_t total_tasks = env[2] >> 1;
  uint64_t failed = env[3] >> 1;

  if ((env[0] & IXCC_RC_IMMORTAL_MASK) == 0ULL ||
      (arr[0] & IXCC_RC_IMMORTAL_MASK) == 0ULL) {
    cx_result err = {4, 0}; /* trap: un-immortalized env */
    return err;
  }

  if (failed) {
    cx_result r = {0, (CF_CHECK_ERR_BIT << 1) | 1ULL};
    return r;
  }

  uint64_t cursor = 0;
  for (uint64_t i = 0; i < n; i++) {
    const uint64_t *node = (const uint64_t *)(uintptr_t)arr[3u + i];
    const uint64_t *packed = (const uint64_t *)(uintptr_t)node[1];
    const uint64_t *bignat = (const uint64_t *)(uintptr_t)node[2];
    if ((node[0] & IXCC_RC_IMMORTAL_MASK) == 0ULL ||
        (packed[0] & IXCC_RC_IMMORTAL_MASK) == 0ULL ||
        (bignat[0] & IXCC_RC_IMMORTAL_MASK) == 0ULL) {
      cx_result err = {4, 0};
      return err;
    }
    uint64_t tc = packed[3];
    uint64_t valid = packed[4];
    if (!valid && cursor < hi && cursor + tc > lo) {
      uint64_t fail_idx = cursor > lo ? cursor : lo;
      uint64_t out = CF_CHECK_ERR_BIT | (fail_idx & 0x7FFFFFFFULL);
      cx_result r = {0, (out << 1) | 1ULL};
      return r;
    }
    cursor += tc;
  }

  uint64_t *scratch = mock_bump_alloc(region, 8);
  if (!scratch) {
    cx_result err = {1, 0};
    return err;
  }
  scratch[0] = total_tasks;

  uint64_t hi_clamped = hi > total_tasks ? total_tasks : hi;
  uint64_t ok = (hi_clamped > lo) ? (hi_clamped - lo) : 0ULL;
  cx_result r = {0, (ok << 1) | 1ULL};
  return r;
}

cx_result cx_mock_worker_cache_empty(void *region, uint64_t small_tagged)
    __asm__("cx_native_worker_cache_empty.placed");
cx_result cx_mock_worker_cache_empty(void *region, uint64_t small_tagged) {
  (void)small_tagged;
  uint64_t *cache = mock_bump_alloc(region, 4);
  if (!cache) {
    cx_result err = {1, 0};
    return err;
  }
  cache[0] = MOCK_HDR_CTOR_2_T0;
  cache[1] = 1ULL;
  cache[2] = 1ULL;
  cx_result r = {0, (uint64_t)(uintptr_t)cache};
  return r;
}

cx_result cx_mock_check_batch_cached(void *region, uint64_t env_word, uint64_t cache_word,
                                     uint64_t lo_tagged, uint64_t hi_tagged, uint64_t fuel_tagged)
    __asm__("cx_native_check_batch_cached.placed");
cx_result cx_mock_check_batch_cached(void *region, uint64_t env_word, uint64_t cache_word,
                                     uint64_t lo_tagged, uint64_t hi_tagged, uint64_t fuel_tagged) {
  cx_result r = cx_mock_check_batch(region, env_word, lo_tagged, hi_tagged, fuel_tagged);
  if (r.status != 0) {
    return r;
  }
  uint64_t *res = mock_bump_alloc(region, 3);
  if (!res) {
    cx_result err = {1, 0};
    return err;
  }
  res[0] = MOCK_HDR_CTOR_2_T0;
  res[1] = r.value;
  res[2] = cache_word;
  cx_result out = {0, (uint64_t)(uintptr_t)res};
  return out;
}

cx_result cx_mock_env_task_count(void *region, uint64_t env_word)
    __asm__("cx_native_env_task_count.placed");
cx_result cx_mock_env_task_count(void *region, uint64_t env_word) {
  (void)region;
  const uint64_t *env = (const uint64_t *)(uintptr_t)env_word;
  if ((env[0] & IXCC_RC_IMMORTAL_MASK) == 0ULL) {
    cx_result err = {4, 0};
    return err;
  }
  uint64_t total_tasks = env[2] >> 1;
  uint64_t failed = env[3] >> 1;
  uint64_t out = failed ? CF_CHECK_ERR_BIT : total_tasks;
  cx_result r = {0, (out << 1) | 1ULL};
  return r;
}

/* Matches `IxCK/Kernel/Checker/NativeABI.lean`:
 *   caseId = 0 -> 1 (valid polyId)
 *   caseId = 1 -> 0 (adversarial ill-typed reject)
 *   caseId = 2 -> 1 (corrupt CFK1 magic flagged in env.failed) */
cx_result cx_mock_selftest(void *region, uint64_t case_tagged)
    __asm__("cx_native_self_test.placed");
cx_result cx_mock_selftest(void *region, uint64_t case_tagged) {
  (void)region;
  uint64_t cid = case_tagged >> 1;
  uint64_t ans = (cid == 0ULL || cid == 2ULL) ? 1ULL : 0ULL;
  cx_result r = {0, (ans << 1) | 1ULL};
  return r;
}

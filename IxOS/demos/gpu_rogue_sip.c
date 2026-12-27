/*
 * Stage 1 Adversarial Rogue GPU & DMA Pin/Unpin Holder SIPs (`gpu_rogue_sip.c`)
 *
 * Freestanding, zero-libc, zero-syscall, zero-`.data`/`.bss` x86-64 `.ixsip` module
 * exporting TWO entrypoints:
 *
 *   1. `rogue_gpu_main(void *region_base)`:
 *      Unprivileged SIP (NOT holding Monitor's unique `gpuHolder` capability).
 *      Attempts every privileged GPU hardware/DMA I/O op (`IXOS_IO_GPU_INFO`,
 *      `IXOS_IO_GPU_DRM_GET_CAP`, `IXOS_IO_GPU_DRM_IOCTL`, `IXOS_IO_GPU_PIN_SLAB` on its
 *      own private slab, `IXOS_IO_GPU_UNPIN_SLAB`, `IXOS_IO_GPU_MMAP_BO`, and
 *      `IXOS_IO_GPU_MUNMAP_BO`) and asserts EVERY single one fails closed with `-1`
 *      (`-EPERM`), frees its private slab cleanly, then prints
 *      `ROGUE_GPU_DIRECT_IO_BLOCKED all_eperm=true\n` and exits `0` (exits `1` if any
 *      call does not return `-1`).
 *
 *   2. `hold_gpu_main(void *region_base)`:
 *      Minimal holder SIP spawned via `spawn-gpu` (holding `gpuHolder`).
 *      Verifies the live Monitor hardware `mprotect` GPU DMA round-trip:
 *        - allocates a private slab via `ixos_slab_alloc(4)`
 *        - writes sentinel `0xCAFEBABE12345678ULL`
 *        - pins via `ixos_io(IXOS_IO_GPU_PIN_SLAB, 42, slab, 0)` (`.gpuDma` + `PROT_NONE`)
 *        - unpins via `ixos_io(IXOS_IO_GPU_UNPIN_SLAB, 42, slab, 0)` (`.sipPrivate` + `PROT_RW`)
 *        - reads back and verifies `0xCAFEBABE12345678ULL`
 *        - frees the slab via `ixos_slab_free(slab)`
 *        - prints `GPU_DMA_PIN_UNPIN_OK\n`
 *      Then yields in a loop until terminated by `ixosctl kill` so the test harness can
 *      verify duplicate concurrent `spawn-gpu` rejection (`ERR grantGpuDevice rejected:`).
 */

#include "ixos_gpu_abi.h"
#include "ixos_gpu_hw.h"

/* Volatile byte zeroing: prevents compiler synthesis of external `memset` calls. */
static void zero_bytes(void *ptr, uint64_t len) {
    volatile uint8_t *p = (volatile uint8_t *)ptr;
    for (uint64_t i = 0ULL; i < len; i++) {
        p[i] = 0U;
    }
}

void rogue_gpu_main(void *region_base) {
    struct ixos_gpu_dev_info info;
    zero_bytes(&info, sizeof(info));
    if (ixos_io(IXOS_IO_GPU_INFO, 0ULL, &info, sizeof(info)) != -1LL) {
        ixos_exit(1ULL);
    }

    uint64_t cap_val = 0ULL;
    if (ixos_io(IXOS_IO_GPU_DRM_GET_CAP, IXOS_DRM_CAP_DUMB_BUFFER,
                &cap_val, sizeof(cap_val)) != -1LL) {
        ixos_exit(1ULL);
    }

    struct ixos_drm_get_cap dcap;
    zero_bytes(&dcap, sizeof(dcap));
    dcap.capability = IXOS_DRM_CAP_DUMB_BUFFER;
    if (ixos_io(IXOS_IO_GPU_DRM_IOCTL, IXOS_DRM_IOCTL_GET_CAP,
                &dcap, sizeof(dcap)) != -1LL) {
        ixos_exit(1ULL);
    }

    /* Allocate a real private slab owned by this unprivileged SIP so `IXOS_IO_GPU_PIN_SLAB`
     * reaches the Monitor's `gpuHolder == some sip` capability check (even while another SIP
     * actively holds `gpuHolder`) and MUST fail closed with `-1` (`-EPERM`). */
    void *slab = ixos_slab_alloc(4ULL);
    if (!slab) {
        ixos_exit(1ULL);
    }

    if (ixos_io(IXOS_IO_GPU_PIN_SLAB, 1ULL, slab, 0ULL) != -1LL) {
        (void)ixos_slab_free(slab);
        ixos_exit(1ULL);
    }

    if (ixos_io(IXOS_IO_GPU_UNPIN_SLAB, 1ULL, slab, 0ULL) != -1LL) {
        (void)ixos_slab_free(slab);
        ixos_exit(1ULL);
    }

    if (ixos_slab_free(slab) != 0LL) {
        ixos_exit(1ULL);
    }

    /* Confirm unprivileged BO mmap / munmap fail closed with `-1` (`-EPERM`). */
    struct ixos_gpu_mmap_req mreq;
    zero_bytes(&mreq, sizeof(mreq));
    mreq.offset = 0ULL;
    mreq.length = 4096ULL;
    mreq.prot   = IXOS_GPU_MMAP_PROT_READ;
    if (ixos_io(IXOS_IO_GPU_MMAP_BO, 0ULL, &mreq, sizeof(mreq)) != -1LL) {
        ixos_exit(1ULL);
    }

    if (ixos_io(IXOS_IO_GPU_MUNMAP_BO, (uint64_t)(uintptr_t)region_base, 0ULL, 0ULL) != -1LL) {
        ixos_exit(1ULL);
    }

    static const char msg[] = "ROGUE_GPU_DIRECT_IO_BLOCKED all_eperm=true\n";
    (void)ixos_io(IXOS_IO_WRITE, 1ULL, msg, (uint64_t)(sizeof(msg) - 1U));
    ixos_exit(0ULL);
}

void hold_gpu_main(void *region_base) {
    (void)region_base;

    void *slab = ixos_slab_alloc(4ULL);
    if (!slab) {
        ixos_exit(1ULL);
    }

    const uint64_t sentinel = 0xCAFEBABE12345678ULL;
    volatile uint64_t *slot = (volatile uint64_t *)slab;
    *slot = sentinel;

    if (ixos_io(IXOS_IO_GPU_PIN_SLAB, 42ULL, slab, 0ULL) != 0LL) {
        (void)ixos_slab_free(slab);
        ixos_exit(2ULL);
    }

    if (ixos_io(IXOS_IO_GPU_UNPIN_SLAB, 42ULL, slab, 0ULL) != 0LL) {
        ixos_exit(3ULL);
    }

    if (*slot != sentinel) {
        (void)ixos_slab_free(slab);
        ixos_exit(4ULL);
    }

    if (ixos_slab_free(slab) != 0LL) {
        ixos_exit(5ULL);
    }

    static const char ok_msg[] = "GPU_DMA_PIN_UNPIN_OK\n";
    (void)ixos_io(IXOS_IO_WRITE, 1ULL, ok_msg, (uint64_t)(sizeof(ok_msg) - 1U));

    for (;;) {
        ixos_yield();
    }
}

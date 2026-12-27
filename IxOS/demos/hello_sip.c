/*
 * Standalone + Daemon-compatible IxOS SIP demo (`hello_sip.c`).
 *
 * The exact same `.ixsip` compiled from this file runs BOTH:
 *   1. Directly on Linux as a zero-libc static ELF64 (`ixos-compile pack ... --standalone-elf`), AND
 *   2. Inside the living multi-core `ixosd` daemon (`ixosctl load` + `ixosctl spawn`).
 */

#include "ixos_abi.h"

struct line_buf {
    char data[256];
    uint64_t len;
};

static void lb_str(struct line_buf *lb, const char *s) {
    while (*s != '\0' && lb->len < sizeof(lb->data)) {
        lb->data[lb->len++] = *s++;
    }
}

static void lb_hex64(struct line_buf *lb, uint64_t v) {
    static const char hex[16] = "0123456789abcdef";
    lb_str(lb, "0x");
    for (int i = 0; i < 16 && lb->len < sizeof(lb->data); i++) {
        lb->data[lb->len++] = hex[(v >> (60 - 4 * i)) & 0xFULL];
    }
}

static void lb_flush(struct line_buf *lb) {
    if (lb->len > 0) {
        (void)ixos_io(IXOS_IO_WRITE, 1, lb->data, lb->len);
        lb->len = 0;
    }
}

uint64_t hello_main(void *region_base) {
    (void)region_base;
    struct line_buf lb;
    lb.len = 0;

    lb_str(&lb, "Hello from IxOS SIP! Allocating a 64 KiB slab...\n");
    lb_flush(&lb);

    uint8_t *slab = (uint8_t *)ixos_slab_alloc(4);
    if (!slab) {
        lb_str(&lb, "ERROR: slab allocation failed\n");
        lb_flush(&lb);
        return 1;
    }

    const char *msg = "Slab readback OK at ";
    for (uint64_t i = 0; i < 20; i++) slab[i] = (uint8_t)msg[i];
    slab[20] = '\0';

    lb_str(&lb, (const char *)slab);
    lb_hex64(&lb, (uint64_t)(uintptr_t)slab);
    lb_str(&lb, "\n");
    lb_flush(&lb);

    /* Cooperative yield (no-op in standalone ELF; yields core in ixosd). */
    ixos_yield();

    if (ixos_slab_free(slab) != 0) {
        lb_str(&lb, "ERROR: slab free failed\n");
        lb_flush(&lb);
        return 2;
    }
    lb_str(&lb, "Freed slab cleanly. Exiting 0.\n");
    lb_flush(&lb);
    return 0;
}

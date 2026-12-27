/*
 * Multi-entrypoint IxOS SIP demo (`multicore_ipc_sip.c`).
 *
 * Exports FOUR distinct entrypoints inside ONE `.ixsip` binary:
 *   1. `producer(region, chan_id, peer_id)`:
 *        - Allocates a 64 KiB slab, writes a payload, freezes it (`PROT_READ`),
 *          zero-copy sends `IXOS_MSG_FROZEN` over `chan_id`, drops its own ref.
 *        - Allocates a second 64 KiB slab, writes an owned payload, and transfers
 *          exclusive ownership via `IXOS_MSG_OWNED` (`PROT_NONE` in transit).
 *   2. `consumer(region, chan_id, peer_id)`:
 *        - Receives `IXOS_MSG_FROZEN` (blocking if needed), prints the exact same 64-bit
 *          virtual pointer and text directly with zero copy, drops the arena (reclaiming slab 1).
 *        - Receives `IXOS_MSG_OWNED`, mutates byte 0 in place (proving restored `PROT_RW`),
 *          prints the exact pointer and mutated payload, and frees slab 2.
 *   3. `spinner(region, tag, rounds)`:
 *        - Runs `rounds` cooperative iterations calling `ixos_yield()` to exercise parallel
 *          M:N scheduling across all worker CPU cores in `ixosd`.
 *   4. `holder(region)`:
 *        - Allocates 2 slabs and yields indefinitely until forcibly terminated by `ixosctl kill`,
 *          exercising isolated Monitor teardown & full slab reclamation.
 */

#include "ixos_abi.h"

/* Must match the channel typeAddr passed to `ixosctl spawn-pair`! */
static const uint64_t PACKET_TYPE_ADDR[4] = {
    0x00000000000000aaULL,
    0x00000000000000bbULL,
    0x00000000000000ccULL,
    0x00000000000000ddULL
};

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

static void lb_u64(struct line_buf *lb, uint64_t v) {
    char rev[24];
    int r = 0;
    if (v == 0) {
        rev[r++] = '0';
    } else {
        while (v > 0) {
            rev[r++] = (char)('0' + (v % 10));
            v /= 10;
        }
    }
    while (r > 0 && lb->len < sizeof(lb->data)) {
        lb->data[lb->len++] = rev[--r];
    }
}

static void lb_flush(struct line_buf *lb) {
    if (lb->len > 0) {
        (void)ixos_io(IXOS_IO_WRITE, 1, lb->data, lb->len);
        lb->len = 0;
    }
}

static void copy_bytes(uint8_t *dst, const char *src, uint64_t len) {
    for (uint64_t i = 0; i < len; i++) {
        dst[i] = (uint8_t)src[i];
    }
}

uint64_t producer(void *region_base, uint64_t chan_id, uint64_t peer_id) {
    (void)region_base;
    (void)peer_id;
    struct line_buf lb;
    lb.len = 0;

    /* 1. Zero-copy FROZEN arena transfer (hardware PF_R shared pointer) */
    uint8_t *slab1 = (uint8_t *)ixos_slab_alloc(4);
    if (!slab1) {
        lb_str(&lb, "producer: slab1 alloc failed\n");
        lb_flush(&lb);
        return 1;
    }
    const char *msg1 = "ZERO-COPY FROZEN DATA (PF_R)";
    copy_bytes(slab1, msg1, 28);
    slab1[28] = '\0';

    lb_str(&lb, "producer: freezing slab1 ptr=");
    lb_hex64(&lb, (uint64_t)(uintptr_t)slab1);
    lb_str(&lb, " -> chan=");
    lb_u64(&lb, chan_id);
    lb_str(&lb, "\n");
    lb_flush(&lb);

    int64_t aid = ixos_freeze_arena(slab1, PACKET_TYPE_ADDR);
    if (aid < 0) {
        lb_str(&lb, "producer: freeze failed\n");
        lb_flush(&lb);
        return 2;
    }
    if (ixos_ipc_send(chan_id, IXOS_MSG_FROZEN, (uint64_t)aid, 0, PACKET_TYPE_ADDR) != 0) {
        lb_str(&lb, "producer: sendFrozen failed\n");
        lb_flush(&lb);
        return 3;
    }
    (void)ixos_drop_arena((uint64_t)aid);

    ixos_yield();

    /* 2. Zero-copy UNIQUE (!) owned slab ownership transfer */
    uint8_t *slab2 = (uint8_t *)ixos_slab_alloc(4);
    if (!slab2) {
        lb_str(&lb, "producer: slab2 alloc failed\n");
        lb_flush(&lb);
        return 4;
    }
    const char *msg2 = "?UNIQUE OWNED SLAB TRANSFER";
    copy_bytes(slab2, msg2, 27);
    slab2[27] = '\0';

    lb_str(&lb, "producer: sending owned slab2 ptr=");
    lb_hex64(&lb, (uint64_t)(uintptr_t)slab2);
    lb_str(&lb, "\n");
    lb_flush(&lb);

    if (ixos_ipc_send(chan_id, IXOS_MSG_OWNED, (uint64_t)(uintptr_t)slab2, 0, PACKET_TYPE_ADDR) != 0) {
        lb_str(&lb, "producer: sendOwned failed\n");
        lb_flush(&lb);
        return 5;
    }

    lb_str(&lb, "producer: done!\n");
    lb_flush(&lb);
    return 0;
}

uint64_t consumer(void *region_base, uint64_t chan_id, uint64_t peer_id) {
    (void)region_base;
    (void)peer_id;
    struct line_buf lb;
    lb.len = 0;

    /* 1. Receive FROZEN pointer zero-copy */
    struct ixos_msg m1;
    m1.kind = 99; m1.value = 0; m1.handle = 0;
    if (ixos_ipc_recv(chan_id, 4, &m1) != 0 || m1.kind != IXOS_MSG_FROZEN) {
        lb_str(&lb, "consumer: recv frozen failed\n");
        lb_flush(&lb);
        return 1;
    }
    lb_str(&lb, "consumer: recv FROZEN ptr=");
    lb_hex64(&lb, m1.value);
    lb_str(&lb, " text=\"");
    lb_str(&lb, (const char *)(uintptr_t)m1.value);
    lb_str(&lb, "\"\n");
    lb_flush(&lb);

    if (ixos_drop_arena(m1.handle) != 0) {
        lb_str(&lb, "consumer: dropArena failed\n");
        lb_flush(&lb);
        return 2;
    }

    /* 2. Receive UNIQUE (!) owned slab zero-copy, mutate in place, and free */
    struct ixos_msg m2;
    m2.kind = 99; m2.value = 0; m2.handle = 0;
    if (ixos_ipc_recv(chan_id, 4, &m2) != 0 || m2.kind != IXOS_MSG_OWNED) {
        lb_str(&lb, "consumer: recv owned failed\n");
        lb_flush(&lb);
        return 3;
    }
    uint8_t *owned_buf = (uint8_t *)(uintptr_t)m2.value;
    owned_buf[0] = '!';
    lb_str(&lb, "consumer: recv OWNED  ptr=");
    lb_hex64(&lb, m2.value);
    lb_str(&lb, " mutated=\"");
    lb_str(&lb, (const char *)owned_buf);
    lb_str(&lb, "\"\n");
    lb_flush(&lb);

    if (ixos_slab_free(owned_buf) != 0) {
        lb_str(&lb, "consumer: slabFree failed\n");
        lb_flush(&lb);
        return 4;
    }

    lb_str(&lb, "consumer: done!\n");
    lb_flush(&lb);
    return 0;
}

uint64_t spinner(void *region_base, uint64_t tag, uint64_t rounds) {
    (void)region_base;
    if (rounds == 0) rounds = 5;
    struct line_buf lb;
    lb.len = 0;
    volatile uint64_t acc = tag + 1;
    for (uint64_t r = 0; r < rounds; r++) {
        for (uint64_t k = 0; k < 2500000; k++) {
            acc = acc * 6364136223846793005ULL + 1442695040888963407ULL;
        }
        lb_str(&lb, "spinner tag=");
        lb_u64(&lb, tag);
        lb_str(&lb, " round=");
        lb_u64(&lb, r + 1);
        lb_str(&lb, "/");
        lb_u64(&lb, rounds);
        lb_str(&lb, "\n");
        lb_flush(&lb);
        ixos_yield();
    }
    return acc & 0;
}

uint64_t holder(void *region_base) {
    (void)region_base;
    struct line_buf lb;
    lb.len = 0;
    void *s1 = ixos_slab_alloc(4);
    void *s2 = ixos_slab_alloc(4);
    lb_str(&lb, "holder: allocated 2 slabs (");
    lb_hex64(&lb, (uint64_t)(uintptr_t)s1);
    lb_str(&lb, ", ");
    lb_hex64(&lb, (uint64_t)(uintptr_t)s2);
    lb_str(&lb, "), yielding until killed...\n");
    lb_flush(&lb);
    for (uint64_t i = 0; i < 1000000; i++) {
        volatile uint64_t x = 0;
        for (uint64_t k = 0; k < 1000000; k++) x += k;
        ixos_yield();
    }
    return 0;
}

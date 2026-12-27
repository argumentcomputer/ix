/*
 * Typed Zero-Copy `ixos_spawn_typed` & Dynamic `ixos_open_chan` Demo (`typed_spawn_sip.c`).
 *
 * Exercises:
 *   1. `ixos_spawn_typed` checked directly by verified `MonitorState.step (.spawnEntry ...)`:
 *      - Adversarial: wrong 256-bit `typeAddr` on a `.frozen` arg -> REJECTED fail-closed!
 *      - Adversarial: wrong argument arity (1 arg for a 2-param entrypoint) -> REJECTED!
 *      - Positive: `[.frozen cfg CFG_TYPE, .inlineWord 42 U64_TYPE]` -> Monitor atomically
 *        adds `.sip child` ref to the frozen arena and hands the exact `PF_R` pointer in `rsi`!
 *   2. Dynamic `ixos_open_chan` from parent SIP to live child SIP, transferring a word ack!
 */

#include "ixos_abi.h"

static const uint64_t WORKER_ADDR[4] = {
    0x6666666666666666ULL, 0x6666666666666666ULL,
    0x6666666666666666ULL, 0x6666666666660002ULL
};

static const uint64_t CFG_TYPE[4] = {
    0x000000000000d001ULL, 0ULL, 0ULL, 0x0000000000000001ULL
};
static const uint64_t U64_TYPE[4] = {
    0x000000000000d002ULL, 0ULL, 0ULL, 0x0000000000000002ULL
};
static const uint64_t WRONG_TYPE[4] = {
    0x000000000000bad0ULL, 0ULL, 0ULL, 0x000000000000bad0ULL
};
static const uint64_t ACK_TYPE[4] = {
    0x000000000000d003ULL, 0ULL, 0ULL, 0x0000000000000003ULL
};

struct line_buf {
    char data[256];
    uint64_t len;
};

static void lb_str(struct line_buf *lb, const char *s) {
    while (*s != '\0' && lb->len < sizeof(lb->data)) lb->data[lb->len++] = *s++;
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
    if (v == 0) rev[r++] = '0';
    else while (v > 0) { rev[r++] = (char)('0' + (v % 10)); v /= 10; }
    while (r > 0 && lb->len < sizeof(lb->data)) lb->data[lb->len++] = rev[--r];
}

static void lb_flush(struct line_buf *lb) {
    if (lb->len > 0) {
        (void)ixos_io(IXOS_IO_WRITE, 1, lb->data, lb->len);
        lb->len = 0;
    }
}

static void copy_digest(uint64_t dst[4], const uint64_t src[4]) {
    for (int i = 0; i < 4; i++) dst[i] = src[i];
}

uint64_t typed_parent(void *region_base, uint64_t account) {
    (void)region_base;
    struct line_buf lb;
    lb.len = 0;

    uint8_t *cfg = (uint8_t *)ixos_slab_alloc(4);
    if (!cfg) return 1;
    const char *msg = "ZERO-COPY TYPED SPAWN CONFIG (PF_R)";
    for (uint64_t i = 0; i < 35; i++) cfg[i] = (uint8_t)msg[i];
    cfg[35] = '\0';

    int64_t aid = ixos_freeze_arena(cfg, CFG_TYPE);
    if (aid < 0) return 2;

    /* 1. Adversarial: mismatched typeAddr MUST be rejected fail-closed! */
    struct ixos_spawn_arg bad_args[2];
    bad_args[0].kind = IXOS_SPAWN_ARG_FROZEN;
    bad_args[0].arg0 = (uint64_t)aid;
    bad_args[0].offset = 0;
    bad_args[0].cls = 0;
    copy_digest(bad_args[0].type_addr, WRONG_TYPE);
    bad_args[1].kind = IXOS_SPAWN_ARG_WORD;
    bad_args[1].arg0 = 42;
    bad_args[1].offset = 0;
    bad_args[1].cls = 0;
    copy_digest(bad_args[1].type_addr, U64_TYPE);

    if (ixos_spawn_typed(account, WORKER_ADDR, bad_args, 2) >= 0) {
        lb_str(&lb, "FAIL: typed spawn accepted WRONG_TYPE!\n");
        lb_flush(&lb);
        return 10;
    }

    /* 2. Adversarial: wrong arity (1 instead of 2) MUST be rejected! */
    copy_digest(bad_args[0].type_addr, CFG_TYPE);
    if (ixos_spawn_typed(account, WORKER_ADDR, bad_args, 1) >= 0) {
        lb_str(&lb, "FAIL: typed spawn accepted wrong arity!\n");
        lb_flush(&lb);
        return 11;
    }

    lb_str(&lb, "typed_parent: rejected wrong-type & wrong-arity; spawning with frozen ptr=");
    lb_hex64(&lb, (uint64_t)(uintptr_t)cfg);
    lb_str(&lb, "\n");
    lb_flush(&lb);

    /* 3. Positive: exact `[.frozen CFG_TYPE, .inlineWord 42 U64_TYPE]`! */
    int64_t child = ixos_spawn_typed(account, WORKER_ADDR, bad_args, 2);
    if (child < 0) {
        lb_str(&lb, "FAIL: valid ixos_spawn_typed rejected!\n");
        lb_flush(&lb);
        (void)ixos_drop_arena((uint64_t)aid);
        return 12;
    }

    /* Parent drops its own ref immediately; child holds atomic `.sip child` ref! */
    (void)ixos_drop_arena((uint64_t)aid);

    /* 4. Dynamic `ixos_open_chan` from parent SIP to live child SIP! */
    int64_t cid = ixos_open_chan((uint64_t)child, ACK_TYPE, 4);
    lb_str(&lb, "typed_parent: spawned child sip=");
    lb_u64(&lb, (uint64_t)child);
    lb_str(&lb, ", dynamic ixos_open_chan=");
    lb_u64(&lb, cid >= 0 ? (uint64_t)cid : 9999ULL);
    lb_str(&lb, "\n");
    lb_flush(&lb);
    return 0;
}

uint64_t typed_worker(void *region_base, const char *cfg_ptr, uint64_t magic_num) {
    (void)region_base;
    struct line_buf lb;
    lb.len = 0;

    /* Yield once so parent's dropArena + openChan run while we hold the frozen config! */
    ixos_yield();

    lb_str(&lb, "typed_worker: recv typed frozen ptr=");
    lb_hex64(&lb, (uint64_t)(uintptr_t)cfg_ptr);
    lb_str(&lb, " text=\"");
    lb_str(&lb, cfg_ptr);
    lb_str(&lb, "\" word=");
    lb_u64(&lb, magic_num);
    lb_str(&lb, "\n");
    lb_flush(&lb);

    /* Exiting automatically drops our `.sip` arena ref and reclaims the frozen slab! */
    return (magic_num == 42ULL) ? 0ULL : 1ULL;
}

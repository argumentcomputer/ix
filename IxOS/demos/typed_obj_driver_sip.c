/*
 * Zero-Copy Lean-to-Lean Typed Object Sharing Orchestrator (`typed_obj_driver_sip.c`).
 *
 * Notice this coordinator NEVER parses, constructs, inspects, or serializes a single AST node!
 * All Lean `Expr` / `Arith` construction, pattern matching, evaluation, and Perceus FBIP
 * in-place reuse happen 100% inside independently compiled pure-Lean `IxCC` `.pure` SIPs:
 *
 *   1. Direct isolated `.pure` call `ProdMod.buildExpr(5)` -> `FROZEN` (`PF_R`) Lean heap AST.
 *   2. Adversarial check: passing `ProdMod.Expr` frozen arena to `BadMod.evalBad`
 *      (`BadMod.BadExpr` has a different 256-bit Ixon hash) -> REJECTED fail-closed!
 *   3. Concurrent multi-core `FROZEN` (`PF_R`) sharing: spawns `ConsMod.evalArith` AND
 *      `ConsMod.doubleArith` in parallel across sibling cores on the EXACT SAME `PF_R` pointer!
 *      - `evalArith` returns `89` directly (zero copy, zero `PF_R` faults).
 *      - `doubleArith` reads `PF_R` (`rc = INT32_MIN < 0`), produces a fresh doubled `PF_R` AST,
 *        which `evalArith` evaluates to `2954`!
 *   4. Unique (`!`) `OWNED` transfer + ZERO-ALLOCATION Perceus FBIP in-place mutation:
 *      - `ProdMod.buildExpr(5)` returns an `OWNED` slab (`rc = 0` unique).
 *      - Transfers exclusive slab ownership directly to `ConsMod.doubleArith`.
 *      - Asserts `result_ptr == input_ptr` AND `bump_after == bump_before` (0 new bytes!).
 *      - Passes that mutated `OWNED` slab directly to `ConsMod.evalArith` -> returns `2954`!
 */

#include "ixos_abi.h"

/* Real 256-bit Ixon v5 typeAddr digests injected at compile time from `ix compile --report`! */
static const uint64_t EXPR_TYPE[4] = { EXPR_W0, EXPR_W1, EXPR_W2, EXPR_W3 };
static const uint64_t BAD_TYPE[4]  = { BAD_W0,  BAD_W1,  BAD_W2,  BAD_W3  };
static const uint64_t NAT_TYPE[4]  = {
    0x000000000000a001ULL, 0ULL, 0ULL, 0x0000000000000001ULL
};

static const uint64_t BUILD_EXPR_ADDR[4] = {
    0x7777777777777777ULL, 0x7777777777777777ULL,
    0x7777777777777777ULL, 0x7777777777770001ULL
};
static const uint64_t EVAL_FROZEN_ADDR[4] = {
    0x7777777777777777ULL, 0x7777777777777777ULL,
    0x7777777777777777ULL, 0x7777777777770002ULL
};
static const uint64_t DOUBLE_FROZEN_ADDR[4] = {
    0x7777777777777777ULL, 0x7777777777777777ULL,
    0x7777777777777777ULL, 0x7777777777770003ULL
};
static const uint64_t DOUBLE_OWNED_ADDR[4] = {
    0x7777777777777777ULL, 0x7777777777777777ULL,
    0x7777777777777777ULL, 0x7777777777770004ULL
};
static const uint64_t EVAL_OWNED_ADDR[4] = {
    0x7777777777777777ULL, 0x7777777777777777ULL,
    0x7777777777777777ULL, 0x7777777777770005ULL
};
static const uint64_t BAD_EVAL_ADDR[4] = {
    0x7777777777777777ULL, 0x7777777777777777ULL,
    0x7777777777777777ULL, 0x7777777777770006ULL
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

uint64_t driver_main(void *region_base, uint64_t account, uint64_t self_sid) {
    (void)region_base;
    struct line_buf lb;
    lb.len = 0;

    /* ========================================================================
     * 1. Pure Lean `ProdMod.buildExpr(5)` -> FROZEN (`PF_R`, `rc = INT32_MIN`)
     * ======================================================================== */
    int64_t ch_build = ixos_open_chan(self_sid, EXPR_TYPE, 1);
    if (ch_build < 0) return 10;

    struct ixos_spawn_arg args[2];
    args[0].kind = IXOS_SPAWN_ARG_WORD;
    args[0].arg0 = 5ULL;
    args[0].offset = 0;
    args[0].cls = 0;
    copy_digest(args[0].type_addr, NAT_TYPE);

    args[1].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    args[1].arg0 = (uint64_t)ch_build;
    args[1].offset = 0; /* 0 = seal & freeze PF_R */
    args[1].cls = 0;
    copy_digest(args[1].type_addr, EXPR_TYPE);

    if (ixos_spawn_typed(account, BUILD_EXPR_ADDR, args, 2) < 0) return 11;

    struct ixos_msg m_expr = {0, 0, 0};
    if (ixos_ipc_recv((uint64_t)ch_build, 4, &m_expr) != 0 || m_expr.kind != IXOS_MSG_FROZEN) {
        return 12;
    }
    uint64_t expr_ptr = m_expr.value;
    uint64_t expr_aid = m_expr.handle;
    uint64_t expr_off = expr_ptr & 0xFFFFULL;

    lb_str(&lb, "1. ProdMod.buildExpr(5) -> FROZEN (PF_R) Lean Expr ptr=");
    lb_hex64(&lb, expr_ptr);
    lb_str(&lb, " (off=");
    lb_u64(&lb, expr_off);
    lb_str(&lb, ")\n");
    lb_flush(&lb);

    /* ========================================================================
     * 2. Adversarial: pass `ProdMod.Expr` to `BadMod.evalBad` (different hash!)
     * ======================================================================== */
    int64_t ch_bad = ixos_open_chan(self_sid, NAT_TYPE, 1);
    if (ch_bad < 0) return 20;

    args[0].kind = IXOS_SPAWN_ARG_FROZEN;
    args[0].arg0 = expr_aid;
    args[0].offset = expr_off;
    args[0].cls = 0;
    copy_digest(args[0].type_addr, EXPR_TYPE); /* actual arena type != BAD_TYPE */

    args[1].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    args[1].arg0 = (uint64_t)ch_bad;
    args[1].offset = 0;
    args[1].cls = 0;
    copy_digest(args[1].type_addr, NAT_TYPE);

    if (ixos_spawn_typed(account, BAD_EVAL_ADDR, args, 2) >= 0) {
        lb_str(&lb, "FAIL: Monitor accepted ProdMod.Expr for BadMod.BadExpr!\n");
        lb_flush(&lb);
        return 21;
    }
    /* Also verify forging `BAD_TYPE` on the SpawnArg fails against arena's true `typeAddr`! */
    copy_digest(args[0].type_addr, BAD_TYPE);
    if (ixos_spawn_typed(account, BAD_EVAL_ADDR, args, 2) >= 0) {
        lb_str(&lb, "FAIL: Monitor accepted forged BAD_TYPE on ProdMod.Expr arena!\n");
        lb_flush(&lb);
        return 22;
    }
    lb_str(&lb, "2. Adversarial BadMod.evalBad rejected fail-closed (256-bit Ixon hash mismatch)\n");
    lb_flush(&lb);

    /* ========================================================================
     * 3. Concurrent multi-core `FROZEN` (`PF_R`) sharing: `ConsMod.evalArith`
     *    AND `ConsMod.doubleArith` reading the EXACT SAME `PF_R` pointer!
     * ======================================================================== */
    int64_t ch_eval = ixos_open_chan(self_sid, NAT_TYPE, 1);
    int64_t ch_dbl  = ixos_open_chan(self_sid, EXPR_TYPE, 1);
    if (ch_eval < 0 || ch_dbl < 0) return 30;

    args[0].kind = IXOS_SPAWN_ARG_FROZEN;
    args[0].arg0 = expr_aid;
    args[0].offset = expr_off;
    args[0].cls = 0;
    copy_digest(args[0].type_addr, EXPR_TYPE);

    args[1].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    args[1].arg0 = (uint64_t)ch_eval;
    args[1].offset = 0;
    args[1].cls = 0;
    copy_digest(args[1].type_addr, NAT_TYPE);
    if (ixos_spawn_typed(account, EVAL_FROZEN_ADDR, args, 2) < 0) return 31;

    args[1].arg0 = (uint64_t)ch_dbl;
    args[1].offset = 0; /* return fresh FROZEN PF_R AST */
    copy_digest(args[1].type_addr, EXPR_TYPE);
    if (ixos_spawn_typed(account, DOUBLE_FROZEN_ADDR, args, 2) < 0) return 32;

    /* Drop our own ref immediately: both concurrent child SIPs hold atomic `.sip` refs! */
    if (ixos_drop_arena(expr_aid) != 0) return 33;

    struct ixos_msg m_eval = {0, 0, 0};
    struct ixos_msg m_dbl  = {0, 0, 0};
    if (ixos_ipc_recv((uint64_t)ch_eval, 4, &m_eval) != 0 || m_eval.kind != IXOS_MSG_INLINE_WORD) {
        return 34;
    }
    if (ixos_ipc_recv((uint64_t)ch_dbl, 4, &m_dbl) != 0 || m_dbl.kind != IXOS_MSG_FROZEN) {
        return 35;
    }

    lb_str(&lb, "3a. ConsMod.evalArith(FROZEN ptr=");
    lb_hex64(&lb, expr_ptr);
    lb_str(&lb, ") = ");
    lb_u64(&lb, m_eval.value);
    lb_str(&lb, " (zero-copy PF_R!)\n");
    lb_flush(&lb);

    /* Evaluate the doubled FROZEN AST produced by `ConsMod.doubleArith`! */
    int64_t ch_eval2 = ixos_open_chan(self_sid, NAT_TYPE, 1);
    if (ch_eval2 < 0) return 36;
    args[0].kind = IXOS_SPAWN_ARG_FROZEN;
    args[0].arg0 = m_dbl.handle;
    args[0].offset = m_dbl.value & 0xFFFFULL;
    args[0].cls = 0;
    copy_digest(args[0].type_addr, EXPR_TYPE);
    args[1].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    args[1].arg0 = (uint64_t)ch_eval2;
    args[1].offset = 0;
    args[1].cls = 0;
    copy_digest(args[1].type_addr, NAT_TYPE);
    if (ixos_spawn_typed(account, EVAL_FROZEN_ADDR, args, 2) < 0) return 37;
    if (ixos_drop_arena(m_dbl.handle) != 0) return 38;

    struct ixos_msg m_eval2 = {0, 0, 0};
    if (ixos_ipc_recv((uint64_t)ch_eval2, 4, &m_eval2) != 0 || m_eval2.kind != IXOS_MSG_INLINE_WORD) {
        return 39;
    }
    lb_str(&lb, "3b. ConsMod.evalArith(doubleArith FROZEN ptr=");
    lb_hex64(&lb, m_dbl.value);
    lb_str(&lb, ") = ");
    lb_u64(&lb, m_eval2.value);
    lb_str(&lb, "\n");
    lb_flush(&lb);

    /* ========================================================================
     * 4. Unique (`!`) OWNED transfer + ZERO-ALLOCATION Perceus FBIP in place!
     * ======================================================================== */
    int64_t ch_own = ixos_open_chan(self_sid, EXPR_TYPE, 1);
    if (ch_own < 0) return 40;
    args[0].kind = IXOS_SPAWN_ARG_WORD;
    args[0].arg0 = 5ULL;
    args[0].offset = 0;
    args[0].cls = 0;
    copy_digest(args[0].type_addr, NAT_TYPE);
    args[1].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    args[1].arg0 = (uint64_t)ch_own;
    args[1].offset = 1; /* 1 = return OWNED unique slab (`rc = 0`)! */
    args[1].cls = 0;
    copy_digest(args[1].type_addr, EXPR_TYPE);
    if (ixos_spawn_typed(account, BUILD_EXPR_ADDR, args, 2) < 0) return 41;

    struct ixos_msg m_own = {0, 0, 0};
    if (ixos_ipc_recv((uint64_t)ch_own, 4, &m_own) != 0 || m_own.kind != IXOS_MSG_OWNED) {
        return 42;
    }
    uint64_t own_ptr  = m_own.value;
    uint64_t own_slab = own_ptr & ~0xFFFFULL;
    uint64_t own_off  = own_ptr & 0xFFFFULL;
    uint64_t bump_before = *(const uint64_t *)(uintptr_t)(own_slab + 24ULL); /* ctx - 40 = bump */

    /* Transfer exclusive slab ownership directly to `ConsMod.doubleArith` for FBIP! */
    int64_t ch_fbip = ixos_open_chan(self_sid, EXPR_TYPE, 1);
    if (ch_fbip < 0) return 43;
    args[0].kind = IXOS_SPAWN_ARG_OWNED;
    args[0].arg0 = own_slab;
    args[0].offset = own_off;
    args[0].cls = 4;
    copy_digest(args[0].type_addr, EXPR_TYPE);
    args[1].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    args[1].arg0 = (uint64_t)ch_fbip;
    args[1].offset = 1; /* return OWNED mutated slab */
    args[1].cls = 0;
    copy_digest(args[1].type_addr, EXPR_TYPE);
    if (ixos_spawn_typed(account, DOUBLE_OWNED_ADDR, args, 2) < 0) return 44;

    struct ixos_msg m_fbip = {0, 0, 0};
    if (ixos_ipc_recv((uint64_t)ch_fbip, 4, &m_fbip) != 0 || m_fbip.kind != IXOS_MSG_OWNED) {
        return 45;
    }
    uint64_t fbip_ptr  = m_fbip.value;
    uint64_t fbip_slab = fbip_ptr & ~0xFFFFULL;
    uint64_t fbip_off  = fbip_ptr & 0xFFFFULL;
    uint64_t bump_after = *(const uint64_t *)(uintptr_t)(fbip_slab + 24ULL);

    lb_str(&lb, "4a. ConsMod.doubleArith(OWNED in=");
    lb_hex64(&lb, own_ptr);
    lb_str(&lb, ") -> out=");
    lb_hex64(&lb, fbip_ptr);
    lb_str(&lb, " bump_delta=");
    lb_u64(&lb, (bump_after >= bump_before) ? (bump_after - bump_before) : 999999ULL);
    lb_str(&lb, "B (");
    lb_str(&lb, (fbip_ptr == own_ptr && bump_after == bump_before) ? "FBIP IN-PLACE!" : "ALLOCATED");
    lb_str(&lb, ")\n");
    lb_flush(&lb);

    /* Pass the exact in-place-mutated OWNED slab directly to `ConsMod.evalArith`! */
    int64_t ch_eval3 = ixos_open_chan(self_sid, NAT_TYPE, 1);
    if (ch_eval3 < 0) return 46;
    args[0].kind = IXOS_SPAWN_ARG_OWNED;
    args[0].arg0 = fbip_slab;
    args[0].offset = fbip_off;
    args[0].cls = 4;
    copy_digest(args[0].type_addr, EXPR_TYPE);
    args[1].kind = IXOS_SPAWN_ARG_CHAN_SEND;
    args[1].arg0 = (uint64_t)ch_eval3;
    args[1].offset = 0;
    args[1].cls = 0;
    copy_digest(args[1].type_addr, NAT_TYPE);
    if (ixos_spawn_typed(account, EVAL_OWNED_ADDR, args, 2) < 0) return 47;

    struct ixos_msg m_eval3 = {0, 0, 0};
    if (ixos_ipc_recv((uint64_t)ch_eval3, 4, &m_eval3) != 0 || m_eval3.kind != IXOS_MSG_INLINE_WORD) {
        return 48;
    }

    lb_str(&lb, "4b. ConsMod.evalArith(OWNED FBIP ptr=");
    lb_hex64(&lb, fbip_ptr);
    lb_str(&lb, ") = ");
    lb_u64(&lb, m_eval3.value);
    lb_str(&lb, "\n");
    lb_flush(&lb);

    if (m_eval.value != 89ULL || m_eval2.value != 2954ULL || m_eval3.value != 2954ULL) return 50;
    if (fbip_ptr != own_ptr || bump_after != bump_before) return 51;
    return 0;
}

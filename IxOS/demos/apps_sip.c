/*
 * Sample applications for the IxOS Shell + Catalog demo (`apps_sip.c`).
 *
 * Exports 4 independent entrypoints inside one `.ixsip` binary (shared RX `.text`):
 *   - `fib(region, n)`           : computes Fibonacci(n) natively
 *   - `primes(region, limit)`    : counts primes <= limit, yielding cooperatively
 *   - `countdown(region, id, n)` : cooperative multi-core countdown
 *   - `sleeper(region, tag)`     : allocates 1 slab and yields until killed via `kill <sid>`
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

uint64_t fib(void *region_base, uint64_t n) {
    (void)region_base;
    if (n > 92) n = 92;
    uint64_t a = 0, b = 1;
    for (uint64_t i = 0; i < n; i++) {
        uint64_t next = a + b;
        a = b;
        b = next;
        if ((i & 31ULL) == 31ULL) ixos_yield();
    }
    struct line_buf lb;
    lb.len = 0;
    lb_str(&lb, "fib(");
    lb_u64(&lb, n);
    lb_str(&lb, ") = ");
    lb_u64(&lb, a);
    lb_str(&lb, "\n");
    lb_flush(&lb);
    return 0;
}

uint64_t primes(void *region_base, uint64_t limit) {
    (void)region_base;
    if (limit == 0) limit = 1000;
    if (limit > 50000) limit = 50000;
    uint64_t count = 0;
    for (uint64_t n = 2; n <= limit; n++) {
        uint64_t is_p = 1;
        for (uint64_t d = 2; d * d <= n; d++) {
            if ((n % d) == 0) {
                is_p = 0;
                break;
            }
        }
        if (is_p) count++;
        if ((n % 500ULL) == 0ULL) ixos_yield();
    }
    struct line_buf lb;
    lb.len = 0;
    lb_str(&lb, "primes(<= ");
    lb_u64(&lb, limit);
    lb_str(&lb, ") = ");
    lb_u64(&lb, count);
    lb_str(&lb, "\n");
    lb_flush(&lb);
    return 0;
}

uint64_t countdown(void *region_base, uint64_t id, uint64_t ticks) {
    (void)region_base;
    if (ticks == 0) ticks = 3;
    if (ticks > 20) ticks = 20;
    struct line_buf lb;
    lb.len = 0;
    for (uint64_t t = ticks; t > 0; t--) {
        volatile uint64_t spin = 0;
        for (uint64_t k = 0; k < 400000; k++) spin += k;
        lb_str(&lb, "countdown #");
        lb_u64(&lb, id);
        lb_str(&lb, ": ");
        lb_u64(&lb, t);
        lb_str(&lb, "...\n");
        lb_flush(&lb);
        ixos_yield();
    }
    lb_str(&lb, "countdown #");
    lb_u64(&lb, id);
    lb_str(&lb, ": liftoff!\n");
    lb_flush(&lb);
    return 0;
}

uint64_t sleeper(void *region_base, uint64_t tag) {
    (void)region_base;
    void *slab = ixos_slab_alloc(4);
    struct line_buf lb;
    lb.len = 0;
    lb_str(&lb, "sleeper #");
    lb_u64(&lb, tag);
    lb_str(&lb, ": holding 1 extra slab (");
    lb_u64(&lb, slab != 0 ? 1 : 0);
    lb_str(&lb, "), yielding until killed...\n");
    lb_flush(&lb);
    for (uint64_t i = 0; i < 10000000; i++) {
        volatile uint64_t x = 0;
        for (uint64_t k = 0; k < 500000; k++) x += k;
        ixos_yield();
    }
    if (slab) (void)ixos_slab_free(slab);
    return 0;
}

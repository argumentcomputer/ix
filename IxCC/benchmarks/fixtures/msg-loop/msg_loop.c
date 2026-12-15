#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    uint32_t seq;
    uint32_t tag;
    uint32_t flags;
} Header;

typedef struct {
    int is_ctrl;
    Header *hdr;
    uint32_t v0;
    uint32_t v1;
} Msg;

typedef struct {
    uint32_t acc0;
    uint32_t acc1;
    uint64_t count;
    uint32_t last_seq;
    uint32_t ring[8];
} State;

__attribute__((noinline))
static Msg *mk_msg(uint64_t i, uint32_t seed) {
    uint32_t seq = (uint32_t)i;
    uint32_t tag = (seq * 2654435761u) ^ seed;
    uint32_t flags = (tag >> 16) & 0xffu;
    Header *hdr = (Header *)malloc(sizeof(Header));
    Msg *m = (Msg *)malloc(sizeof(Msg));
    hdr->seq = seq;
    hdr->tag = tag;
    hdr->flags = flags;
    m->hdr = hdr;
    if ((tag & 3u) == 0u) {
        m->is_ctrl = 1;
        m->v0 = (tag >> 8) ^ (seq * 17u);
        m->v1 = 0;
    } else {
        m->is_ctrl = 0;
        m->v0 = tag + seq;
        m->v1 = (tag ^ 0x9e3779b9u) + (seed << 3);
    }
    return m;
}

__attribute__((noinline))
static void step_state(State *s, Msg *m) {
    Header *hdr = m->hdr;
    if (!m->is_ctrl) {
        size_t idx = (size_t)hdr->seq % 8u;
        uint32_t prev = s->ring[idx];
        uint32_t mixed = (prev ^ m->v0) + (m->v1 * 33u) + hdr->flags;
        s->ring[idx] = mixed;
        s->acc0 += mixed;
        s->acc1 = (s->acc1 ^ (mixed >> 7)) + hdr->tag;
        s->count += 1;
        s->last_seq = hdr->seq;
    } else {
        size_t idx = ((size_t)hdr->seq + (size_t)m->v0) % 8u;
        uint32_t prev = s->ring[idx];
        uint32_t mixed = (prev * 131u) ^ m->v0 ^ hdr->tag;
        s->ring[idx] = mixed;
        s->acc0 ^= mixed;
        s->acc1 = s->acc1 + (mixed & 0xffffu) + hdr->flags;
        s->count += 1;
        s->last_seq = hdr->seq;
    }
    free(hdr);
    free(m);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: msg-loop N\n");
        return 1;
    }
    uint64_t n = strtoull(argv[1], NULL, 10);
    State st = {
        0x12345678u, 0x9abcdef0u, 0, 0,
        {3u, 20u, 37u, 54u, 71u, 88u, 105u, 122u}
    };
    for (uint64_t i = 0; i < n; i++) {
        Msg *m = mk_msg(i, st.acc0);
        step_state(&st, m);
    }
    uint64_t h = ((uint64_t)st.acc0 + (uint64_t)st.acc1 + st.count + (uint64_t)st.last_seq) % 1000000007ULL;
    for (int i = 0; i < 8; i++) {
        h = (h * 131ULL + st.ring[i]) % 1000000007ULL;
    }
    printf("%llu\n", (unsigned long long)h);
    return 0;
}

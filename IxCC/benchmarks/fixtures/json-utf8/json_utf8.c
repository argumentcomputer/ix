#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} Buf;

static void buf_reserve(Buf *b, size_t extra) {
    if (b->len + extra > b->cap) {
        size_t ncap = b->cap ? b->cap * 2 : 1024;
        while (ncap < b->len + extra) ncap *= 2;
        b->data = (uint8_t *)realloc(b->data, ncap);
        b->cap = ncap;
    }
}

static inline void buf_push(Buf *b, uint8_t c) {
    if (b->len == b->cap) buf_reserve(b, 1);
    b->data[b->len++] = c;
}

static inline void buf_push_bytes(Buf *b, const uint8_t *s, size_t n) {
    buf_reserve(b, n);
    memcpy(b->data + b->len, s, n);
    b->len += n;
}

static void buf_push_dec(Buf *b, uint64_t v) {
    uint8_t tmp[24];
    int k = 0;
    do {
        tmp[k++] = (uint8_t)('0' + (v % 10));
        v /= 10;
    } while (v > 0);
    buf_reserve(b, (size_t)k);
    while (k > 0) b->data[b->len++] = tmp[--k];
}

static Buf mk_json_buf(size_t n) {
    Buf b;
    b.cap = n * 112 + 8;
    b.len = 0;
    b.data = (uint8_t *)malloc(b.cap);
    static const uint8_t frag_id[] = "{\"id\":";
    static const uint8_t frag_ok_t[] = ",\"ok\":true";
    static const uint8_t frag_ok_f[] = ",\"ok\":false";
    static const uint8_t frag_tag[] = ",\"tag\":\"k";
    static const uint8_t frag_utf8[] = {95, 0xc3, 0xa9, 0xe2, 0x82, 0xac};
    static const uint8_t frag_vals[] = "\",\"vals\":[";
    static const uint8_t frag_meta[] = "],\"meta\":{\"k\":";
    static const uint8_t frag_end[] = ",\"z\":null}}\n";

    buf_push(&b, '[');
    for (size_t i = 0; i < n; i++) {
        if (i > 0) buf_push(&b, ',');
        buf_push_bytes(&b, frag_id, sizeof(frag_id) - 1);
        buf_push_dec(&b, i + 1000);
        if ((i % 2) == 0) buf_push_bytes(&b, frag_ok_t, sizeof(frag_ok_t) - 1);
        else buf_push_bytes(&b, frag_ok_f, sizeof(frag_ok_f) - 1);
        buf_push_bytes(&b, frag_tag, sizeof(frag_tag) - 1);
        buf_push_dec(&b, i % 997);
        buf_push_bytes(&b, frag_utf8, sizeof(frag_utf8));
        if ((i % 3) == 0) { buf_push(&b, '\\'); buf_push(&b, '"'); }
        buf_push_bytes(&b, frag_vals, sizeof(frag_vals) - 1);
        buf_push_dec(&b, (i * 17 + 3) % 10000);
        buf_push(&b, ',');
        buf_push_dec(&b, (i * 31 + 7) % 10000);
        buf_push(&b, ',');
        buf_push_dec(&b, (i * 53 + 11) % 10000);
        buf_push_bytes(&b, frag_meta, sizeof(frag_meta) - 1);
        buf_push_dec(&b, (i * 7 + 1) % 500);
        buf_push_bytes(&b, frag_end, sizeof(frag_end) - 1);
    }
    buf_push(&b, ']');
    buf_push(&b, '\n');
    return b;
}

static inline int is_cont(uint8_t b) { return (b & 0xc0u) == 0x80u; }

static void scan_utf8(const uint8_t *buf, size_t sz, uint64_t *valid, uint64_t *lines, uint64_t *cps) {
    size_t i = 0;
    uint64_t ln = 0, cp = 0;
    while (i < sz) {
        uint8_t b0 = buf[i];
        if (b0 < 0x80u) {
            if (b0 == 10) ln++;
            i += 1;
            cp++;
        } else if (b0 >= 0xc2u && b0 <= 0xdfu) {
            if (i + 1 < sz && is_cont(buf[i + 1])) { i += 2; cp++; }
            else { *valid = 0; *lines = ln; *cps = cp; return; }
        } else if (b0 >= 0xe0u && b0 <= 0xefu) {
            if (i + 2 < sz) {
                uint8_t b1 = buf[i + 1], b2 = buf[i + 2];
                int ok1 = (b0 == 0xe0u) ? (b1 >= 0xa0u && b1 <= 0xbfu)
                        : (b0 == 0xedu) ? (b1 >= 0x80u && b1 <= 0x9fu)
                        : is_cont(b1);
                if (ok1 && is_cont(b2)) { i += 3; cp++; }
                else { *valid = 0; *lines = ln; *cps = cp; return; }
            } else { *valid = 0; *lines = ln; *cps = cp; return; }
        } else if (b0 >= 0xf0u && b0 <= 0xf4u) {
            if (i + 3 < sz) {
                uint8_t b1 = buf[i + 1], b2 = buf[i + 2], b3 = buf[i + 3];
                int ok1 = (b0 == 0xf0u) ? (b1 >= 0x90u && b1 <= 0xbfu)
                        : (b0 == 0xf4u) ? (b1 >= 0x80u && b1 <= 0x8fu)
                        : is_cont(b1);
                if (ok1 && is_cont(b2) && is_cont(b3)) { i += 4; cp++; }
                else { *valid = 0; *lines = ln; *cps = cp; return; }
            } else { *valid = 0; *lines = ln; *cps = cp; return; }
        } else {
            *valid = 0; *lines = ln; *cps = cp; return;
        }
    }
    *valid = 1; *lines = ln; *cps = cp;
}

typedef struct {
    size_t pos;
    uint64_t hash;
} ParseRes;

static inline size_t skip_ws(const uint8_t *buf, size_t sz, size_t pos) {
    while (pos < sz) {
        uint8_t b = buf[pos];
        if (b == 32 || b == 10 || b == 13 || b == 9) pos++;
        else break;
    }
    return pos;
}

static ParseRes parse_string(const uint8_t *buf, size_t sz, size_t pos) {
    uint64_t h = 13;
    while (pos < sz) {
        uint8_t b = buf[pos];
        if (b == '"') return (ParseRes){pos + 1, h};
        if (b == '\\') {
            if (pos + 1 < sz) {
                h = (h * 31ULL + buf[pos + 1] + 1ULL) % 1000000007ULL;
                pos += 2;
            } else return (ParseRes){sz, h};
        } else {
            h = (h * 31ULL + b) % 1000000007ULL;
            pos++;
        }
    }
    return (ParseRes){pos, h};
}

static ParseRes parse_num(const uint8_t *buf, size_t sz, size_t pos) {
    uint64_t acc = 0;
    while (pos < sz) {
        uint8_t b = buf[pos];
        if (b >= '0' && b <= '9') {
            acc = (acc * 10ULL + (uint64_t)(b - '0')) % 1000000007ULL;
            pos++;
        } else break;
    }
    return (ParseRes){pos, acc};
}

static ParseRes parse_value(const uint8_t *buf, size_t sz, size_t pos) {
    size_t p = skip_ws(buf, sz, pos);
    if (p >= sz) return (ParseRes){p, 999998};
    uint8_t b = buf[p];
    if (b == '{') {
        p = skip_ws(buf, sz, p + 1);
        uint64_t acc = 7;
        if (p < sz && buf[p] == '}') return (ParseRes){p + 1, acc};
        for (;;) {
            p = skip_ws(buf, sz, p);
            if (p >= sz || buf[p] != '"') return (ParseRes){p, 999996};
            ParseRes kr = parse_string(buf, sz, p + 1);
            p = skip_ws(buf, sz, kr.pos);
            if (p >= sz || buf[p] != ':') return (ParseRes){p, 999995};
            ParseRes vr = parse_value(buf, sz, p + 1);
            acc = (acc * 131ULL + kr.hash * 7ULL + vr.hash + 3ULL) % 1000000007ULL;
            p = skip_ws(buf, sz, vr.pos);
            if (p < sz && buf[p] == ',') { p++; continue; }
            if (p < sz && buf[p] == '}') return (ParseRes){p + 1, acc};
            return (ParseRes){p, 999994};
        }
    } else if (b == '[') {
        p = skip_ws(buf, sz, p + 1);
        uint64_t acc = 11;
        if (p < sz && buf[p] == ']') return (ParseRes){p + 1, acc};
        for (;;) {
            ParseRes vr = parse_value(buf, sz, p);
            acc = (acc * 131ULL + vr.hash + 5ULL) % 1000000007ULL;
            p = skip_ws(buf, sz, vr.pos);
            if (p < sz && buf[p] == ',') { p++; continue; }
            if (p < sz && buf[p] == ']') return (ParseRes){p + 1, acc};
            return (ParseRes){p, 999993};
        }
    } else if (b == '"') {
        return parse_string(buf, sz, p + 1);
    } else if (b == 't') {
        return (ParseRes){p + 4, 17};
    } else if (b == 'f') {
        return (ParseRes){p + 5, 19};
    } else if (b == 'n') {
        return (ParseRes){p + 4, 23};
    } else if (b >= '0' && b <= '9') {
        return parse_num(buf, sz, p);
    } else {
        return (ParseRes){p + 1, 999997};
    }
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: json-utf8 N\n"); return 1; }
    size_t n = (size_t)strtoull(argv[1], NULL, 10);
    Buf buf = mk_json_buf(n);
    uint64_t valid = 0, lines = 0, cps = 0;
    scan_utf8(buf.data, buf.len, &valid, &lines, &cps);
    ParseRes res = parse_value(buf.data, buf.len, 0);
    uint64_t end_ok = (res.pos + 1 >= buf.len) ? 1ULL : 0ULL;
    uint64_t combined = (lines + cps + res.hash) % 1000000007ULL;
    uint64_t ans = (valid * 2ULL + end_ok) * 1000000007ULL + combined;
    free(buf.data);
    printf("%llu\n", (unsigned long long)ans);
    return 0;
}

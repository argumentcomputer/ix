use std::env;
use std::process;

fn push_dec(buf: &mut Vec<u8>, mut v: usize) {
    let mut tmp = [0u8; 24];
    let mut k = 0usize;
    loop {
        tmp[k] = b'0' + (v % 10) as u8;
        k += 1;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    while k > 0 {
        k -= 1;
        buf.push(tmp[k]);
    }
}

fn mk_json_buf(n: usize) -> Vec<u8> {
    let mut buf = Vec::with_capacity(n * 112 + 8);
    buf.push(b'[');
    for i in 0..n {
        if i > 0 {
            buf.push(b',');
        }
        buf.extend_from_slice(b"{\"id\":");
        push_dec(&mut buf, i + 1000);
        if i % 2 == 0 {
            buf.extend_from_slice(b",\"ok\":true");
        } else {
            buf.extend_from_slice(b",\"ok\":false");
        }
        buf.extend_from_slice(b",\"tag\":\"k");
        push_dec(&mut buf, i % 997);
        buf.extend_from_slice(&[95, 0xc3, 0xa9, 0xe2, 0x82, 0xac]);
        if i % 3 == 0 {
            buf.push(b'\\');
            buf.push(b'"');
        }
        buf.extend_from_slice(b"\",\"vals\":[");
        push_dec(&mut buf, (i * 17 + 3) % 10000);
        buf.push(b',');
        push_dec(&mut buf, (i * 31 + 7) % 10000);
        buf.push(b',');
        push_dec(&mut buf, (i * 53 + 11) % 10000);
        buf.extend_from_slice(b"],\"meta\":{\"k\":");
        push_dec(&mut buf, (i * 7 + 1) % 500);
        buf.extend_from_slice(b",\"z\":null}}\n");
    }
    buf.push(b']');
    buf.push(b'\n');
    buf
}

#[inline(always)]
fn is_cont(b: u8) -> bool {
    (b & 0xc0) == 0x80
}

fn scan_utf8(buf: &[u8]) -> (u64, u64, u64) {
    let sz = buf.len();
    let mut i = 0usize;
    let mut lines = 0u64;
    let mut cps = 0u64;
    while i < sz {
        let b0 = buf[i];
        if b0 < 0x80 {
            if b0 == 10 {
                lines += 1;
            }
            i += 1;
            cps += 1;
        } else if (0xc2..=0xdf).contains(&b0) {
            if i + 1 < sz && is_cont(buf[i + 1]) {
                i += 2;
                cps += 1;
            } else {
                return (0, lines, cps);
            }
        } else if (0xe0..=0xef).contains(&b0) {
            if i + 2 < sz {
                let b1 = buf[i + 1];
                let b2 = buf[i + 2];
                let ok1 = if b0 == 0xe0 {
                    (0xa0..=0xbf).contains(&b1)
                } else if b0 == 0xed {
                    (0x80..=0x9f).contains(&b1)
                } else {
                    is_cont(b1)
                };
                if ok1 && is_cont(b2) {
                    i += 3;
                    cps += 1;
                } else {
                    return (0, lines, cps);
                }
            } else {
                return (0, lines, cps);
            }
        } else if (0xf0..=0xf4).contains(&b0) {
            if i + 3 < sz {
                let b1 = buf[i + 1];
                let b2 = buf[i + 2];
                let b3 = buf[i + 3];
                let ok1 = if b0 == 0xf0 {
                    (0x90..=0xbf).contains(&b1)
                } else if b0 == 0xf4 {
                    (0x80..=0x8f).contains(&b1)
                } else {
                    is_cont(b1)
                };
                if ok1 && is_cont(b2) && is_cont(b3) {
                    i += 4;
                    cps += 1;
                } else {
                    return (0, lines, cps);
                }
            } else {
                return (0, lines, cps);
            }
        } else {
            return (0, lines, cps);
        }
    }
    (1, lines, cps)
}

#[inline(always)]
fn skip_ws(buf: &[u8], mut pos: usize) -> usize {
    let sz = buf.len();
    while pos < sz {
        let b = buf[pos];
        if b == 32 || b == 10 || b == 13 || b == 9 {
            pos += 1;
        } else {
            break;
        }
    }
    pos
}

fn parse_string(buf: &[u8], mut pos: usize) -> (usize, u64) {
    let sz = buf.len();
    let mut h = 13u64;
    while pos < sz {
        let b = buf[pos];
        if b == b'"' {
            return (pos + 1, h);
        } else if b == b'\\' {
            if pos + 1 < sz {
                h = (h * 31 + buf[pos + 1] as u64 + 1) % 1000000007;
                pos += 2;
            } else {
                return (sz, h);
            }
        } else {
            h = (h * 31 + b as u64) % 1000000007;
            pos += 1;
        }
    }
    (pos, h)
}

fn parse_num(buf: &[u8], mut pos: usize) -> (usize, u64) {
    let sz = buf.len();
    let mut acc = 0u64;
    while pos < sz {
        let b = buf[pos];
        if (b'0'..=b'9').contains(&b) {
            acc = (acc * 10 + (b - b'0') as u64) % 1000000007;
            pos += 1;
        } else {
            break;
        }
    }
    (pos, acc)
}

fn parse_value(buf: &[u8], pos: usize) -> (usize, u64) {
    let sz = buf.len();
    let mut p = skip_ws(buf, pos);
    if p >= sz {
        return (p, 999998);
    }
    match buf[p] {
        b'{' => {
            p = skip_ws(buf, p + 1);
            let mut acc = 7u64;
            if p < sz && buf[p] == b'}' {
                return (p + 1, acc);
            }
            loop {
                p = skip_ws(buf, p);
                if p >= sz || buf[p] != b'"' {
                    return (p, 999996);
                }
                let (p1, kh) = parse_string(buf, p + 1);
                p = skip_ws(buf, p1);
                if p >= sz || buf[p] != b':' {
                    return (p, 999995);
                }
                let (p2, vh) = parse_value(buf, p + 1);
                acc = (acc * 131 + kh * 7 + vh + 3) % 1000000007;
                p = skip_ws(buf, p2);
                if p < sz && buf[p] == b',' {
                    p += 1;
                } else if p < sz && buf[p] == b'}' {
                    return (p + 1, acc);
                } else {
                    return (p, 999994);
                }
            }
        }
        b'[' => {
            p = skip_ws(buf, p + 1);
            let mut acc = 11u64;
            if p < sz && buf[p] == b']' {
                return (p + 1, acc);
            }
            loop {
                let (p1, vh) = parse_value(buf, p);
                acc = (acc * 131 + vh + 5) % 1000000007;
                p = skip_ws(buf, p1);
                if p < sz && buf[p] == b',' {
                    p += 1;
                } else if p < sz && buf[p] == b']' {
                    return (p + 1, acc);
                } else {
                    return (p, 999993);
                }
            }
        }
        b'"' => parse_string(buf, p + 1),
        b't' => (p + 4, 17),
        b'f' => (p + 5, 19),
        b'n' => (p + 4, 23),
        b'0'..=b'9' => parse_num(buf, p),
        _ => (p + 1, 999997),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: json-utf8 N");
        process::exit(1);
    }
    let n: usize = args[1].parse().unwrap_or_else(|_| process::exit(1));
    let buf = mk_json_buf(n);
    let (valid, lines, cps) = scan_utf8(&buf);
    let (end_pos, jh) = parse_value(&buf, 0);
    let end_ok = if end_pos + 1 >= buf.len() { 1u64 } else { 0u64 };
    let combined = (lines + cps + jh) % 1000000007;
    let ans = (valid * 2 + end_ok) * 1000000007 + combined;
    println!("{}", ans);
}

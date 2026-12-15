use std::env;
use std::process;

struct Header {
    seq: u32,
    tag: u32,
    flags: u32,
}

enum Msg {
    Data { hdr: Box<Header>, v0: u32, v1: u32 },
    Ctrl { hdr: Box<Header>, code: u32 },
}

struct State {
    acc0: u32,
    acc1: u32,
    count: u64,
    last_seq: u32,
    ring: [u32; 8],
}

#[inline(never)]
fn mk_msg(i: u64, seed: u32) -> Box<Msg> {
    let seq = i as u32;
    let tag = seq.wrapping_mul(2654435761) ^ seed;
    let flags = (tag >> 16) & 0xff;
    let hdr = Box::new(Header { seq, tag, flags });
    if (tag & 3) == 0 {
        Box::new(Msg::Ctrl {
            hdr,
            code: (tag >> 8) ^ seq.wrapping_mul(17),
        })
    } else {
        Box::new(Msg::Data {
            hdr,
            v0: tag.wrapping_add(seq),
            v1: (tag ^ 0x9e3779b9).wrapping_add(seed << 3),
        })
    }
}

#[inline(never)]
fn step(mut s: State, m: Box<Msg>) -> State {
    match *m {
        Msg::Data { hdr, v0, v1 } => {
            let idx = (hdr.seq as usize) % 8;
            let prev = s.ring[idx];
            let mixed = (prev ^ v0).wrapping_add(v1.wrapping_mul(33)).wrapping_add(hdr.flags);
            s.ring[idx] = mixed;
            s.acc0 = s.acc0.wrapping_add(mixed);
            s.acc1 = (s.acc1 ^ (mixed >> 7)).wrapping_add(hdr.tag);
            s.count += 1;
            s.last_seq = hdr.seq;
            s
        }
        Msg::Ctrl { hdr, code } => {
            let idx = ((hdr.seq as usize) + (code as usize)) % 8;
            let prev = s.ring[idx];
            let mixed = prev.wrapping_mul(131) ^ code ^ hdr.tag;
            s.ring[idx] = mixed;
            s.acc0 ^= mixed;
            s.acc1 = s.acc1.wrapping_add(mixed & 0xffff).wrapping_add(hdr.flags);
            s.count += 1;
            s.last_seq = hdr.seq;
            s
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: msg-loop N");
        process::exit(1);
    }
    let n: u64 = args[1].parse().unwrap_or_else(|_| process::exit(1));
    let mut st = State {
        acc0: 0x12345678,
        acc1: 0x9abcdef0,
        count: 0,
        last_seq: 0,
        ring: [3, 20, 37, 54, 71, 88, 105, 122],
    };
    for i in 0..n {
        let msg = mk_msg(i, st.acc0);
        st = step(st, msg);
    }
    let mut h: u64 = (st.acc0 as u64 + st.acc1 as u64 + st.count + st.last_seq as u64) % 1000000007;
    for &v in &st.ring {
        h = (h * 131 + v as u64) % 1000000007;
    }
    println!("{}", h);
}

use std::env;
use std::process;
use std::thread;

const IV: [u32; 8] = [
    0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A,
    0x510E_527F, 0x9B05_688C, 0x1F83_D9AB, 0x5BE0_CD19,
];

const MSG_SCHED: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];

#[inline]
fn g(st: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    st[a] = st[a].wrapping_add(st[b]).wrapping_add(mx);
    st[d] = (st[d] ^ st[a]).rotate_right(16);
    st[c] = st[c].wrapping_add(st[d]);
    st[b] = (st[b] ^ st[c]).rotate_right(12);
    st[a] = st[a].wrapping_add(st[b]).wrapping_add(my);
    st[d] = (st[d] ^ st[a]).rotate_right(8);
    st[c] = st[c].wrapping_add(st[d]);
    st[b] = (st[b] ^ st[c]).rotate_right(7);
}

#[inline(always)]
fn round(st: &mut [u32; 16], msg: &[u32; 16], s: &[usize; 16]) {
    g(st, 0, 4, 8, 12, msg[s[0]], msg[s[1]]);
    g(st, 1, 5, 9, 13, msg[s[2]], msg[s[3]]);
    g(st, 2, 6, 10, 14, msg[s[4]], msg[s[5]]);
    g(st, 3, 7, 11, 15, msg[s[6]], msg[s[7]]);
    g(st, 0, 5, 10, 15, msg[s[8]], msg[s[9]]);
    g(st, 1, 6, 11, 12, msg[s[10]], msg[s[11]]);
    g(st, 2, 7, 8, 13, msg[s[12]], msg[s[13]]);
    g(st, 3, 4, 9, 14, msg[s[14]], msg[s[15]]);
}

fn compress(
    cv: &[u32; 8],
    msg: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 8] {
    let mut st = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV[0], IV[1], IV[2], IV[3],
        counter as u32, (counter >> 32) as u32, block_len, flags,
    ];
    round(&mut st, msg, &MSG_SCHED[0]);
    round(&mut st, msg, &MSG_SCHED[1]);
    round(&mut st, msg, &MSG_SCHED[2]);
    round(&mut st, msg, &MSG_SCHED[3]);
    round(&mut st, msg, &MSG_SCHED[4]);
    round(&mut st, msg, &MSG_SCHED[5]);
    round(&mut st, msg, &MSG_SCHED[6]);
    [
        st[0] ^ st[8],  st[1] ^ st[9],  st[2] ^ st[10], st[3] ^ st[11],
        st[4] ^ st[12], st[5] ^ st[13], st[6] ^ st[14], st[7] ^ st[15],
    ]
}

#[inline]
fn block_words(buf: &[u8]) -> [u32; 16] {
    let mut out = [0u32; 16];
    if buf.len() == 64 {
        for (dst, chunk) in out.iter_mut().zip(buf.chunks_exact(4)) {
            *dst = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        }
    } else {
        let mut tmp = [0u8; 64];
        tmp[..buf.len()].copy_from_slice(buf);
        for (dst, chunk) in out.iter_mut().zip(tmp.chunks_exact(4)) {
            *dst = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        }
    }
    out
}

struct Output {
    cv: [u32; 8],
    block: [u32; 16],
    block_len: u32,
    counter: u64,
    flags: u32,
}

impl Output {
    #[inline]
    fn chaining_value(&self) -> [u32; 8] {
        compress(&self.cv, &self.block, self.counter, self.block_len, self.flags)
    }
}

fn chunk_output(buf: &[u8], counter: u64) -> Output {
    let mut cv = IV;
    let mut is_start = true;
    let mut off = 0;
    while buf.len() - off > 64 {
        let words = block_words(&buf[off..off + 64]);
        cv = compress(&cv, &words, counter, 64, if is_start { 1 } else { 0 });
        is_start = false;
        off += 64;
    }
    let rem = &buf[off..];
    Output {
        cv,
        block: block_words(rem),
        block_len: rem.len() as u32,
        counter,
        flags: (if is_start { 1 } else { 0 }) | 2,
    }
}

#[inline]
fn largest_pow2_lt(n: usize) -> usize {
    let mut p = 1;
    while p * 2 < n {
        p *= 2;
    }
    p
}

fn subtree(buf: &[u8], counter: u64) -> Output {
    if buf.len() <= 1024 {
        return chunk_output(buf, counter);
    }
    let split = largest_pow2_lt(buf.len());
    let left = subtree(&buf[..split], counter);
    let right = subtree(&buf[split..], counter + (split / 1024) as u64);
    let lcv = left.chaining_value();
    let rcv = right.chaining_value();
    let mut block = [0u32; 16];
    block[..8].copy_from_slice(&lcv);
    block[8..].copy_from_slice(&rcv);
    Output {
        cv: IV,
        block,
        block_len: 64,
        counter: 0,
        flags: 4,
    }
}

const SUBTREE_BYTES: usize = 65536;
const SUBTREE_CHUNKS: u64 = 64;

fn worker(n_threads: u64, tid: u64, n_subtrees: u64) -> u64 {
    let lo = (n_subtrees * tid) / n_threads;
    let hi = (n_subtrees * (tid + 1)) / n_threads;
    let mut buf = vec![0u8; SUBTREE_BYTES];
    let mut acc: u64 = 0;

    for s in lo..hi {
        let base_byte = s * (SUBTREE_BYTES as u64);
        for j in 0..SUBTREE_BYTES {
            buf[j] = ((base_byte + j as u64) % 251) as u8;
        }
        let out = subtree(&buf, s * SUBTREE_CHUNKS);
        let cv = out.chaining_value();
        let fold = cv[0] ^ cv[1] ^ cv[2] ^ cv[3] ^ cv[4] ^ cv[5] ^ cv[6] ^ cv[7];
        acc += fold as u64;
    }
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: mt-blake3 T SUBTREES_64K");
        process::exit(1);
    }
    let n_threads: u64 = args[1].parse().unwrap_or_else(|_| process::exit(1));
    let arg: u64 = args[2].parse().unwrap_or_else(|_| process::exit(1));
    if n_threads < 1 || n_threads > 256 {
        process::exit(2);
    }

    let total: u64 = thread::scope(|s| {
        let mut handles = Vec::with_capacity((n_threads - 1) as usize);
        for tid in 1..n_threads {
            handles.push(s.spawn(move || worker(n_threads, tid, arg)));
        }
        let mut sum = worker(n_threads, 0, arg);
        for h in handles {
            sum += h.join().unwrap();
        }
        sum
    });
    println!("{}", total);
}

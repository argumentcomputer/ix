use std::env;
use std::process;
use std::thread;

#[inline(always)]
fn qr(st: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    let mut va = st[a];
    let mut vb = st[b];
    let mut vc = st[c];
    let mut vd = st[d];
    va = va.wrapping_add(vb); vd = (vd ^ va).rotate_left(16);
    vc = vc.wrapping_add(vd); vb = (vb ^ vc).rotate_left(12);
    va = va.wrapping_add(vb); vd = (vd ^ va).rotate_left(8);
    vc = vc.wrapping_add(vd); vb = (vb ^ vc).rotate_left(7);
    st[a] = va;
    st[b] = vb;
    st[c] = vc;
    st[d] = vd;
}

fn chacha_block(counter: u32) -> [u32; 16] {
    let init: [u32; 16] = [
        0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
        0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
        0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c,
        counter,    0x00000000, 0x4a000000, 0x00000000,
    ];
    let mut st = init;
    for _ in 0..10 {
        qr(&mut st, 0, 4, 8, 12);
        qr(&mut st, 1, 5, 9, 13);
        qr(&mut st, 2, 6, 10, 14);
        qr(&mut st, 3, 7, 11, 15);
        qr(&mut st, 0, 5, 10, 15);
        qr(&mut st, 1, 6, 11, 12);
        qr(&mut st, 2, 7, 8, 13);
        qr(&mut st, 3, 4, 9, 14);
    }
    for i in 0..16 {
        st[i] = st[i].wrapping_add(init[i]);
    }
    st
}

const CHUNK_BYTES: usize = 65536;
const CHUNK_BLOCKS: usize = 1024;

fn worker(n_threads: u64, tid: u64, n_chunks: u64) -> u64 {
    let lo = (n_chunks * tid) / n_threads;
    let hi = (n_chunks * (tid + 1)) / n_threads;
    let mut buf = vec![0u8; CHUNK_BYTES];
    let mut acc: u64 = 0;

    for c in lo..hi {
        let base_byte = c * (CHUNK_BYTES as u64);
        for j in 0..CHUNK_BYTES {
            buf[j] = (((base_byte + j as u64).wrapping_mul(31).wrapping_add(17)) & 0xff) as u8;
        }
        let base_block = c * (CHUNK_BLOCKS as u64);
        for b in 0..CHUNK_BLOCKS {
            let ks = chacha_block((base_block + b as u64 + 1) as u32);
            let off = b * 64;
            for w in 0..16 {
                let bytes = ks[w].to_le_bytes();
                let base = off + w * 4;
                buf[base]     ^= bytes[0];
                buf[base + 1] ^= bytes[1];
                buf[base + 2] ^= bytes[2];
                buf[base + 3] ^= bytes[3];
            }
        }
        let mut h: u64 = 0;
        for &byte in &buf {
            h = (h * 131 + byte as u64) % 1000000007;
        }
        acc += h;
    }
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: mt-chacha20 T CHUNKS_64K");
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

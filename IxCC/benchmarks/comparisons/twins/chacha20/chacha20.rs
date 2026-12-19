use std::env;
use std::process;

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

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: chacha20 N");
        process::exit(1);
    }
    let n: usize = args[1].parse().unwrap_or_else(|_| process::exit(1));
    let mut buf = Vec::with_capacity(n);
    for i in 0..n {
        buf.push(((i.wrapping_mul(31).wrapping_add(17)) & 0xff) as u8);
    }
    let full_blocks = n / 64;
    for b in 0..full_blocks {
        let ks = chacha_block((b + 1) as u32);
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
    let rem = n % 64;
    if rem > 0 {
        let ks = chacha_block((full_blocks + 1) as u32);
        let off = full_blocks * 64;
        for j in 0..rem {
            let word = ks[j / 4];
            let kb = ((word >> ((j % 4) * 8)) & 0xff) as u8;
            buf[off + j] ^= kb;
        }
    }
    let mut h: u64 = 0;
    for &b in &buf {
        h = (h * 131 + b as u64) % 1000000007;
    }
    println!("{}", h);
}

use std::env;
use std::process;

fn run_kernel_a(passes: usize) -> u64 {
    let len = 131072usize;
    let mut a: Vec<u8> = (0..len).map(|i| ((i * 37 + 11) & 0xff) as u8).collect();
    let mut b: Vec<u8> = (0..len).map(|i| ((i * 73 + 29) & 0xff) as u8).collect();
    for _ in 0..passes {
        for i in 0..len {
            a[i] = (a[i] ^ b[i]).wrapping_add(17);
        }
        std::mem::swap(&mut a, &mut b);
    }
    let mut h = 0u64;
    for &x in &b {
        h = (h * 131 + x as u64) % 1000000007;
    }
    h
}

fn run_kernel_b(passes: usize) -> u64 {
    let len = 65536usize;
    let mut u: Vec<u32> = (0..len)
        .map(|i| (i as u32).wrapping_mul(2654435761).wrapping_add(17))
        .collect();
    let mut v: Vec<u32> = vec![0u32; len];
    for _ in 0..passes {
        v[0] = u[0];
        for i in 1..(len - 1) {
            v[i] = u[i - 1].wrapping_add(u[i] << 1).wrapping_add(u[i + 1]);
        }
        v[len - 1] = u[len - 1];
        std::mem::swap(&mut u, &mut v);
    }
    let mut h = 0u64;
    for &x in &u {
        h = (h * 131 + x as u64) % 1000000007;
    }
    h
}

fn run_kernel_c(gens: usize) -> u64 {
    let w = 128usize;
    let h = 128usize;
    let sz = w * h;
    let mut cur = vec![0u8; sz];
    let mut nxt = vec![0u8; sz];
    for r in 1..(h - 1) {
        for c in 1..(w - 1) {
            if (r * 31 + c * 17 + r * c * 7) % 5 == 0 {
                cur[r * w + c] = 1;
            }
        }
    }
    for _ in 0..gens {
        for r in 1..(h - 1) {
            let rp = (r - 1) * w;
            let rc = r * w;
            let rn = (r + 1) * w;
            for c in 1..(w - 1) {
                let nb = cur[rp + c - 1]
                    + cur[rp + c]
                    + cur[rp + c + 1]
                    + cur[rc + c - 1]
                    + cur[rc + c + 1]
                    + cur[rn + c - 1]
                    + cur[rn + c]
                    + cur[rn + c + 1];
                let cell = cur[rc + c];
                nxt[rc + c] = if nb == 3 || (cell == 1 && nb == 2) { 1 } else { 0 };
            }
        }
        std::mem::swap(&mut cur, &mut nxt);
    }
    let mut hash = 0u64;
    for &x in &cur {
        hash = (hash * 131 + x as u64) % 1000000007;
    }
    hash
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: vec-stencil N");
        process::exit(1);
    }
    let n: usize = args[1].parse().unwrap_or_else(|_| process::exit(1));
    let ha = run_kernel_a(n / 5);
    let hb = run_kernel_b(n / 10);
    let hc = run_kernel_c(n / 4);
    let ans = (ha * 1000003 + hb * 131 + hc) % 1000000007;
    println!("{}", ans);
}

use std::env;
use std::process;

#[inline(always)]
fn uf_find(parent: &mut [u32], mut x: u32) -> u32 {
    while parent[x as usize] != x {
        let px = parent[x as usize];
        let gp = parent[px as usize];
        parent[x as usize] = gp;
        x = gp;
    }
    x
}

#[inline(always)]
fn uf_union(parent: &mut [u32], rank: &mut [u32], a: u32, b: u32) {
    let ra = uf_find(parent, a);
    let rb = uf_find(parent, b);
    if ra == rb {
        return;
    }
    let rka = rank[ra as usize];
    let rkb = rank[rb as usize];
    if rka < rkb {
        parent[ra as usize] = rb;
    } else if rka > rkb {
        parent[rb as usize] = ra;
    } else {
        parent[rb as usize] = ra;
        rank[ra as usize] = rka + 1;
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: unionfind N");
        process::exit(1);
    }
    let n: usize = args[1].parse().unwrap_or_else(|_| process::exit(1));
    if n == 0 {
        println!("0");
        return;
    }
    let mut parent: Vec<u32> = (0..n as u32).collect();
    let mut rank: Vec<u32> = vec![0u32; n];
    let mut seed: u32 = 0x12345678;
    for _ in 0..(n * 2) {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let a = (seed as usize % n) as u32;
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let b = (seed as usize % n) as u32;
        uf_union(&mut parent, &mut rank, a, b);
    }
    let mut comps = 0u64;
    let mut h = 0u64;
    for i in 0..n {
        let root = uf_find(&mut parent, i as u32);
        if root as usize == i {
            comps += 1;
        }
        h = (h * 131 + root as u64) % 1000000007;
    }
    println!("{}", comps * 1000000007 + h);
}

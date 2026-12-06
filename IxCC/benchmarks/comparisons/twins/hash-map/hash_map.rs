use std::env;
use std::process;

#[inline(always)]
fn hash32(k: u32) -> u32 {
    let mut x = k ^ (k >> 16);
    x = x.wrapping_mul(0x85ebca6b);
    x ^= x >> 13;
    x = x.wrapping_mul(0xc2b2ae35);
    x ^ (x >> 16)
}

struct HMap {
    keys: Vec<u32>,
    vals: Vec<u32>,
    len: usize,
    cap: usize,
}

impl HMap {
    fn new(cap: usize) -> Self {
        Self {
            keys: vec![0u32; cap],
            vals: vec![0u32; cap],
            len: 0,
            cap,
        }
    }

    #[inline(always)]
    fn probe_insert(keys: &mut [u32], vals: &mut [u32], mask: usize, k: u32, v: u32, len: &mut usize) {
        let mut idx = (hash32(k) as usize) & mask;
        loop {
            let cur = keys[idx];
            if cur == 0 {
                keys[idx] = k;
                vals[idx] = v;
                *len += 1;
                return;
            }
            if cur == k {
                vals[idx] = v;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    fn rehash(&mut self) {
        let ncap = self.cap * 2;
        let nmask = ncap - 1;
        let mut nkeys = vec![0u32; ncap];
        let mut nvals = vec![0u32; ncap];
        let mut nlen = 0usize;
        for i in 0..self.cap {
            let k = self.keys[i];
            if k != 0 {
                Self::probe_insert(&mut nkeys, &mut nvals, nmask, k, self.vals[i], &mut nlen);
            }
        }
        self.keys = nkeys;
        self.vals = nvals;
        self.len = nlen;
        self.cap = ncap;
    }

    #[inline(always)]
    fn insert(&mut self, k: u32, v: u32) {
        if (self.len + 1) * 8 >= self.cap * 5 {
            self.rehash();
        }
        let mask = self.cap - 1;
        Self::probe_insert(&mut self.keys, &mut self.vals, mask, k, v, &mut self.len);
    }

    #[inline(always)]
    fn get(&self, k: u32) -> u32 {
        let mask = self.cap - 1;
        let mut idx = (hash32(k) as usize) & mask;
        loop {
            let cur = self.keys[idx];
            if cur == 0 {
                return 0;
            }
            if cur == k {
                return self.vals[idx];
            }
            idx = (idx + 1) & mask;
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: hash-map N");
        process::exit(1);
    }
    let n: usize = args[1].parse().unwrap_or_else(|_| process::exit(1));
    let mut m = HMap::new(16);
    let key_mod = if n == 0 { 1 } else { n * 2 };
    for i in 0..n {
        let raw = (i as u32).wrapping_mul(2654435761).wrapping_add(17);
        let k = ((raw as usize % key_mod) + 1) as u32;
        let v = (((i as u64 * 131 + 7) % 1000000007) + 1) as u32;
        m.insert(k, v);
    }
    let q_mod = if n == 0 { 1 } else { n * 3 };
    let mut hits = 0u64;
    let mut acc = 0u64;
    for i in 0..(n * 2) {
        let raw = (i as u32).wrapping_mul(1103515245).wrapping_add(12345);
        let k = ((raw as usize % q_mod) + 1) as u32;
        let v = m.get(k);
        if v != 0 {
            hits += 1;
            acc = (acc * 31 + v as u64) % 1000000007;
        }
    }
    for i in 0..(n / 2) {
        let raw = (i as u32).wrapping_mul(2654435761).wrapping_add(17);
        let k = ((raw as usize % key_mod) + 1) as u32;
        let cur = m.get(k);
        m.insert(k, cur.wrapping_add((i + 1) as u32));
    }
    let mut final_hash = (m.len as u64 + hits + acc) % 1000000007;
    for i in 0..(n / 4) {
        let raw = (i as u32).wrapping_mul(2654435761).wrapping_add(17);
        let k = ((raw as usize % key_mod) + 1) as u32;
        let v = m.get(k);
        final_hash = (final_hash * 131 + v as u64) % 1000000007;
    }
    println!("{}", final_hash);
}

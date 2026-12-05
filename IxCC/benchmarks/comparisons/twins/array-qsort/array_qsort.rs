// K4 `array-qsort`: idiomatic portable Rust in-place quicksort twin of
// ArrayQsort.lean / array_qsort.c.

use std::env;
use std::process;

fn partition(a: &mut [u32], lo: usize, hi: usize) -> usize {
    let mid = lo + (hi - lo) / 2;
    if a[mid] < a[lo] {
        a.swap(lo, mid);
    }
    if a[hi] < a[lo] {
        a.swap(lo, hi);
    }
    if a[hi] < a[mid] {
        a.swap(mid, hi);
    }
    let pivot = a[mid];
    let mut i = lo;
    let mut j = hi;
    loop {
        while a[i] < pivot {
            i += 1;
        }
        while a[j] > pivot {
            j -= 1;
        }
        if i >= j {
            return j;
        }
        a.swap(i, j);
        i += 1;
        j -= 1;
    }
}

fn qsort_u32(a: &mut [u32], mut lo: usize, mut hi: usize) {
    while lo < hi {
        let p = partition(a, lo, hi);
        if p - lo < hi - p {
            qsort_u32(a, lo, p);
            lo = p + 1;
        } else {
            qsort_u32(a, p + 1, hi);
            hi = p;
        }
    }
}

fn entry(n: usize) -> u64 {
    let mut a = Vec::with_capacity(n);
    let mut s: u32 = 123_456_789;
    for _ in 0..n {
        s = s.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        a.push(s);
    }
    if n > 1 {
        qsort_u32(&mut a, 0, n - 1);
    }
    let mut sorted = true;
    for i in 0..n.saturating_sub(1) {
        if a[i] > a[i + 1] {
            sorted = false;
            break;
        }
    }
    if sorted {
        let mut h: u64 = 0;
        for &x in &a {
            h = (h * 31 + x as u64) % 1_000_000_007;
        }
        (n as u64) * 1_000_000_007 + h
    } else {
        0
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: array-qsort N");
        process::exit(1);
    }
    let n: usize = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: array-qsort N");
            process::exit(1);
        }
    };
    println!("{}", entry(n));
}

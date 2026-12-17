use std::env;
use std::process;
use std::thread;

#[inline]
fn is_prime(n: u64) -> u64 {
    if n < 2 {
        return 0;
    }
    let mut d: u64 = 2;
    while d * d <= n {
        if n % d == 0 {
            return 0;
        }
        d += 1;
    }
    1
}

const BLOCK_SIZE: u64 = 1024;

fn worker(n_threads: u64, tid: u64, n: u64) -> u64 {
    let num_blocks = n / BLOCK_SIZE + 1;
    let mut acc: u64 = 0;
    let mut b = tid;
    while b < num_blocks {
        let mut lo = b * BLOCK_SIZE;
        if lo < 2 {
            lo = 2;
        }
        let mut hi = (b + 1) * BLOCK_SIZE - 1;
        if hi > n {
            hi = n;
        }
        let mut i = lo;
        while i <= hi {
            acc += is_prime(i);
            i += 1;
        }
        b += n_threads;
    }
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: mt-prime-count T N");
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

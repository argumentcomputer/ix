use std::env;
use std::process;
use std::thread;

const S_VAL: i64 = 16_777_216;
const HALF3: i64 = 25_165_824;
const LIMIT: i64 = 4 * S_VAL;
const DIV23: i64 = 1 << 23;

#[inline]
fn mandel_iter(cr: i64, ci: i64) -> u64 {
    let mut zr: i64 = 0;
    let mut zi: i64 = 0;
    for _ in 0..50 {
        let zr2 = (zr * zr) >> 24;
        let zi2 = (zi * zi) >> 24;
        if zr2 + zi2 > LIMIT {
            return 0;
        }
        let nzi = (zr * zi) / DIV23 + ci;
        let nzr = zr2 - zi2 + cr;
        zr = nzr;
        zi = nzi;
    }
    1
}

fn worker(n_threads: u64, tid: u64, n: u64) -> u64 {
    let mut acc: u64 = 0;
    let mut row = tid;
    while row < n {
        let ci = ((2 * row * (S_VAL as u64)) / n) as i64 - S_VAL;
        let mut row_count: u64 = 0;
        for col in 0..n {
            let cr = ((2 * col * (S_VAL as u64)) / n) as i64 - HALF3;
            row_count += mandel_iter(cr, ci);
        }
        acc += row_count;
        row += n_threads;
    }
    acc
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: mt-mandelbrot T N");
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

// K4 `nsieve`: pure portable Rust twin of Nsieve.lean / nsieve.c.
//
// Counts primes below `10000 << n`, `10000 << (n - 1)`, and `10000 << (n - 2)`
// using a `Vec<u8>` flag array and prints `c0 * 1000000007 + c1 * 1000003 + c2`.

use std::env;
use std::process;

fn nsieve(m: usize) -> u64 {
    if m <= 2 {
        return 0;
    }
    let mut flags = vec![1u8; m];
    let mut count: u64 = 0;
    for i in 2..m {
        if flags[i] != 0 {
            count += 1;
            let mut j = i + i;
            while j < m {
                flags[j] = 0;
                j += i;
            }
        }
    }
    count
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: nsieve N");
        process::exit(1);
    }
    let n: u32 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: nsieve N");
            process::exit(1);
        }
    };
    let n0 = if n < 2 { 2 } else { n };
    let c0 = nsieve(10_000usize << n0);
    let c1 = nsieve(10_000usize << (n0 - 1));
    let c2 = nsieve(10_000usize << (n0 - 2));
    let ans = c0 * 1_000_000_007 + c1 * 1_000_003 + c2;
    println!("{ans}");
}

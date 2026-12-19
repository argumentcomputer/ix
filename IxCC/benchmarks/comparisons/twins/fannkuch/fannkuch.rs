// K4 `fannkuch`: pure portable Rust twin of Fannkuch.lean / fannkuch.c.
//
// Exact CLBG Fannkuch-Redux permutation generator over `Vec<u32>`,
// printing `max_flips * 1000000007 + checksum`.

use std::env;
use std::process;

fn fannkuch(n: usize) -> u64 {
    if n <= 1 {
        return 0;
    }
    let mut perm: Vec<u32> = (0..n as u32).collect();
    let mut perm1: Vec<u32> = (0..n as u32).collect();
    let mut count: Vec<u32> = (0..n as u32).collect();

    let mut max_flips: u64 = 0;
    let mut pos_sum: u64 = 0;
    let mut neg_sum: u64 = 0;
    let mut is_even = true;
    let mut r = n;

    loop {
        while r > 1 {
            count[r - 1] = r as u32;
            r -= 1;
        }

        let mut flips: u64 = 0;
        if perm1[0] != 0 {
            perm.copy_from_slice(&perm1);
            loop {
                let k = perm[0] as usize;
                if k == 0 {
                    break;
                }
                perm[..=k].reverse();
                flips += 1;
            }
        }

        if flips > max_flips {
            max_flips = flips;
        }
        if is_even {
            pos_sum += flips;
        } else {
            neg_sum += flips;
        }
        is_even = !is_even;

        let mut cont = false;
        while r < n {
            let perm0 = perm1[0];
            let s = &mut perm1[..=r];
            for i in 0..r {
                s[i] = s[i + 1];
            }
            s[r] = perm0;
            count[r] -= 1;
            if count[r] > 0 {
                cont = true;
                break;
            }
            r += 1;
        }
        if !cont {
            break;
        }
    }

    let checksum = pos_sum.saturating_sub(neg_sum);
    max_flips * 1_000_000_007 + checksum
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: fannkuch N");
        process::exit(1);
    }
    let n: usize = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: fannkuch N");
            process::exit(1);
        }
    };
    println!("{}", fannkuch(n));
}

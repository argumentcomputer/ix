//! K5 factorial: Rust + GMP twin of Factorial.lean / factorial.c (binary-splitting n!).

#[path = "../rust/gmp.rs"]
mod gmp;

use gmp::{Mpz, bignum_digest};
use std::env;
use std::process;

fn prod_range(lo: u64, hi: u64, out: &mut Mpz) {
    if lo > hi {
        out.set_ui(1);
        return;
    }
    if lo == hi {
        out.set_ui(lo);
        return;
    }
    if lo + 1 == hi {
        out.set_ui(lo);
        out.mul_ui_assign(hi);
        return;
    }
    let mid = lo + (hi - lo) / 2;
    let mut left = Mpz::new();
    let mut right = Mpz::new();
    prod_range(lo, mid, &mut left);
    prod_range(mid + 1, hi, &mut right);
    out.mul(&left, &right);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: factorial N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: factorial N");
            process::exit(1);
        }
    };
    let mut res = Mpz::new();
    if n <= 1 {
        res.set_ui(1);
    } else {
        prod_range(1, n, &mut res);
    }
    println!("{}", bignum_digest(&res));
}

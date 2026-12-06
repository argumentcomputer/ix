//! K5 big-fib: Rust + GMP twin of BigFib.lean / big_fib.c (fast doubling F(n)).

#[path = "../rust/gmp.rs"]
mod gmp;

use gmp::{Mpz, bignum_digest};
use std::env;
use std::process;

fn fib_pair(n: u64, out_a: &mut Mpz, out_b: &mut Mpz) {
    if n == 0 {
        out_a.set_ui(0);
        out_b.set_ui(1);
        return;
    }
    let mut a = Mpz::new();
    let mut b = Mpz::new();
    let mut t = Mpz::new();
    let mut c = Mpz::new();
    let mut d = Mpz::new();
    fib_pair(n / 2, &mut a, &mut b);
    // c = a * (2*b - a)
    t.mul_2exp(&b, 1);
    t.sub_assign(&a);
    c.mul(&a, &t);
    // d = a*a + b*b
    d.mul(&a, &a);
    t.mul(&b, &b);
    d.add_assign(&t);
    if (n & 1) == 0 {
        out_a.set(&c);
        out_b.set(&d);
    } else {
        out_a.set(&d);
        out_b.add(&c, &d);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: big-fib N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: big-fib N");
            process::exit(1);
        }
    };
    let mut a = Mpz::new();
    let mut b = Mpz::new();
    fib_pair(n, &mut a, &mut b);
    println!("{}", bignum_digest(&a));
}

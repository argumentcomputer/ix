//! K5 big-mul: Rust + GMP twin of BigMul.lean / big_mul.c.

#[path = "../rust/gmp.rs"]
mod gmp;

use gmp::{Mpz, bignum_digest, mk_big};
use std::env;
use std::process;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: big-mul LIMBS REPS");
        process::exit(1);
    }
    let mut limbs: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: big-mul LIMBS REPS");
            process::exit(1);
        }
    };
    let reps: u64 = match args[2].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: big-mul LIMBS REPS");
            process::exit(1);
        }
    };
    if limbs == 0 {
        limbs = 1;
    }
    let bits = limbs * 64 - 1;

    let mut a = Mpz::new();
    let mut b = Mpz::new();
    let mut p = Mpz::new();
    let mut lo = Mpz::new();
    let mut hi = Mpz::new();
    mk_big(17, limbs, &mut a);
    mk_big(53, limbs, &mut b);

    for _ in 0..reps {
        p.mul(&a, &b);
        lo.tdiv_r_2exp(&p, bits);
        hi.tdiv_q_2exp(&p, bits);
        a.xor(&lo, &hi);
        a.tdiv_r_2exp_assign(bits);
        a.setbit(bits - 1);
        a.setbit(0);
    }

    println!("{}", bignum_digest(&a));
}

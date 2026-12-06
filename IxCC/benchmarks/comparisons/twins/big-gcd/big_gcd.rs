//! K5 big-gcd: Rust + GMP twin of BigGcd.lean / big_gcd.c.

#[path = "../rust/gmp.rs"]
mod gmp;

use gmp::{Mpz, bignum_digest, mk_big};
use std::env;
use std::process;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: big-gcd LIMBS REPS");
        process::exit(1);
    }
    let mut limbs: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: big-gcd LIMBS REPS");
            process::exit(1);
        }
    };
    let reps: u64 = match args[2].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: big-gcd LIMBS REPS");
            process::exit(1);
        }
    };
    if limbs < 4 {
        limbs = 4;
    }
    let g_limbs = limbs / 4;
    let x_limbs = limbs - g_limbs;

    let mut g = Mpz::new();
    let mut a = Mpz::new();
    let mut b = Mpz::new();
    let mut d = Mpz::new();
    let mut acc = Mpz::from_ui(0);

    mk_big(77, g_limbs, &mut g);
    mk_big(17, x_limbs, &mut a);
    a.mul_assign(&g);
    mk_big(53, x_limbs, &mut b);
    b.mul_assign(&g);

    for _ in 0..reps {
        d.gcd(&a, &b);
        let da = d.fdiv_ui(1_000_003) + 1;
        let db = d.fdiv_ui(1_000_033) + 3;
        a.addmul_ui(&g, da);
        b.addmul_ui(&g, db);
        acc.add_assign(&d);
    }

    println!("{}", bignum_digest(&acc));
}

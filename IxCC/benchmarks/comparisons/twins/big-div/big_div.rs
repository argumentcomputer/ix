//! K5 big-div: fair 2-call (mpz_tdiv_q + mpz_tdiv_r) Rust + GMP twin of
//! BigDiv.lean / big_div_fair.c (matching `--fair-big-div`).

#[path = "../rust/gmp.rs"]
mod gmp;

use gmp::{Mpz, bignum_digest, mk_big};
use std::env;
use std::process;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: big-div LIMBS REPS");
        process::exit(1);
    }
    let mut limbs: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: big-div LIMBS REPS");
            process::exit(1);
        }
    };
    let reps: u64 = match args[2].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: big-div LIMBS REPS");
            process::exit(1);
        }
    };
    if limbs == 0 {
        limbs = 1;
    }
    let shift = limbs * 64;

    let mut a = Mpz::new();
    let mut b = Mpz::new();
    let mut q = Mpz::new();
    let mut r = Mpz::new();
    let mut tmp = Mpz::new();
    mk_big(101, 2 * limbs, &mut a);
    mk_big(37, limbs, &mut b);

    for _ in 0..reps {
        q.tdiv_q(&a, &b);
        r.tdiv_r(&a, &b);
        let dq = q.fdiv_ui(65537);
        tmp.add(&r, &b);
        tmp.mul_2exp_assign(shift);
        a.add(&tmp, &q);
        b.add_ui_assign(dq + 1);
    }

    tmp.add(&a, &b);
    println!("{}", bignum_digest(&tmp));
}

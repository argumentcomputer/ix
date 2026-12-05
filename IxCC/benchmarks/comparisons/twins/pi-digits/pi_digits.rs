//! K5 pi-digits: Rust + GMP twin of PiDigits.lean / pi_digits.c (CLBG/Gibbons spigot).

#[path = "../rust/gmp.rs"]
mod gmp;

use gmp::Mpz;
use std::env;
use std::process;

fn pi_digits(n: u64) -> u64 {
    let mut num = Mpz::from_ui(1);
    let mut den = Mpz::from_ui(1);
    let mut acc = Mpz::from_ui(0);
    let mut tmp1 = Mpz::new();
    let mut tmp2 = Mpz::new();

    let mut k: u64 = 0;
    let mut emitted: u64 = 0;
    let mut last9: u64 = 0;
    let mut h: u64 = 0;

    while emitted < n {
        k += 1;
        let k2 = 2 * k + 1;
        acc.addmul_ui(&num, 2);
        acc.mul_ui_assign(k2);
        den.mul_ui_assign(k2);
        num.mul_ui_assign(k);

        if num.cmp(&acc) > 0 {
            continue;
        }

        // d3 = (3*num + acc) / den
        tmp1.mul_ui(&num, 3);
        tmp1.add_assign(&acc);
        tmp2.tdiv_q(&tmp1, &den);
        let d3 = tmp2.get_ui();

        // d4 = (4*num + acc) / den
        tmp1.add_assign(&num);
        tmp2.tdiv_q(&tmp1, &den);
        let d4 = tmp2.get_ui();

        if d3 != d4 {
            continue;
        }

        last9 = (last9 * 10 + d3) % 1_000_000_000;
        h = (h * 31 + d3) % 1_000_000_007;
        emitted += 1;

        acc.submul_ui(&den, d3);
        acc.mul_ui_assign(10);
        num.mul_ui_assign(10);
    }

    last9 * 1_000_000_007 + h
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: pi-digits N");
        process::exit(1);
    }
    let n: u64 = match args[1].parse() {
        Ok(v) => v,
        Err(_) => {
            eprintln!("usage: pi-digits N");
            process::exit(1);
        }
    };
    println!("{}", pi_digits(n));
}

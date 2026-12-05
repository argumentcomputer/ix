//! K1 prime-count: Rust twin of Scalar.primeCount, pi(n) by trial division
//! while d * d <= n (exact for n < 2^32).

#[path = "../rust/bench_entry.rs"]
mod bench_entry;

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

fn prime_count(n: u64) -> u64 {
    let mut c: u64 = 0;
    let mut i: u64 = 2;
    while i <= n {
        c += is_prime(i);
        i += 1;
    }
    c
}

fn main() {
    bench_entry::run("prime-count", "N", |[n]| prime_count(n));
}

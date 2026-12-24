//! K1 gcd: Rust twin of K1.gcd, Euclid's algorithm (operands below 2^64).

#[path = "../rust/bench_entry.rs"]
mod bench_entry;

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn main() {
    bench_entry::run("gcd", "A B", |[a, b]| gcd(a, b));
}

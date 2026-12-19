//! K1 sfib: Rust twin of Scalar.sfib (Koka sfib-int loop):
//! x <- if x > 10^9 then 1 else x^2 + x + 2.

#[path = "../rust/bench_entry.rs"]
mod bench_entry;

fn sfib(mut n: u64) -> u64 {
    let mut x: u64 = 1;
    while n > 0 {
        x = if x > 1_000_000_000 { 1 } else { x * x + x + 2 };
        n -= 1;
    }
    x
}

fn main() {
    bench_entry::run("sfib", "N", |[n]| sfib(n));
}

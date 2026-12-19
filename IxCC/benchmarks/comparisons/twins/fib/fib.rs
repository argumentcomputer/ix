//! K1 fib: Rust twin of K1.fib (u64, exact for n <= 93).

#[path = "../rust/bench_entry.rs"]
mod bench_entry;

fn fib(n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    if n == 1 {
        return 1;
    }
    fib(n - 2) + fib(n - 1)
}

fn main() {
    bench_entry::run("fib", "N", |[n]| fib(n));
}

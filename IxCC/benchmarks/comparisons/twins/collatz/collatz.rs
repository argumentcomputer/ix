//! K1 collatz: Rust twin of Scalar.collatz, total Collatz steps of
//! 1 .. limit - 1 with fuel 1000 per start (exact for limit <= 10^6).

#[path = "../rust/bench_entry.rs"]
mod bench_entry;

fn collatz(mut n: u64) -> u64 {
    let mut s: u64 = 0;
    for _ in 0..1000u32 {
        if n <= 1 {
            return s;
        }
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        s += 1;
    }
    s
}

fn collatz_sum(limit: u64) -> u64 {
    let mut s: u64 = 0;
    for n in 1..limit {
        s += collatz(n);
    }
    s
}

fn main() {
    bench_entry::run("collatz", "LIMIT", |[limit]| collatz_sum(limit));
}

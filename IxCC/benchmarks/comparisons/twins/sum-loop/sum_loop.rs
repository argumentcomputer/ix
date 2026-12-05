//! K1 sum-loop: Rust twin of K1.sumLoop, sum of 0 .. n-1 (exact below 2^64).

#[path = "../rust/bench_entry.rs"]
mod bench_entry;

fn sum_loop(n: u64) -> u64 {
    let mut s: u64 = 0;
    for i in 0..n {
        s = s.wrapping_add(i);
    }
    s
}

fn main() {
    bench_entry::run("sum-loop", "N", |[n]| sum_loop(n));
}

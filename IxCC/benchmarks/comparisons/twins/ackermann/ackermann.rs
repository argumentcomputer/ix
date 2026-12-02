//! K1 ackermann: Rust twin of K1.ack, the same recursion scheme.

#[path = "../rust/bench_entry.rs"]
mod bench_entry;

fn ack(m: u64, n: u64) -> u64 {
    if m == 0 {
        return n + 1;
    }
    if n == 0 {
        return ack(m - 1, 1);
    }
    ack(m - 1, ack(m, n - 1))
}

fn main() {
    bench_entry::run("ackermann", "M N", |[m, n]| ack(m, n));
}

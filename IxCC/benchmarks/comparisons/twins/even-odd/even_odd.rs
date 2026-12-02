//! K1 even-odd: Rust twin of Scalar.isEven / Scalar.isOdd mutual recursion.
//! Both functions are marked `#[inline(never)]` so LLVM compiles sibling
//! calls as tail jumps (matching even_odd.c) rather than folding to parity.

#[path = "../rust/bench_entry.rs"]
mod bench_entry;

#[inline(never)]
fn is_even(n: u64) -> u64 {
    if n == 0 {
        1
    } else {
        is_odd(n - 1)
    }
}

#[inline(never)]
fn is_odd(n: u64) -> u64 {
    if n == 0 {
        0
    } else {
        is_even(n - 1)
    }
}

fn main() {
    bench_entry::run("even-odd", "N", |[n]| is_even(n));
}

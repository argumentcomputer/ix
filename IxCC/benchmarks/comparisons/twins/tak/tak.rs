//! K1 tak: Rust twin of K1.tak, Takeuchi's function with explicit fuel.

#[path = "../rust/bench_entry.rs"]
mod bench_entry;

#[inline(always)]
fn pred(a: u64) -> u64 {
    a.saturating_sub(1)
}

fn tak(f: u64, x: u64, y: u64, z: u64) -> u64 {
    if f == 0 {
        return z;
    }
    if y < x {
        tak(
            f - 1,
            tak(f - 1, pred(x), y, z),
            tak(f - 1, pred(y), z, x),
            tak(f - 1, pred(z), x, y),
        )
    } else {
        z
    }
}

fn main() {
    bench_entry::run("tak", "FUEL X Y Z", |[f, x, y, z]| tak(f, x, y, z));
}

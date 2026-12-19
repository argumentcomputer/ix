//! Shared K1 process + entry-profile harness for the Rust peer twins.
//!
//! Matches the CLI and output protocol of `IxCC/benchmarks/runner/entry/driver.c`
//! and `IxCC/benchmarks/comparisons/twins/ocaml/bench_entry.ml`:
//!
//! - Process profile:
//!     `./prog A1 [A2 ...]`
//!   Runs `f` once and prints the decimal result followed by a newline.
//!
//! - Entry profile:
//!     `./prog --entry REPS WARMUP A1 [A2 ...]`
//!   Runs `max(1, WARMUP)` untimed warm-up calls, then `REPS` calls inside a
//!   single `Instant` (`CLOCK_MONOTONIC`) interval, passing arguments through
//!   `std::hint::black_box` on every iteration so LLVM cannot hoist or merge
//!   calls, verifying each result against the first, and folding into the
//!   order-sensitive wrapping sink `sink = sink * 31 + v`. Prints:
//!     `REPS RESULT NS_PER_OP SINK 18446744073709551615`

use std::env;
use std::hint::black_box;
use std::process;
use std::time::Instant;

fn parse_u64(s: &str) -> Option<u64> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse::<u64>().ok()
}

#[cold]
#[inline(never)]
fn warmup_mismatch(v: u64, expected: u64) -> ! {
    eprintln!("warm-up result {v} differs from {expected}");
    process::exit(1);
}

#[cold]
#[inline(never)]
fn timed_mismatch(v: u64, expected: u64, rep: u64) -> ! {
    eprintln!("result {v} differs from {expected} at repetition {rep}");
    process::exit(1);
}

pub fn run<const N: usize, F>(name: &str, usage_args: &str, mut f: F)
where
    F: FnMut([u64; N]) -> u64,
{
    let argv: Vec<String> = env::args().collect();
    if argv.len() >= 2 && argv[1] == "--entry" {
        let usage = || -> ! {
            eprintln!("usage: {name} --entry REPS WARMUP {usage_args}");
            process::exit(2);
        };
        if argv.len() != 4 + N {
            usage();
        }
        let reps = parse_u64(&argv[2]).unwrap_or_else(|| usage());
        let warmup = parse_u64(&argv[3]).unwrap_or_else(|| usage()).max(1);
        let mut args = [0u64; N];
        for i in 0..N {
            args[i] = parse_u64(&argv[4 + i]).unwrap_or_else(|| usage());
        }

        let expected = f(black_box(args));
        let mut sink = expected;
        for _ in 1..warmup {
            let v = f(black_box(args));
            if v != expected {
                warmup_mismatch(v, expected);
            }
            sink = sink.wrapping_mul(31).wrapping_add(v);
        }

        let start = Instant::now();
        for r in 0..reps {
            let v = f(black_box(args));
            if v != expected {
                timed_mismatch(v, expected, r);
            }
            sink = sink.wrapping_mul(31).wrapping_add(v);
        }
        let elapsed_ns = start.elapsed().as_nanos() as f64;
        let per = if reps > 0 {
            elapsed_ns / (reps as f64)
        } else {
            0.0
        };
        println!("{reps} {expected} {per:.3} {sink} {}", u64::MAX);
    } else {
        let usage = || -> ! {
            eprintln!("usage: {name} {usage_args}");
            process::exit(1);
        };
        if argv.len() != 1 + N {
            usage();
        }
        let mut args = [0u64; N];
        for i in 0..N {
            args[i] = parse_u64(&argv[1 + i]).unwrap_or_else(|| usage());
        }
        println!("{}", f(args));
    }
}

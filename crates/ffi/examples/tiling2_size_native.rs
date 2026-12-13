//! `stark-shrinker`'s `tiling2_size` with the generated native kernels of
//! `ix-prover` as the executor of every wide hop and of the narrow program.
//! Every package must match a linked generated kernel. The slot features
//! select which kernels are linked.
//!
//! Usage (options as for `tiling2_size`):
//!   cargo run --release --features parallel,cuda,formal-hops -p ix-ffi \
//!     --example tiling2_size_native -- --root-dir <DIR> --hop1 <hop1.ixa> \
//!     --narrow <narrow.ixa> --out-dir <DIR> [...]

// The included tool's own `main` is unused here.
#[allow(dead_code)]
#[path = "../../stark-shrinker/examples/tiling2_size.rs"]
mod tiling2_size;

fn main() {
  tiling2_size::main_with(Some(ix_prover::try_execute_native));
}

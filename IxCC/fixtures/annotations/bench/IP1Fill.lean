import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! Benchmark twin of A-IP1 (`fixtures/annotations/README.md`, "Benchmarks"): the asserted loop,
each `set!` in place on the unique array.
Written for IxCC (Apache-2.0 OR MIT). -/

@[in_place] def fill (fuel : Nat) (a : Array UInt64) (i : Nat) : Array UInt64 :=
  match fuel with
  | 0 => a
  | k + 1 => fill k (a.set! i (UInt64.ofNat i * 3)) (i + 1)

def entry (n : Nat) : Nat :=
  let z : Nat := 0
  ((fill n (Array.replicate n 0) z).getD (n / 2) 0).toNat

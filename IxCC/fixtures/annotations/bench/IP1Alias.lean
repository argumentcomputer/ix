import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! Benchmark twin of A-IP1 (`fixtures/annotations/README.md`, "Benchmarks"): the same loop with
the old array read after each `set!`, so it is shared at the `set!` and every iteration copies
it. `@[in_place]` refuses this shape; this twin, unasserted, shows the cost it guards.
Written for IxCC (Apache-2.0 OR MIT). -/

def fill (fuel : Nat) (a : Array UInt64) (i : Nat) (s : UInt64) : Array UInt64 × UInt64 :=
  match fuel with
  | 0 => (a, s)
  | k + 1 =>
    let b := a.set! i (UInt64.ofNat i * 3)
    fill k b (i + 1) (s + a.getD 0 0)

def entry (n : Nat) : Nat :=
  let (a, s) := fill n (Array.replicate n 0) 0 0
  (a.getD (n / 2) 0 + s).toNat

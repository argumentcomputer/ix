import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-IP1U (A-IP1 with `@[unique]` modes) of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

@[in_place] def fill (fuel : Nat) (@[unique] a : Array UInt64) (i : Nat) : @[unique] Array UInt64 :=
  match fuel with
  | 0 => a
  | k + 1 => fill k (a.set! i (UInt64.ofNat i * 3)) (i + 1)

def entry (n : Nat) : Nat :=
  let z : Nat := 0
  ((fill n (Array.replicate n 0) z).getD (n / 2) 0).toNat

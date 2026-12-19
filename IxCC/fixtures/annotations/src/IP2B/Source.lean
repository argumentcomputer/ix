import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-IP2b of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

@[in_place] def fill (fuel : Nat) (a : Array UInt64) (i : Nat) : Array UInt64 :=
  match fuel with
  | 0 => a
  | k + 1 => fill k (a.set! i (UInt64.ofNat i * 3)) (i + 1)

@[in_place] def both (n : Nat) (a : Array UInt64) : Nat :=
  let z : Nat := 0
  ((fill n a z).getD (n / 2) 0 + a.getD (n / 2) 0).toNat

def entry (n : Nat) : Nat := both n (Array.replicate n 0)

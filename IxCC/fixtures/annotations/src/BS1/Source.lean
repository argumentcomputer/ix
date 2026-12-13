import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-BS1 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

@[bounded_stack] def gcdFuel (fuel : Nat) (a b : UInt64) : UInt64 :=
  match fuel with
  | 0 => a
  | k + 1 => if b == 0 then a else gcdFuel k b (a % b)

def entry (n : Nat) : Nat := (gcdFuel 64 (UInt64.ofNat n) 1071).toNat

import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-GCD0 of the annotation suite (`fixtures/annotations/README.md`): A-NA1, A-BS1 and A-NR4's
source with no annotation, the twin their executables are compared with.
Written for IxCC (Apache-2.0 OR MIT). -/

def gcdFuel (fuel : Nat) (a b : UInt64) : UInt64 :=
  match fuel with
  | 0 => a
  | k + 1 => if b == 0 then a else gcdFuel k b (a % b)

def entry (n : Nat) : Nat := (gcdFuel 64 (UInt64.ofNat n) 1071).toNat

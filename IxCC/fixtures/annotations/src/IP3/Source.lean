import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-IP3 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

@[in_place] def grow (fuel : Nat) (a : Array UInt64) : Array UInt64 :=
  match fuel with
  | 0 => a
  | k + 1 => grow k (a.push (UInt64.ofNat k))

def entry (n : Nat) : Nat := ((grow n #[]).getD (n / 2) 0).toNat

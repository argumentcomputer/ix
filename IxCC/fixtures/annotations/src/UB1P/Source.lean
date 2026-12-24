import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-UB1P (A-UB1 without `@[unboxed]`) of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

def mix (a : Array UInt64) (i : UInt64) : UInt64 :=
  a.getD i.toNat 0 * 3 + i

def entry (n : Nat) : Nat := (mix (Array.replicate n 7) (UInt64.ofNat (n / 2))).toNat

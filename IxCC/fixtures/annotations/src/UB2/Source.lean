import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-UB2 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

@[unboxed] def mix (a : Array Nat) (i : Nat) : Nat :=
  a.getD i 0 * 3 + i

def entry (n : Nat) : Nat := mix (Array.replicate n 7) (n / 2)

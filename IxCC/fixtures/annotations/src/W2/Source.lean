import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-W2 (the source of OS-14) of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

def pred (@[unique] n : Nat) : Nat :=
  match n with
  | 0 => 1
  | k+1 => k

def entry (@[unique] n : Nat) : Nat := pred n

import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-ER1 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

@[no_rc] def helper (n : Nat) : Nat := n * 3 + 1

def entry (n : Nat) : Nat := if (0 : Nat) = 1 then helper n else n + 2

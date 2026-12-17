import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-SH1 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

structure State where
  total : Nat
  count : Nat

structure Msg where
  amount : Nat
  tag : Nat

structure Cell where
  @[shared] item : State
  n : Nat

@[no_rc] def bumpCell (@[unique] c : Cell) : Nat :=
  match c with
  | ⟨i, n⟩ => i.total + n

def entry (n : Nat) : Nat := bumpCell ⟨⟨n, 1⟩, 2⟩

import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-W1 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

structure State where
  total : Nat
  count : Nat

structure Msg where
  amount : Nat
  tag : Nat

def bump (@[unique] s : State) : @[unique] State :=
  match s with
  | ⟨t, c⟩ => ⟨t + 1, c + 1⟩

def entry (n : Nat) : Nat := (bump ⟨n, 0⟩).total

import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-NR1 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

structure State where
  total : Nat
  count : Nat

structure Msg where
  amount : Nat
  tag : Nat

@[no_rc] def step (@[unique] s : State) (@[unique] m : Msg) : @[unique] State :=
  match s, m with
  | ⟨t, c⟩, ⟨a, _⟩ => ⟨t + a, c + 1⟩

@[no_rc] def loop (k : Nat) (@[unique] s : State) : @[unique] State :=
  match k with
  | 0 => s
  | k + 1 => loop k (step s ⟨1, 0⟩)

@[no_rc] def runLoop (n : Nat) : Nat :=
  (loop n ⟨0, 0⟩).total

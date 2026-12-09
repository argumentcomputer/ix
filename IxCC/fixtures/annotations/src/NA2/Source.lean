import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-NA2 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

structure State where
  total : Nat
  count : Nat

structure Msg where
  amount : Nat
  tag : Nat

@[no_alloc] def step (@[unique] s : State) (@[unique] m : Msg) : @[unique] State :=
  match s, m with
  | ⟨t, c⟩, ⟨a, _⟩ => ⟨t + a, c + 1⟩

def entry (n : Nat) : Nat :=
  (step ⟨n, 0⟩ ⟨1, 0⟩).total

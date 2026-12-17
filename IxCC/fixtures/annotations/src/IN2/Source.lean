import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-IN2 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

structure State where
  total : Nat
  count : Nat

@[no_rc] def bump (s : State) : State := ⟨s.total + 1, s.count⟩

def apply (f : State → State) (s : State) : State := f s

def a (n : Nat) : Nat := (apply bump ⟨n, 0⟩).total

def b (n : Nat) : Nat := (bump ⟨0, n⟩).count

def entry (n : Nat) : Nat := a n + b n

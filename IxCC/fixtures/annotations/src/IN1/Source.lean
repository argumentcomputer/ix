import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-IN1 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

structure State where
  total : Nat
  count : Nat

@[no_rc] def loop (k : Nat) (s : State) : State :=
  match k with
  | 0 => s
  | k + 1 => loop k ⟨s.total + 1, s.count⟩

def a (n : Nat) : Nat := (loop n ⟨n, 0⟩).total

def b (n : Nat) : Nat := (loop n ⟨0, n⟩).count + (loop n ⟨1, n⟩).count

def entry (n : Nat) : Nat := a n + b n

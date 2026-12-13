import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-WR1 of the annotation suite (`fixtures/annotations/README.md`).
Written for IxCC (Apache-2.0 OR MIT). -/

structure State where
  total : Nat
  count : Nat

structure Msg where
  amount : Nat
  tag : Nat

def accum (k : Nat) (@[unique] s : State) : @[unique] State :=
  match k with
  | 0 => s
  | k + 1 =>
    match s with
    | ⟨t, c⟩ => accum k ⟨t + k, c + 1⟩

def entry (n : Nat) : Nat := (accum n ⟨0, 0⟩).total

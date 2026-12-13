import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-SC2 of the annotation suite (`fixtures/annotations/README.md`): a mode on a root-namespace
definition whose name an exported constant shares (`Insert.insert`). Written for IxCC
(Apache-2.0 OR MIT). -/

structure State where
  total : Nat

def insert (@[unique] s : State) : @[unique] State := ⟨s.total + 1⟩

def entry (n : Nat) : Nat := (insert ⟨n⟩).total

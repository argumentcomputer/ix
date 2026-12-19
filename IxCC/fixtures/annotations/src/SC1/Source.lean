import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! A-SC1 of the annotation suite (`fixtures/annotations/README.md`): a mode on a binder of a
`where` helper. Written for IxCC (Apache-2.0 OR MIT). -/

structure State where
  total : Nat

def entry (n : Nat) : Nat := (go n ⟨0⟩).total
where
  go (k : Nat) (@[unique] s : State) : @[unique] State :=
    match k with
    | 0 => s
    | k + 1 => go k ⟨s.total + 1⟩

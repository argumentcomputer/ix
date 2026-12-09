import Ix.Compile.SourceContract.Elab
set_option Elab.async false
open scoped Ix.Modes
/-! The resource-mode suite's fixture of matcher trees (`match a, b with`), compiled by
`Tests/Ix/ResourceModes.lean`'s `treeCasesTest`: Lean's matchers of two discriminants
(nested `casesOn`), read at their full applications as nested cases (`IxCK.Resource.matchTree`,
`caseApp`), and one hand-written definition of the same nesting whose leaves take the inner
fields first, which is no matcher tree. -/
namespace ModeTreeFixture

structure State where
  total : Nat
  count : Nat

structure Msg where
  amount : Nat
  tag : Nat

/-- Two unique discriminants: the matcher's result must stay unique. -/
def step (@[unique] s : State) (@[unique] m : Msg) : @[unique] State :=
  match s, m with
  | ⟨t, c⟩, ⟨a, _⟩ => ⟨t + a, c + 1⟩
def mainStep : Nat := (step ⟨2, 0⟩ ⟨3, 0⟩).total

/-- Every field, in an order-sensitive result. -/
def digits (s : State) (m : Msg) : Nat :=
  match s, m with
  | ⟨t, c⟩, ⟨a, g⟩ => t * 1000 + c * 100 + a * 10 + g
def mainDigits : Nat := digits ⟨1, 2⟩ ⟨3, 4⟩

/-- Field-less constructors: the leaves take `()`. -/
def both : Bool → Bool → Nat
  | true, true => 1
  | true, false => 2
  | false, true => 3
  | false, false => 4
def mainBoth : Nat := both false true

/-- The nesting of `digits.match_1` with the leaf taking the inner fields first. -/
def swapped (motive : State → Msg → Sort u) (s : State) (m : Msg)
    (h : (a g t c : Nat) → motive ⟨t, c⟩ ⟨a, g⟩) : motive s m :=
  State.casesOn (motive := fun x => motive x m) s fun t c =>
    Msg.casesOn (motive := fun y => motive ⟨t, c⟩ y) m fun a g => h a g t c
def mainSwapped : Nat :=
  swapped (fun _ _ => Nat) ⟨1, 2⟩ ⟨3, 4⟩ fun a g t c => t * 1000 + c * 100 + a * 10 + g

end ModeTreeFixture

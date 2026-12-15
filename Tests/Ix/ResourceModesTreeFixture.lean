import Ix.Compile.SourceContract.Elab
set_option Elab.async false
open scoped Ix.Modes
/-! The resource-mode suite's fixture of matcher trees (`match a, b with`), compiled by
`Tests/Ix/ResourceModes.lean`'s `treeCasesTest`: Lean's matchers of two discriminants
(nested `casesOn`), read at their full applications as nested cases (`IxCK.Resource.matchTree`,
`caseApp`), and one hand-written definition of the same nesting whose leaves take the inner
fields first, which is no matcher tree; a matcher of a field-less pattern (its alternative
takes `Unit.unit`), and a recursive definition read from its equation (`Subject.runTable`). -/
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

/-- A field-less pattern: the matcher passes `Unit.unit` to its alternative. -/
def pass (k : Nat) (@[unique] s : State) : @[unique] State :=
  match k with
  | 0 => s
  | _ + 1 => s
def mainPass : Nat := (pass 3 ⟨7, 0⟩).total

/-- Recursion read from its equation (`Subject.runTable`), the unique state threaded through. -/
def accum (k : Nat) (@[unique] s : State) : @[unique] State :=
  match k with
  | 0 => s
  | k + 1 =>
    match s with
    | ⟨t, c⟩ => accum k ⟨t + k, c + 1⟩
set_option linter.defProp false in
def accumEqDef := @accum.eq_def
def mainAccum : Nat := (accum 3 ⟨0, 0⟩).total

/-- Consumes its unique state. -/
def consume (k : Nat) (@[unique] s : State) : @[unique] State := ⟨s.total + k, s.count⟩

/-- One alternative returns the unique state, the other transfers it: the join's result owns it. -/
def joinOwn (k : Nat) (@[unique] s : State) : @[unique] State :=
  match k with
  | 0 => s
  | k + 1 => consume k s
def mainJoinOwn : Nat := (joinOwn 2 ⟨5, 0⟩).total

/-- The state read after a join that transferred it in one alternative. -/
def readAfterJoin (k : Nat) (@[unique] s : State) : Nat :=
  let r := match k with
    | 0 => s
    | k + 1 => consume k s
  r.total + s.count
def mainReadAfterJoin : Nat := readAfterJoin 0 ⟨5, 1⟩

structure Box where
  inner : State

/-- Consumes its unique box. -/
def consumeBox (@[unique] b : Box) : @[unique] Box := ⟨⟨b.inner.total + 1, b.inner.count⟩⟩

/-- An alternative returns an alias of the unique `e` through `d`, which the sibling transfers;
`e` is transferred after the join while the result is still used. -/
def aliasJoin (k : Nat) (@[unique] e : Box) : Nat :=
  let d := e.inner
  let r := match k with
    | 0 => d
    | k + 1 => consume k d
  (consumeBox e).inner.total + r.total
def mainAliasJoin : Nat := aliasJoin 0 ⟨⟨5, 1⟩⟩

/-- A-NR1's loop: the state passed to `step` with a literal message, recursion read from the
equation. -/
def loopLit (k : Nat) (@[unique] s : State) : @[unique] State :=
  match k with
  | 0 => s
  | k + 1 => loopLit k (step s ⟨1, 0⟩)
set_option linter.defProp false in
def loopLitEqDef := @loopLit.eq_def
def mainLoopLit : Nat := (loopLit 3 ⟨0, 0⟩).total

/-- `loopLit` with the message built from the bound variable instead of literals. -/
def loopVar (k : Nat) (@[unique] s : State) : @[unique] State :=
  match k with
  | 0 => s
  | k + 1 => loopVar k (step s ⟨k, k⟩)
set_option linter.defProp false in
def loopVarEqDef := @loopVar.eq_def
def mainLoopVar : Nat := (loopVar 3 ⟨0, 0⟩).total

/-- `step` with a literal message, without recursion. -/
def stepLit (@[unique] s : State) : @[unique] State := step s ⟨1, 0⟩
def mainStepLit : Nat := (stepLit ⟨2, 0⟩).total

end ModeTreeFixture

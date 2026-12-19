import Aiur.Generic.Engine

/-! A proof interface for expression evaluation with calls left as premises.
It adds no compiler or execution phase. Closing the premises with `EvalFn`
recovers the existing evaluator exactly. -/

namespace Aiur.Generic

abbrev CallRelation (F : Type) :=
  String → List (SourceValue F) → Heap F → SourceValue F → Heap F → Prop

namespace OpenCore

mutual
  /-- Finite source evaluation threads a fresh-allocation heap, with no fuel. -/
  inductive EvalExpr [Field F] [DecidableEq F] (world : Engine.World F) (calls : CallRelation F) :
      Environment F Nat → Aiur.Expr F → Heap F → SourceValue F → Heap F → Prop where
    | literal : EvalExpr world calls locals (.literal value) heap (.field value) heap
    | var (lookup : locals.find? (·.1 == name) = some (name, value)) :
        EvalExpr world calls locals (.var name) heap value heap
    | tuple (items : EvalArgs world calls locals exprs before values after) :
        EvalExpr world calls locals (.tuple exprs) before (.tuple values) after
    | construct (items : EvalArgs world calls locals exprs before values after) :
        EvalExpr world calls locals (.construct name ctor exprs) before (.construct name ctor values) after
    | project (value : EvalExpr world calls locals expr before input after)
        (projected : projectValue input index = .ok result) :
        EvalExpr world calls locals (.project expr index) before result after
    | letValue (value : EvalExpr world calls locals expr before input middle)
        (matched : pattern.bindings input = some bindings)
        (body : EvalExpr world calls (bindings ++ locals) rest middle result after) :
        EvalExpr world calls locals (.letValue pattern expr rest) before result after
    | store (value : EvalExpr world calls locals expr before input middle) :
        EvalExpr world calls locals (.store expr) before (.ptr input.type middle.length) (middle ++ [input])
    | load (pointer : EvalExpr world calls locals expr before input after)
        (loaded : loadValue after input = .ok result) :
        EvalExpr world calls locals (.load expr) before result after
    | hint (key : EvalExpr world calls locals expr before input after)
        {value : Constant F} (typed : world.typed type value = true) :
        EvalExpr world calls locals (.hint type expr channel) before value.toValue after
    | neg (value : EvalExpr world calls locals expr before input after)
        (operation : evalNeg input = .ok result) :
        EvalExpr world calls locals (.neg expr) before result after
    | assertEq (left : EvalExpr world calls locals lhs before x middle)
        (right : EvalExpr world calls locals rhs middle y after)
        (operation : evalAssertEq op x y = .ok result) :
        EvalExpr world calls locals (.assertEq op lhs rhs) before result after
    | ptrEq {target : Aiur.Ty} {a₁ a₂ : Nat} {equal : Bool}
        (left : EvalExpr world calls locals lhs before (.ptr target a₁) middle)
        (right : EvalExpr world calls locals rhs middle (.ptr target a₂) after)
        (inBounds₁ : a₁ < after.length)
        (inBounds₂ : a₂ < after.length)
        (sound : equal = true → HeapValueEq after (.ptr target a₁) (.ptr target a₂)) :
        EvalExpr world calls locals (.ptrEq lhs rhs) before (.field (if equal then 1 else 0)) after
    | binary (left : EvalExpr world calls locals lhs before x middle)
        (right : EvalExpr world calls locals rhs middle y after)
        (operation : evalBinOp op x y = .ok result) :
        EvalExpr world calls locals (.binary op lhs rhs) before result after
    | call (arguments : EvalArgs world calls locals args before values middle)
        (callee : calls name values middle result after) :
        EvalExpr world calls locals (.call name args) before result after
    | matchValue (value : EvalExpr world calls locals expr before input middle)
        (selected : selectArm input arms = some (bindings, body))
        (branch : EvalExpr world calls (bindings ++ locals) body middle result after) :
        EvalExpr world calls locals (.matchValue expr arms) before result after

  inductive EvalArgs [Field F] [DecidableEq F] (world : Engine.World F) (calls : CallRelation F) :
      Environment F Nat → List (Aiur.Expr F) → Heap F → List (SourceValue F) → Heap F → Prop where
    | nil : EvalArgs world calls locals [] heap [] heap
    | cons (head : EvalExpr world calls locals expr before value middle)
        (tail : EvalArgs world calls locals exprs middle values after) :
        EvalArgs world calls locals (expr :: exprs) before (value :: values) after

end

variable [Field F] [DecidableEq F] {world : Engine.World F} {calls other : CallRelation F}

theorem EvalExpr.mapCalls
    (h : EvalExpr world calls locals expr before result after)
    (transfer : ∀ n args b v a, calls n args b v a → other n args b v a) :
    EvalExpr world other locals expr before result after := by
  induction h using EvalExpr.rec
    (motive_2 := fun ls es b vs a _ => EvalArgs world other ls es b vs a) with
  | literal => exact .literal
  | var h => exact .var h
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ h ih => exact .project ih h
  | letValue _ h _ ih1 ih2 => exact .letValue ih1 h ih2
  | store _ ih => exact .store ih
  | load _ h ih => exact .load ih h
  | hint _ h ih => exact .hint ih h
  | neg _ h ih => exact .neg ih h
  | assertEq _ _ h ih1 ih2 => exact .assertEq ih1 ih2 h
  | ptrEq _ _ h1 h2 s ih1 ih2 => exact .ptrEq ih1 ih2 h1 h2 s
  | binary _ _ h ih1 ih2 => exact .binary ih1 ih2 h
  | matchValue _ h _ ih1 ih2 => exact .matchValue ih1 h ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | call _ callee ih => exact .call ih (transfer _ _ _ _ _ callee)

theorem EvalExpr.close
    (h : EvalExpr world (Engine.EvalFn world) locals expr before result after) :
    Engine.EvalExpr world locals expr before result after := by
  induction h using EvalExpr.rec
    (motive_2 := fun ls es b vs a _ => Engine.EvalArgs world ls es b vs a) with
  | literal => exact .literal
  | var h => exact .var h
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ h ih => exact .project ih h
  | letValue _ h _ ih1 ih2 => exact .letValue ih1 h ih2
  | store _ ih => exact .store ih
  | load _ h ih => exact .load ih h
  | hint _ h ih => exact .hint ih h
  | neg _ h ih => exact .neg ih h
  | assertEq _ _ h ih1 ih2 => exact .assertEq ih1 ih2 h
  | ptrEq _ _ h1 h2 s ih1 ih2 => exact .ptrEq ih1 ih2 h1 h2 s
  | binary _ _ h ih1 ih2 => exact .binary ih1 ih2 h
  | matchValue _ h _ ih1 ih2 => exact .matchValue ih1 h ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | call _ callee ih => exact .call ih callee

theorem of_closed
    (h : Engine.EvalExpr world locals expr before result after) :
    EvalExpr world (Engine.EvalFn world) locals expr before result after := by
  induction h using Engine.EvalExpr.rec
    (motive_2 := fun ls es b vs a _ => EvalArgs world (Engine.EvalFn world) ls es b vs a)
    (motive_3 := fun _ _ _ _ _ _ => True) with
  | literal => exact .literal
  | var h => exact .var h
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ h ih => exact .project ih h
  | letValue _ h _ ih1 ih2 => exact .letValue ih1 h ih2
  | store _ ih => exact .store ih
  | load _ h ih => exact .load ih h
  | hint _ h ih => exact .hint ih h
  | neg _ h ih => exact .neg ih h
  | assertEq _ _ h ih1 ih2 => exact .assertEq ih1 ih2 h
  | ptrEq _ _ h1 h2 s ih1 ih2 => exact .ptrEq ih1 ih2 h1 h2 s
  | binary _ _ h ih1 ih2 => exact .binary ih1 ih2 h
  | matchValue _ h _ ih1 ih2 => exact .matchValue ih1 h ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | call _ callee ih _ => exact .call ih callee
  | intro => trivial

theorem closed_iff :
    EvalExpr world (Engine.EvalFn world) locals expr before result after ↔
      Engine.EvalExpr world locals expr before result after :=
  ⟨EvalExpr.close, of_closed⟩

/-- Call-depth-bounded core evaluation: at depth `0` no nested function calls occur
in the body; at depth `d + 1` every call inside the body evaluates within depth `d`. -/
def CoreEvalFnN (program : Aiur.Program F) : Nat → CallRelation F
  | 0, name, args, before, result, after =>
      ∃ locals expr, (Engine.World.ofProgram program).prepare name args = .ok (locals, expr) ∧
        EvalExpr (.ofProgram program) (fun _ _ _ _ _ => False) locals expr before result after
  | d + 1, name, args, before, result, after =>
      ∃ locals expr, (Engine.World.ofProgram program).prepare name args = .ok (locals, expr) ∧
        EvalExpr (.ofProgram program) (CoreEvalFnN program d) locals expr before result after

/-- Call-premise relation corresponding to `CoreEvalFnN` depth `d`:
`False` at `0`, and `CoreEvalFnN program d` at `d + 1`. -/
def CoreCallBound (program : Aiur.Program F) : Nat → CallRelation F
  | 0, _, _, _, _, _ => False
  | d + 1, name, args, before, result, after =>
      CoreEvalFnN program d name args before result after

theorem CoreEvalFnN.mono {program : Aiur.Program F} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    ∀ {name args before result after},
      CoreEvalFnN program d₁ name args before result after →
      CoreEvalFnN program d₂ name args before result after := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero => intro _ _ _ _ _ h; exact h
      | succ d₂ =>
          intro _ _ _ _ _ ⟨locals, expr, prep, body⟩
          exact ⟨locals, expr, prep, body.mapCalls fun _ _ _ _ _ h => False.elim h⟩
  | succ d₁ ih =>
      cases d₂ with
      | zero => omega
      | succ d₂ =>
          intro _ _ _ _ _ ⟨locals, expr, prep, body⟩
          exact ⟨locals, expr, prep,
            body.mapCalls fun _ _ _ _ _ h => ih (Nat.le_of_succ_le_succ hle) h⟩

theorem CoreCallBound.mono {program : Aiur.Program F} {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    ∀ {name args before result after},
      CoreCallBound program d₁ name args before result after →
      CoreCallBound program d₂ name args before result after := by
  cases d₁ with
  | zero => intro _ _ _ _ _ h; exact False.elim h
  | succ d₁ =>
      cases d₂ with
      | zero => omega
      | succ d₂ => intro _ _ _ _ _ h; exact CoreEvalFnN.mono (Nat.le_of_succ_le_succ hle) h

theorem CoreEvalFnN.toEngineEvalFn {program : Aiur.Program F} :
    ∀ {d name args before result after},
      CoreEvalFnN program d name args before result after →
      Engine.EvalFn (.ofProgram program) name args before result after
  | 0, _, _, _, _, _, ⟨_, _, prep, body⟩ =>
      .intro prep (body.mapCalls fun _ _ _ _ _ h => False.elim h).close
  | _ + 1, _, _, _, _, _, ⟨_, _, prep, body⟩ =>
      .intro prep (body.mapCalls fun _ _ _ _ _ h => CoreEvalFnN.toEngineEvalFn h).close

theorem constant_evaluates {locals : Environment F Nat} {heap : Heap F} (constant : Constant F) :
    EvalExpr world calls locals constant.toExpr heap constant.toValue heap := by
  have children (items : List (Constant F))
      (smaller : ∀ item ∈ items, sizeOf item < sizeOf constant) :
      EvalArgs world calls locals (items.map Constant.toExpr) heap
        (items.map (Value.mapAddress Empty.elim)) heap := by
    induction items with
    | nil => exact .nil
    | cons item items ih =>
        exact .cons (constant_evaluates item) (ih (fun x hx => smaller x (by simp [hx])))
  cases constant with
  | field =>
      simpa [Constant.toExpr, Constant.toValue, Value.mapAddress] using
        (@EvalExpr.literal F _ _ world calls locals _ heap)
  | ptr _ address => exact Empty.elim address
  | tuple items =>
      simpa only [Constant.toExpr, Constant.toValue, Value.mapAddress] using
        EvalExpr.tuple (children items (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega))
  | construct _ _ items =>
      simpa only [Constant.toExpr, Constant.toValue, Value.mapAddress] using
        EvalExpr.construct (children items (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega))
termination_by sizeOf constant
decreasing_by exact smaller _ (by simp)

end OpenCore
end Aiur.Generic

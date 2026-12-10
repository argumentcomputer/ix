import Aiur.Eval
import Aiur.Semantics

namespace Aiur.Generic.Engine

/-- An open runtime resolves calls on demand. The expression language and all
heap operations are the same as in the monomorphic core. -/
structure World (F : Type) where
  prepare : String → List (SourceValue F) → Except EvalError (Environment F Nat × Aiur.Expr F)
  typed : Aiur.Ty → Constant F → Bool

abbrev HintProvider (w : World F) := String → SourceValue F → (type : Aiur.Ty) →
  Except HintError { value : Constant F // w.typed type value = true }

def unavailable : HintProvider w := fun _ _ _ => .error .unavailable

def World.ofProgram [DecidableEq F] (p : Aiur.Program F) : World F :=
  ⟨prepareCall p, fun t v => v.hasType p.enums t⟩

/-- Eager evaluation threads the allocation heap through operands and internal calls. -/
def evalExprWith [Field F] [DecidableEq F] (world : World F) (hints : HintProvider world)
    (locals : Environment F Nat) : Nat → Expr F → Evaluation F (SourceValue F)
  | 0, _ => throw .outOfFuel
  | fuel + 1, expr => do
      match expr with
      | .literal value => return .field value
      | .var name =>
          let some (_, value) := locals.find? (·.1 == name) | throw (.unboundVariable name)
          return value
      | .tuple items => return .tuple (← items.mapM (evalExprWith world hints locals fuel))
      | .construct name ctor args =>
          return .construct name ctor (← args.mapM (evalExprWith world hints locals fuel))
      | .project value index => liftM (projectValue (← evalExprWith world hints locals fuel value) index)
      | .letValue pattern value body =>
          let value ← evalExprWith world hints locals fuel value
          let some bindings := pattern.bindings value | throw .patternMismatch
          evalExprWith world hints (bindings ++ locals) fuel body
      | .store value =>
          let value ← evalExprWith world hints locals fuel value
          let heap ← get
          set (heap ++ [value])
          return .ptr value.type heap.length
      | .load pointer =>
          let pointer ← evalExprWith world hints locals fuel pointer
          liftM (loadValue (← get) pointer)
      | .hint type key channel =>
          let key ← evalExprWith world hints locals fuel key
          let value ← liftM ((hints channel key type).mapError EvalError.hint)
          return value.val.toValue
      | .neg value => liftM (evalNeg (← evalExprWith world hints locals fuel value))
      | .assertEq op left right =>
          liftM (evalAssertEq op (← evalExprWith world hints locals fuel left) (← evalExprWith world hints locals fuel right))
      | .ptrEq left right =>
          let lv ← evalExprWith world hints locals fuel left
          let rv ← evalExprWith world hints locals fuel right
          liftM (evalPtrEq (← get) lv rv)
      | .binary op left right =>
          liftM (evalBinOp op (← evalExprWith world hints locals fuel left) (← evalExprWith world hints locals fuel right))
      | .call name args =>
          let values ← args.mapM (evalExprWith world hints locals fuel)
          let (bindings, body) ← liftM (world.prepare name values)
          evalExprWith world hints bindings fuel body
      | .matchValue scrutinee arms =>
          let value ← evalExprWith world hints locals fuel scrutinee
          let some (bindings, body) := selectArm value arms | throw .noMatchingArm
          evalExprWith world hints (bindings ++ locals) fuel body

mutual
  /-- Finite source evaluation threads a fresh-allocation heap, with no fuel. -/
  inductive EvalExpr [Field F] [DecidableEq F] (world : World F) :
      Environment F Nat → Expr F → Heap F → SourceValue F → Heap F → Prop where
    | literal : EvalExpr world locals (.literal value) heap (.field value) heap
    | var (lookup : locals.find? (·.1 == name) = some (name, value)) :
        EvalExpr world locals (.var name) heap value heap
    | tuple (items : EvalArgs world locals exprs before values after) :
        EvalExpr world locals (.tuple exprs) before (.tuple values) after
    | construct (items : EvalArgs world locals exprs before values after) :
        EvalExpr world locals (.construct name ctor exprs) before (.construct name ctor values) after
    | project (value : EvalExpr world locals expr before input after)
        (projected : projectValue input index = .ok result) :
        EvalExpr world locals (.project expr index) before result after
    | letValue (value : EvalExpr world locals expr before input middle)
        (matched : pattern.bindings input = some bindings)
        (body : EvalExpr world (bindings ++ locals) rest middle result after) :
        EvalExpr world locals (.letValue pattern expr rest) before result after
    | store (value : EvalExpr world locals expr before input middle) :
        EvalExpr world locals (.store expr) before (.ptr input.type middle.length) (middle ++ [input])
    | load (pointer : EvalExpr world locals expr before input after)
        (loaded : loadValue after input = .ok result) :
        EvalExpr world locals (.load expr) before result after
    | hint (key : EvalExpr world locals expr before input after)
        {value : Constant F} (typed : world.typed type value = true) :
        EvalExpr world locals (.hint type expr channel) before value.toValue after
    | neg (value : EvalExpr world locals expr before input after)
        (operation : evalNeg input = .ok result) :
        EvalExpr world locals (.neg expr) before result after
    | assertEq (left : EvalExpr world locals lhs before x middle)
        (right : EvalExpr world locals rhs middle y after)
        (operation : evalAssertEq op x y = .ok result) :
        EvalExpr world locals (.assertEq op lhs rhs) before result after
    | ptrEq {target : Aiur.Ty} {a₁ a₂ : Nat} {equal : Bool}
        (left : EvalExpr world locals lhs before (.ptr target a₁) middle)
        (right : EvalExpr world locals rhs middle (.ptr target a₂) after)
        (inBounds₁ : a₁ < after.length)
        (inBounds₂ : a₂ < after.length)
        (sound : equal = true → HeapValueEq after (.ptr target a₁) (.ptr target a₂)) :
        EvalExpr world locals (.ptrEq lhs rhs) before (.field (if equal then 1 else 0)) after
    | binary (left : EvalExpr world locals lhs before x middle)
        (right : EvalExpr world locals rhs middle y after)
        (operation : evalBinOp op x y = .ok result) :
        EvalExpr world locals (.binary op lhs rhs) before result after
    | call (arguments : EvalArgs world locals args before values middle)
        (callee : EvalFn world name values middle result after) :
        EvalExpr world locals (.call name args) before result after
    | matchValue (value : EvalExpr world locals expr before input middle)
        (selected : selectArm input arms = some (bindings, body))
        (branch : EvalExpr world (bindings ++ locals) body middle result after) :
        EvalExpr world locals (.matchValue expr arms) before result after

  inductive EvalArgs [Field F] [DecidableEq F] (world : World F) :
      Environment F Nat → List (Expr F) → Heap F → List (SourceValue F) → Heap F → Prop where
    | nil : EvalArgs world locals [] heap [] heap
    | cons (head : EvalExpr world locals expr before value middle)
        (tail : EvalArgs world locals exprs middle values after) :
        EvalArgs world locals (expr :: exprs) before (value :: values) after

  /-- Internal calls share the caller's heap and may receive pointers. -/
  inductive EvalFn [Field F] [DecidableEq F] (world : World F) :
      String → List (SourceValue F) → Heap F → SourceValue F → Heap F → Prop where
    | intro (prepared : world.prepare name args = .ok (locals, expr))
        (body : EvalExpr world locals expr before result after) :
        EvalFn world name args before result after
end

variable {F : Type} {world : World F} {hints : HintProvider world}

end Aiur.Generic.Engine

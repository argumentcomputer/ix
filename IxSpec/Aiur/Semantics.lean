import Aiur.Eval

namespace Aiur

/-- Structural value equivalence unfolding pointers through an immutable heap.
Two pointers are `HeapValueEq` when they refer to cells of the same type whose
contents are themselves `HeapValueEq`. Used for the one-way-sound `ptr_eq`
semantics (`equal = true → HeapValueEq`). -/
inductive HeapValueEq (heap : Heap F) : SourceValue F → SourceValue F → Prop where
  | refl (v : SourceValue F) : HeapValueEq heap v v
  | tuple (items : List.Forall₂ (HeapValueEq heap) xs ys) :
      HeapValueEq heap (.tuple xs) (.tuple ys)
  | construct (items : List.Forall₂ (HeapValueEq heap) xs ys) :
      HeapValueEq heap (.construct name ctor xs) (.construct name ctor ys)
  | ptr {target : Ty} {s₁ s₂ : SourceValue F} {a₁ a₂ : Nat}
      (h₁ : heap[a₁]? = some s₁) (h₂ : heap[a₂]? = some s₂)
      (ht₁ : s₁.type = target) (ht₂ : s₂.type = target)
      (contents : HeapValueEq heap s₁ s₂) :
      HeapValueEq heap (.ptr target a₁) (.ptr target a₂)

mutual
  /-- Finite source evaluation threads a fresh-allocation heap, with no fuel. -/
  inductive EvalExpr [Field F] [DecidableEq F] (program : Program F) :
      Environment F Nat → Expr F → Heap F → SourceValue F → Heap F → Prop where
    | literal : EvalExpr program locals (.literal value) heap (.field value) heap
    | var (lookup : locals.find? (·.1 == name) = some (name, value)) :
        EvalExpr program locals (.var name) heap value heap
    | tuple (items : EvalArgs program locals exprs before values after) :
        EvalExpr program locals (.tuple exprs) before (.tuple values) after
    | construct (items : EvalArgs program locals exprs before values after) :
        EvalExpr program locals (.construct name ctor exprs) before (.construct name ctor values) after
    | project (value : EvalExpr program locals expr before input after)
        (projected : projectValue input index = .ok result) :
        EvalExpr program locals (.project expr index) before result after
    | letValue (value : EvalExpr program locals expr before input middle)
        (matched : pattern.bindings input = some bindings)
        (body : EvalExpr program (bindings ++ locals) rest middle result after) :
        EvalExpr program locals (.letValue pattern expr rest) before result after
    | store (value : EvalExpr program locals expr before input middle) :
        EvalExpr program locals (.store expr) before (.ptr input.type middle.length) (middle ++ [input])
    | load (pointer : EvalExpr program locals expr before input after)
        (loaded : loadValue after input = .ok result) :
        EvalExpr program locals (.load expr) before result after
    | hint (key : EvalExpr program locals expr before input after)
        {value : Constant F} (typed : value.WellTyped program.enums type) :
        EvalExpr program locals (.hint type expr channel) before value.toValue after
    | neg (value : EvalExpr program locals expr before input after)
        (operation : evalNeg input = .ok result) :
        EvalExpr program locals (.neg expr) before result after
    | assertEq (left : EvalExpr program locals lhs before x middle)
        (right : EvalExpr program locals rhs middle y after)
        (operation : evalAssertEq op x y = .ok result) :
        EvalExpr program locals (.assertEq op lhs rhs) before result after
    | ptrEq {target : Ty} {a₁ a₂ : Nat} {equal : Bool}
        (left : EvalExpr program locals lhs before (.ptr target a₁) middle)
        (right : EvalExpr program locals rhs middle (.ptr target a₂) after)
        (inBounds₁ : a₁ < after.length)
        (inBounds₂ : a₂ < after.length)
        (sound : equal = true → HeapValueEq after (.ptr target a₁) (.ptr target a₂)) :
        EvalExpr program locals (.ptrEq lhs rhs) before (.field (if equal then 1 else 0)) after
    | binary (left : EvalExpr program locals lhs before x middle)
        (right : EvalExpr program locals rhs middle y after)
        (operation : evalBinOp op x y = .ok result) :
        EvalExpr program locals (.binary op lhs rhs) before result after
    | call (arguments : EvalArgs program locals args before values middle)
        (callee : EvalFn program name values middle result after) :
        EvalExpr program locals (.call name args) before result after
    | matchValue (value : EvalExpr program locals expr before input middle)
        (selected : selectArm input arms = some (bindings, body))
        (branch : EvalExpr program (bindings ++ locals) body middle result after) :
        EvalExpr program locals (.matchValue expr arms) before result after

  inductive EvalArgs [Field F] [DecidableEq F] (program : Program F) :
      Environment F Nat → List (Expr F) → Heap F → List (SourceValue F) → Heap F → Prop where
    | nil : EvalArgs program locals [] heap [] heap
    | cons (head : EvalExpr program locals expr before value middle)
        (tail : EvalArgs program locals exprs middle values after) :
        EvalArgs program locals (expr :: exprs) before (value :: values) after

  /-- Internal calls share the caller's heap and may receive pointers. -/
  inductive EvalFn [Field F] [DecidableEq F] (program : Program F) :
      String → List (SourceValue F) → Heap F → SourceValue F → Heap F → Prop where
    | intro (prepared : prepareCall program name args = .ok (locals, expr))
        (body : EvalExpr program locals expr before result after) :
        EvalFn program name args before result after
end

mutual
  /-- Exact-address big-step evaluation: identical to `EvalExpr` except that every
  `ptr_eq` step returns `1` iff the two heap addresses are literally equal (matching
  the reference evaluator `evalExprWith` and `ROM.ofHeap` completeness). -/
  inductive ExactEvalExpr [Field F] [DecidableEq F] (program : Program F) :
      Environment F Nat → Expr F → Heap F → SourceValue F → Heap F → Prop where
    | literal : ExactEvalExpr program locals (.literal value) heap (.field value) heap
    | var (found : locals.find? (·.1 == name) = some (name, value)) :
        ExactEvalExpr program locals (.var name) heap value heap
    | tuple (items : ExactEvalArgs program locals exprs before values after) :
        ExactEvalExpr program locals (.tuple exprs) before (.tuple values) after
    | construct (items : ExactEvalArgs program locals exprs before values after) :
        ExactEvalExpr program locals (.construct name ctor exprs) before (.construct name ctor values) after
    | project (value : ExactEvalExpr program locals expr before input after)
        (projected : projectValue input index = .ok result) :
        ExactEvalExpr program locals (.project expr index) before result after
    | letValue (value : ExactEvalExpr program locals expr before input middle)
        (matched : pattern.bindings input = some bindings)
        (body : ExactEvalExpr program (bindings ++ locals) rest middle result after) :
        ExactEvalExpr program locals (.letValue pattern expr rest) before result after
    | store (value : ExactEvalExpr program locals expr before input middle) :
        ExactEvalExpr program locals (.store expr) before (.ptr input.type middle.length) (middle ++ [input])
    | load (pointer : ExactEvalExpr program locals expr before input after)
        (loaded : loadValue after input = .ok result) :
        ExactEvalExpr program locals (.load expr) before result after
    | neg (value : ExactEvalExpr program locals expr before input after)
        (negated : evalNeg input = .ok result) :
        ExactEvalExpr program locals (.neg expr) before result after
    | hint (key : ExactEvalExpr program locals keyExpr before keyValue after)
        {value : Constant F} (typed : value.WellTyped program.enums type) :
        ExactEvalExpr program locals (.hint type keyExpr channel) before value.toValue after
    | assertEq (left : ExactEvalExpr program locals lhs before leftValue middle)
        (right : ExactEvalExpr program locals rhs middle rightValue after)
        (equal : evalAssertEq op leftValue rightValue = .ok result) :
        ExactEvalExpr program locals (.assertEq op lhs rhs) before result after
    | ptrEq {target : Ty} {a₁ a₂ : Nat}
        (left : ExactEvalExpr program locals lhs before (.ptr target a₁) middle)
        (right : ExactEvalExpr program locals rhs middle (.ptr target a₂) after)
        (inBounds₁ : a₁ < after.length) (inBounds₂ : a₂ < after.length) :
        ExactEvalExpr program locals (.ptrEq lhs rhs) before (.field (if a₁ = a₂ then 1 else 0)) after
    | binary (left : ExactEvalExpr program locals lhs before leftValue middle)
        (right : ExactEvalExpr program locals rhs middle rightValue after)
        (computed : evalBinOp op leftValue rightValue = .ok result) :
        ExactEvalExpr program locals (.binary op lhs rhs) before result after
    | call (arguments : ExactEvalArgs program locals args before values middle)
        (callee : ExactEvalFn program name values middle result after) :
        ExactEvalExpr program locals (.call name args) before result after
    | matchValue (value : ExactEvalExpr program locals expr before input middle)
        (selected : selectArm input arms = some (bindings, body))
        (branch : ExactEvalExpr program (bindings ++ locals) body middle result after) :
        ExactEvalExpr program locals (.matchValue expr arms) before result after

  inductive ExactEvalArgs [Field F] [DecidableEq F] (program : Program F) :
      Environment F Nat → List (Expr F) → Heap F → List (SourceValue F) → Heap F → Prop where
    | nil : ExactEvalArgs program locals [] heap [] heap
    | cons (head : ExactEvalExpr program locals expr before value middle)
        (tail : ExactEvalArgs program locals exprs middle values after) :
        ExactEvalArgs program locals (expr :: exprs) before (value :: values) after

  inductive ExactEvalFn [Field F] [DecidableEq F] (program : Program F) :
      String → List (SourceValue F) → Heap F → SourceValue F → Heap F → Prop where
    | intro (prepared : prepareCall program name args = .ok (locals, expr))
        (body : ExactEvalExpr program locals expr before result after) :
        ExactEvalFn program name args before result after
end

/-- Public entry calls start with an empty heap and well-formed arguments of pointer-free types. -/
def EvalCall [Field F] [DecidableEq F] (program : Program F)
    (name : String) (args : List (SourceValue F)) (result : SourceValue F) : Prop :=
  checkEntry program name = .ok () ∧ ∃ heap, EvalFn program name args [] result heap

end Aiur

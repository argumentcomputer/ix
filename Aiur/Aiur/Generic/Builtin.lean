import Aiur.Generic.AST
import Aiur.Semantics

namespace Aiur.Generic

/-- Type annotations have no runtime test. Debug output is executor-only;
evaluating its arguments is part of the ordinary source semantics. -/
def Builtin.apply [DecidableEq F] (op : Builtin) (values : List (SourceValue F)) : Except EvalError (SourceValue F) :=
  match op with
  | .ascribe _ => match values with
    | [value] => .ok value
    | _ => .error (.arityMismatch "type annotation" 1 values.length)
  | .debug _ => .ok (.tuple [])
  | .assertEq message => match values with
    | [left, right] => evalAssertEq message left right
    | _ => .error (.arityMismatch "assert_eq!" 2 values.length)
  | .ptrEq => .error .expectedPointer

/-- Heap-aware deterministic builtin execution used by the reference interpreter.
For `ptrEq`, compares pointer addresses in bounds via `evalPtrEq`; for all other
builtins, delegates directly to `Builtin.apply`. -/
def Builtin.applyWithHeap [Field F] [DecidableEq F] (heap : Heap F) (op : Builtin)
    (values : List (SourceValue F)) : Except EvalError (SourceValue F) :=
  match op with
  | .ptrEq => match values with
    | [left, right] => evalPtrEq heap left right
    | _ => .error (.arityMismatch "ptr_eq" 2 values.length)
  | _ => op.apply values

/-- Relational semantics for `Builtin.ptrEq`, mirroring core `Aiur.EvalExpr.ptrEq`:
both arguments must be in-bounds pointers of the same target type, returning `1`
(implying `HeapValueEq heap left right`) or `0`. -/
abbrev Builtin.ptrEqEval [Field F] [DecidableEq F] (heap : Heap F)
    (values : List (SourceValue F)) (result : SourceValue F) : Prop :=
  match values with
  | [.ptr target₁ a₁, .ptr target₂ a₂] =>
    target₁ = target₂ ∧
    a₁ < heap.length ∧
    a₂ < heap.length ∧
    ∃ equal : Bool,
      result = .field (if equal then 1 else 0) ∧
      (equal = true → HeapValueEq heap (.ptr target₁ a₁) (.ptr target₁ a₂))
  | _ => False

/-- Authoritative relational semantics for generic builtins.
Defined via `Builtin.rec` so that concrete non-`ptrEq` builtins iota-reduce
directly to `op.apply values = .ok result` even under `simp only [Builtin.apply]`. -/
abbrev Builtin.eval [Field F] [DecidableEq F] (heap : Heap F) (op : Builtin)
    (values : List (SourceValue F)) (result : SourceValue F) : Prop :=
  Builtin.rec (motive := fun _ => Prop)
    (fun t => (Builtin.ascribe t).apply values = .ok result)
    (fun l => (Builtin.debug l).apply values = .ok result)
    (fun a => (Builtin.assertEq a).apply values = .ok result)
    (Builtin.ptrEqEval heap values result)
    op

@[simp] theorem Builtin.apply_subst [DecidableEq F] (op : Builtin) (types) (values : List (SourceValue F)) :
    (op.subst types).apply values = op.apply values := by cases op <;> rfl

@[simp] theorem Builtin.eval_subst [Field F] [DecidableEq F] (heap : Heap F) (op : Builtin)
    (types) (values : List (SourceValue F)) (result : SourceValue F) :
    (op.subst types).eval heap values result ↔ op.eval heap values result := by
  cases op <;> rfl

theorem Builtin.eval_of_applyWithHeap [Field F] [DecidableEq F] {heap : Heap F} {op : Builtin}
    {values : List (SourceValue F)} {result : SourceValue F}
    (h : op.applyWithHeap heap values = .ok result) :
    op.eval heap values result := by
  cases op with
  | ascribe _ | debug _ | assertEq _ => exact h
  | ptrEq =>
    cases values with
    | nil => simp [Builtin.applyWithHeap] at h
    | cons lv rest =>
      cases rest with
      | nil => simp [Builtin.applyWithHeap] at h
      | cons rv rest =>
        cases rest with
        | cons _ _ => simp [Builtin.applyWithHeap] at h
        | nil =>
          simp only [Builtin.applyWithHeap] at h
          obtain ⟨target, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := evalPtrEq_ok.mp h
          refine ⟨rfl, h1, h2, decide (a₁ = a₂), ?_, fun heq => ?_⟩
          · by_cases hEq : a₁ = a₂ <;> simp [hEq]
          · have hEq := of_decide_eq_true heq; subst hEq; exact .refl _

end Aiur.Generic

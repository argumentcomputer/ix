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

end Aiur.Generic

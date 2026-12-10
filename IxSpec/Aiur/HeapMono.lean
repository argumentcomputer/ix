import Aiur.Memory.Encoding
import Aiur.Memory.Representation
import Aiur.Generic.SourceSemantics

/-!
# Heap Monotonicity for Concrete and Generic Source Semantics

In `Aiur`, heap memory is append-only (`store` appends a single cell to the end
of `Heap F` and returns `.ptr input.type middle.length`). Consequently:
1. Every concrete (`Aiur.EvalExpr`, `Aiur.EvalArgs`, `Aiur.EvalFn`) and generic
   (`Generic.SourceSemantics.EvalExpr`, `EvalArgs`, `EvalFn`, `EvalExit`,
   `EvalArgsExit`) evaluation satisfies `Heap.Extends before after`.
2. Any representation predicate built from constants, conjunctions,
   disjunctions, quantifiers, pointer dereferences (`h[addr]? = some v`),
   and inductive heap data structures (linked lists, binary trees) is
   monotone with respect to `Heap.Extends` (`HeapMono`).
-/

namespace Aiur

variable {F : Type}

/-! ### 1. `Heap.Extends` and Basic Properties -/

/-- `Heap.Extends h₁ h₂` holds when `h₂` is obtained by appending zero or more
newly allocated cells to `h₁`. -/
def Heap.Extends (h₁ h₂ : Heap F) : Prop :=
  ∃ s : Heap F, h₂ = h₁ ++ s

namespace Heap.Extends

end Heap.Extends

/-! ### 2. Concrete Evaluation Heap Monotonicity (`Aiur.Semantics`) -/

/-! ### 3. Generic Source Evaluation Heap Monotonicity (`Aiur.Generic.SourceSemantics`) -/

namespace Generic.SourceSemantics

variable [Field F] [DecidableEq F] {world : World F}

abbrev EvalList := @EvalArgs
abbrev EvalFields := @EvalArgs
abbrev EvalPath := @EvalArgs

end Generic.SourceSemantics

/-! ### 4. `HeapMono` Predicate Combinators and Inductive Heap Structures -/

/-- A heap-indexed predicate `P : Heap F → α → Prop` is monotone (`HeapMono P`) if
extending the heap preserves `P`. -/
def HeapMono {α : Type _} (P : Heap F → α → Prop) : Prop :=
  ∀ ⦃h₁ h₂ : Heap F⦄ ⦃x : α⦄, Heap.Extends h₁ h₂ → P h₁ x → P h₂ x

/-- A binary heap-indexed relation `R : Heap F → α → β → Prop` (such as a representation
relation between a mathematical value `x : α` and a `SourceValue F` `v : β`) is
monotone (`HeapMono₂ R`) if extending the heap preserves `R`. -/
def HeapMono₂ {α β : Type _} (R : Heap F → α → β → Prop) : Prop :=
  ∀ ⦃h₁ h₂ : Heap F⦄ ⦃x : α⦄ ⦃y : β⦄, Heap.Extends h₁ h₂ → R h₁ x y → R h₂ x y

namespace HeapMono

variable {α β : Type _}

end HeapMono

/-- Pointer dereference combinator: `ptr` is a pointer of type `ty` whose heap cell
satisfies `P`. -/
def DerefTyped (ty : Ty) (P : Heap F → SourceValue F → Prop)
    (h : Heap F) (ptr : SourceValue F) : Prop :=
  ∃ addr v, ptr = .ptr ty addr ∧ h[addr]? = some v ∧ P h v

/-- Untyped pointer dereference combinator: `ptr` is a pointer (of some type `ty`)
whose heap cell satisfies `P`. -/
def Deref (P : Heap F → SourceValue F → Prop)
    (h : Heap F) (ptr : SourceValue F) : Prop :=
  ∃ ty addr v, ptr = .ptr ty addr ∧ h[addr]? = some v ∧ P h v

/-- Inductive heap-allocated linked list representation for any nominal node enum `enumName`
with constructors `nilCtor` (`Nil`) and `consCtor` (`Cons(head, tail)`). -/
inductive RepLinkedList {α : Type _} (enumName nilCtor consCtor : String)
    (R : Heap F → α → SourceValue F → Prop) (h : Heap F) :
    List α → SourceValue F → Prop where
  | nil {addr : Nat}
      (cell : h[addr]? = some (.construct enumName nilCtor [])) :
      RepLinkedList enumName nilCtor consCtor R h [] (.ptr (.enum enumName) addr)
  | cons {x : α} {xs : List α} {addr : Nat} {headVal tailPtr : SourceValue F}
      (cell : h[addr]? = some (.construct enumName consCtor [headVal, tailPtr]))
      (headRep : R h x headVal)
      (tailRep : RepLinkedList enumName nilCtor consCtor R h xs tailPtr) :
      RepLinkedList enumName nilCtor consCtor R h (x :: xs) (.ptr (.enum enumName) addr)

/-- Inductive binary tree for heap-allocated tree structures. -/
inductive BinaryTree (α : Type _) where
  | leaf : BinaryTree α
  | branch (label : α) (left right : BinaryTree α) : BinaryTree α
  deriving Repr, DecidableEq

/-- Inductive heap-allocated binary tree representation for a nominal tree enum `enumName`
with constructors `leafCtor` and `branchCtor(label, left, right)`. -/
inductive RepBinaryTree {α : Type _} (enumName leafCtor branchCtor : String)
    (R : Heap F → α → SourceValue F → Prop) (h : Heap F) :
    BinaryTree α → SourceValue F → Prop where
  | leaf {addr : Nat}
      (cell : h[addr]? = some (.construct enumName leafCtor [])) :
      RepBinaryTree enumName leafCtor branchCtor R h .leaf (.ptr (.enum enumName) addr)
  | branch {x : α} {l r : BinaryTree α} {addr : Nat} {val leftPtr rightPtr : SourceValue F}
      (cell : h[addr]? = some (.construct enumName branchCtor [val, leftPtr, rightPtr]))
      (labelRep : R h x val)
      (leftRep : RepBinaryTree enumName leafCtor branchCtor R h l leftPtr)
      (rightRep : RepBinaryTree enumName leafCtor branchCtor R h r rightPtr) :
      RepBinaryTree enumName leafCtor branchCtor R h (.branch x l r) (.ptr (.enum enumName) addr)

end Aiur

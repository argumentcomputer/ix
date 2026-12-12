import Aiur.Generic.SourceSemantics
import Aiur.Library.List.Correctness
import Aiur.Library.U32.Goldilocks

/-! # Generic source-semantics helpers for `Aiur.Library.List.RepList`

Neutral list-cell loading, storing, and Goldilocks counter-predecessor lemmas factored out
of `IxVMRefinement.Lib.Lists` so neutral refinement suites (`Refine.Pcs.OpenLib`, etc.)
can reason about `RepList` derivations without importing `IxVMRefinement`. -/

set_option autoImplicit false

namespace Aiur.Library.List.SourceSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library Aiur.Library.List

section GenericList
variable {F : Type}

theorem load_enum_cell {enumName : String} {heap : Heap F} {addr : Nat}
    {c : String} {xs : _root_.List (SourceValue F)}
    (cell : heap[addr]? = some (.construct enumName c xs)) :
    loadValue heap (.ptr (.enum enumName) addr) = .ok (.construct enumName c xs) := by
  simp [loadValue, cell, Value.type, bind, Except.bind, pure, Except.pure]

section
variable {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}

/-- A list whose cell loads as `Nil` is empty. -/
theorem rep_nil_of_load {h : Heap F} {xs : _root_.List α} {p : SourceValue F}
    (rep : RepList en R h xs p) (hl : loadValue h p = .ok (.construct en "Nil" [])) :
    xs = [] := by
  cases rep with
  | nil _ => rfl
  | cons cell _ _ =>
    rw [load_enum_cell cell] at hl
    injection hl with hv; injection hv with _ hc _
    exact absurd hc (by decide)

/-- A list whose cell loads as `Cons(x, y)`: its head is represented by `x`, its tail by `y`. -/
theorem rep_cons_of_load {h : Heap F} {xs : _root_.List α} {p x y : SourceValue F}
    (rep : RepList en R h xs p) (hl : loadValue h p = .ok (.construct en "Cons" [x, y])) :
    ∃ z zs, xs = z :: zs ∧ R h z x ∧ RepList en R h zs y := by
  cases rep with
  | nil cell =>
    rw [load_enum_cell cell] at hl
    injection hl with hv; injection hv with _ hc _
    exact absurd hc (by decide)
  | cons cell rh rt =>
    rw [load_enum_cell cell] at hl
    injection hl with hv; injection hv with _ _ hargs
    injection hargs with hx hrest; injection hrest with hy _
    subst hx hy
    exact ⟨_, _, rfl, rh, rt⟩

/-- A `Cons` cell stored at the end of the heap represents the list with one more head. -/
theorem rep_store_cons (hR : HeapMono₂ R) {h : Heap F} {x : α} {xs : _root_.List α}
    {v p : SourceValue F} (hx : R h x v) (hxs : RepList en R h xs p) :
    RepList en R (h ++ [.construct en "Cons" [v, p]]) (x :: xs) (.ptr (.enum en) h.length) := by
  have ext : Heap.Extends h (h ++ [.construct en "Cons" [v, p]]) := Heap.Extends.snoc h _
  exact .cons (by simp) (hR ext hx) (RepLinkedList.mono hR ext hxs)

/-- A `Nil` cell stored at the end of the heap represents the empty list. -/
theorem rep_store_nil (h : Heap F) :
    RepList en R (h ++ [.construct en "Nil" []]) [] (.ptr (.enum en) h.length) :=
  .nil (by simp)

end
end GenericList

/-- **The counter's predecessor**: in the Goldilocks field, `n ≠ 0` has `(n - 1).val + 1 = n.val`. -/
theorem val_sub_one {n : Aiur.Library.U32.Goldilocks.F} (hn : n ≠ 0) :
    (n - 1).val + 1 = n.val := by
  have hv : n.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  have hsum : (n - 1) + 1 = n := sub_add_cancel n 1
  have key := congrArg ZMod.val hsum
  rw [ZMod.val_add, ZMod.val_one] at key
  have hlt := ZMod.val_lt (n - 1)
  by_cases h : (n - 1).val + 1 < Aiur.Library.U32.Goldilocks.modulus
  · rw [Nat.mod_eq_of_lt h] at key
    omega
  · have heq : (n - 1).val + 1 = Aiur.Library.U32.Goldilocks.modulus := by omega
    rw [heq, Nat.mod_self] at key
    omega

theorem sub_one_inv {F : Type} [Field F] [DecidableEq F] {n : F} {v : SourceValue F}
    (op : evalBinOp .sub (.field n : SourceValue F) (.field 1) = .ok v) :
    v = .field (n - 1) := by
  simp only [evalBinOp, Except.ok.injEq] at op
  exact op.symm

end Aiur.Library.List.SourceSpec

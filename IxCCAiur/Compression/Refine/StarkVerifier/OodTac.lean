import IxCCAiur.Compression.Refine.StarkVerifier.OodRep
import IxVMRefinement.Ingress.Prim
import IxVMRefinement.Ingress.Stream

/-! # Stepping through straight-line derivations (`Refine.StarkVerifier`)

The path lemmas of a straight-line function (`MultiStarkSource.Aggregate.Obs.«f».obs`) list one
recorded call per callee, in evaluation order. The refinement of such a function replaces each
callee derivation by its contract, in any order in which the arguments are known.

* `on_hyp tac` runs `tac` on the first hypothesis for which it succeeds; the hypothesis is
  available to `tac` as `ohh`, and removed from the context under its own name.
* `ext_step` applies one contract of the cubic extension arithmetic (`Refine.Pcs`) or of the
  base field (`MultiStarkSource.Aggregate.Field`), or evaluates one projection of a triple.
* `ext_walk` repeats `ext_step`.

The field values of the mirror's naturals are rewritten by `castF_…`: casting into the field
commutes with the mirror's operations. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)

open Lean Elab Tactic Meta in
/-- Run `tac` on the first propositional hypothesis on which it succeeds, bound as `ohh`. -/
elab "on_hyp " tac:tacticSeq : tactic => withMainContext do
  let ohh := mkIdent `ohh
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless (← isProp d.type) do continue
    let s ← saveState
    try
      let stx ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| have $ohh := $stx))
      evalTactic (← `(tactic| clear $stx))
      Term.withoutErrToSorry <| withoutRecover <| evalTactic tac
      return
    catch _ => s.restore
  throwError "on_hyp: no hypothesis applies"

/-! ## Casts of the mirror's operations -/

theorem castF_glAdd (a b : Nat) : ((glAdd a b : Nat) : F) = (a : F) + (b : F) :=
  WireBridge.cast_glAdd a b

theorem castF_glSub (a b : Nat) : ((glSub a b : Nat) : F) = (a : F) - (b : F) :=
  WireBridge.cast_glSub a b

theorem castF_glMul (a b : Nat) : ((glMul a b : Nat) : F) = (a : F) * (b : F) :=
  WireBridge.cast_glMul a b

theorem castF_glInv (a : Nat) : ((glInv a : Nat) : F) = (a : F)⁻¹ :=
  WireBridge.cast_glInv a

theorem castF_glPow2 (k : Nat) : ((glPow2 k : Nat) : F) = (2 : F) ^ k :=
  WireBridge.cast_glPow2 k

theorem castF_zero_iff (a : Nat) : (a : F) = 0 ↔ a % glPrime = 0 :=
  WireBridge.cast_zero_iff a

/-! ## Constant triples -/

theorem extV_one : extV extOne = .tuple [.field 1, .field 0, .field 0] := by
  simp [extV, extOne]

theorem extV_zero : extV extZero = .tuple [.field 0, .field 0, .field 0] := by
  simp [extV, extZero]

theorem extV_ofBase (c : Nat) :
    extV (extOfBase c) = .tuple [.field (c : F), .field 0, .field 0] := by
  simp [extV, extOfBase]

theorem projectValue_extV (e : ExtGl) :
    projectValue (extV e) 0 = .ok (natV e.c0) ∧ projectValue (extV e) 1 = .ok (natV e.c1) ∧
      projectValue (extV e) 2 = .ok (natV e.c2) := by
  simp [extV, projectValue, pure, Except.pure]

/-! ## Lists -/

/-- An empty deployed list allocated at the end of the heap. -/
theorem repList_nil_snoc {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}
    (h : Heap F) :
    Aiur.Library.List.RepList en R (h ++ [.construct en "Nil" []]) [] (.ptr (.enum en) h.length) :=
  .nil (by simp)

/-- A cons cell allocated at the end of the heap. -/
theorem repList_cons_snoc {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}
    (hR : HeapMono₂ R) {h : Heap F} {x : α} {xs : List α} {hv tp : SourceValue F}
    (hx : R h x hv) (hxs : Aiur.Library.List.RepList en R h xs tp) :
    Aiur.Library.List.RepList en R (h ++ [.construct en "Cons" [hv, tp]]) (x :: xs)
      (.ptr (.enum en) h.length) :=
  .cons (by simp) (hR (Heap.Extends.snoc h _) hx) (hxs.mono hR (Heap.Extends.snoc h _))

/-- A node a deployed list holds: `Nil` for the empty list, `Cons` of the head's and the
tail's values otherwise. -/
theorem repList_load_inv {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p v : SourceValue F}
    (hs : Aiur.Library.List.RepList en R h xs p) (hl : loadValue h p = .ok v) :
    (xs = [] ∧ v = .construct en "Nil" []) ∨
      ∃ x xs' hv tp, xs = x :: xs' ∧ v = .construct en "Cons" [hv, tp] ∧ R h x hv ∧
        Aiur.Library.List.RepList en R h xs' tp := by
  cases hs with
  | nil cell =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell hx hr =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, rfl, rfl, hx, hr⟩

theorem repList_load_nil {α : Type} {en n : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p : SourceValue F}
    (hs : Aiur.Library.List.RepList en R h xs p)
    (hl : loadValue h p = .ok (.construct n "Nil" [])) : xs = [] := by
  rcases repList_load_inv hs hl with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _, _⟩
  · rfl
  · simp at he

theorem repList_load_cons {α : Type} {en n : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {p a b : SourceValue F}
    (hs : Aiur.Library.List.RepList en R h xs p)
    (hl : loadValue h p = .ok (.construct n "Cons" [a, b])) :
    ∃ x xs', xs = x :: xs' ∧ R h x a ∧ Aiur.Library.List.RepList en R h xs' b := by
  rcases repList_load_inv hs hl with ⟨-, he⟩ | ⟨x, xs', hv, tp, rfl, he, hx, hr⟩
  · simp at he
  · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
    obtain ⟨-, rfl, rfl⟩ := he
    exact ⟨x, xs', rfl, hx, hr⟩

theorem cons_inj {n n' : String} {a b c d : SourceValue F}
    (e : (.construct n "Cons" [a, b] : SourceValue F) = .construct n' "Cons" [c, d]) :
    a = c ∧ b = d := by
  simp only [Value.construct.injEq, List.cons.injEq] at e
  exact ⟨e.2.2.1, e.2.2.2.1⟩

theorem nil_ne_cons {n n' : String} {c d : SourceValue F} :
    (.construct n "Nil" [] : SourceValue F) ≠ .construct n' "Cons" [c, d] := by
  simp

theorem cons_ne_nil {n n' : String} {c d : SourceValue F} :
    (.construct n "Cons" [c, d] : SourceValue F) ≠ .construct n' "Nil" [] := by
  simp

/-! ## One step -/

set_option hygiene false in
/-- One contract of the extension arithmetic or of the base field, or one projection. -/
macro "ext_step" : tactic => do
  let o : Lean.Ident := Lean.mkIdent `ohh
  `(tactic| on_hyp first
    | (obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (ObsFn.erase $o); clear $o)
    | (obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (ObsFn.erase $o); clear $o)
    | (obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (ObsFn.erase $o); clear $o)
    | (obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_neg_refines (ObsFn.erase $o); clear $o)
    | (obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_add_spec (ObsFn.erase $o); clear $o)
    | (obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_sub_spec (ObsFn.erase $o); clear $o)
    | (obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_mul_spec (ObsFn.erase $o); clear $o)
    | (rw [(projectValue_extV _).1] at $o:ident; obtain rfl := Except.ok.inj $o; clear $o)
    | (rw [(projectValue_extV _).2.1] at $o:ident; obtain rfl := Except.ok.inj $o; clear $o)
    | (rw [(projectValue_extV _).2.2] at $o:ident; obtain rfl := Except.ok.inj $o; clear $o))

/-- Every contract of the extension arithmetic and the base field that applies. -/
macro "ext_walk" : tactic => `(tactic| repeat ext_step)

end Refine.StarkVerifier

import IxVM_A_Refinement.Ordinary.TargetSize
import IxVM_A_Refinement.Ordinary.RuleCoverage

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W kexprListEnum)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

private abbrev kexprTyG : Generic.Ty :=
  .ptr (.named "KernelTypes::KExprNode" [])

theorem kexpr_unit_concat_spec {xs ys : List Unit} {a b r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::concat<&KernelTypes::KExprNode>» [a, b] h r h' cs)
    (ha : RepList kexprListEnum (fun _ (_ : Unit) _ => True) h xs a)
    (hb : RepList kexprListEnum (fun _ (_ : Unit) _ => True) h ys b) :
    RepList kexprListEnum (fun _ (_ : Unit) _ => True) h' (xs ++ ys) r := by
  rw [← Obs.Names.«Lists::concat<&KernelTypes::KExprNode>».symbol] at ev
  change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ h xs a at ha
  change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ h ys b at hb
  rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at ha hb
  have hr := Lib.Lists.concat_spec (t := kexprTyG) (R := fun _ (_ : Unit) _ => True)
    (fun _ _ _ _ _ t => t) ev ha hb
  rwa [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at hr

theorem build_minor_doms_rawLen {numCtors : Nat} (hnc : numCtors < 9223372036854775808) :
    ∀ (rem c : Nat), c + rem = numCtors →
      ∀ {xrc xm xaux xsp xus xflat xfop xnrp xnmot xmb xself xblk xidx xprev xelim r : SourceValue F}
        {h h' : Heap F} {cs : List (Call F)},
        ObsFn W "KernelCheck::build_minor_doms"
          [xrc, xm, xaux, xsp, xus, xflat, xfop, xnrp, xnmot, xmb, xself, xblk, xidx,
            .field (numCtors : F), xprev, .field (c : F), xelim] h r h' cs →
        RepList kexprListEnum (fun _ (_ : Unit) _ => True) h' (List.replicate rem ()) r := by
  intro rem
  induction rem with
  | zero =>
    intro c hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r h h' cs ev
    match Obs.«KernelCheck::build_minor_doms».obs ev with
    | .n0 (he28 := hr0) (hm27 := hm0) .. =>
      cases hr0; cases hm0; exact Lib.rep_store_nil h
    | .other (op17 := op) (hne33 := hne) .. =>
      have : c = numCtors := by omega
      subst this; simp only [evalBinOp, sub_self, Except.ok.injEq] at op
      exact (hne op.symm).elim
  | succ rem ih =>
    intro c hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r h h' cs ev
    match Obs.«KernelCheck::build_minor_doms».obs ev with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (v355 := vc1) (he315 := hr0) (hm314 := hm0) (op483 := op1) (ev339 := evrec) .. =>
      cases hr0; cases hm0
      obtain rfl := binop_add_one_nat op1
      have hrec := ih (c + 1) (by omega) evrec
      exact Lib.rep_store_cons (fun _ _ _ _ _ t => t) trivial hrec

/-- Minor generation walks the same flattened classes as the recursors.
Each class contributes exactly the constructor count at that position. -/
theorem minorTotal {calls : List (Call F)} {endHeap : Heap F}
    (unique : ¬ HashConflict calls) (bounded : Bounded calls) :
    ∀ {es : List SV} {ns : List Nat}, List.Forall₂ (TargetSize calls endHeap) es ns →
      ∀ {rc flat full own np nm mb prev pos elim out : SV}
        {h h' : Heap F} {cs : List (Call F)},
      (∀ cl ∈ cs, cl ∈ calls) → Heap.Extends h' endHeap → FlatValues h es flat →
      ObsFn W "KernelCheck::build_all_minors_walk"
        [rc, flat, full, own, np, nm, mb, prev, pos, elim] h out h' cs →
      RepList kexprListEnum (fun _ (_ : Unit) _ => True) h' (List.replicate ns.sum ()) out := by
  intro es ns matched
  induction matched with
  | nil =>
    intro rc flat full own np nm mb prev pos elim out h h' cs _ _ rep ev
    match Obs.«KernelCheck::build_all_minors_walk».obs ev with
    | .Nil (he24 := output) (hm23 := heap) .. =>
      cases output
      cases heap
      exact Lib.rep_store_nil h
    | .Cons_Induct (ld12 := ld) .. | .Cons_other (ld12 := ld) .. =>
      obtain ⟨_, _, bad, _⟩ := Lib.rep_cons_of_load rep ld
      cases bad
  | @cons entry n rest tail head _ ih =>
    intro rc flat full own np nm mb prev pos elim out h h' cs sub after rep ev
    have later := ev.heap_extends.trans after
    match Obs.«KernelCheck::build_all_minors_walk».obs ev with
    | .Nil (ld12 := ld) .. => cases Lib.rep_nil_of_load rep ld
    | .Cons_other (cs96 := loads) (ld12 := ld) (ev98 := read) (ld92 := loaded)
        (hne473 := ne) (hc571 := children) .. =>
      obtain ⟨_, _, same, eq, _⟩ := Lib.rep_cons_of_load rep ld
      injection same with front _
      subst front
      unfold ExactValue at eq
      rw [eq] at head
      obtain ⟨_, _, _, _, _, _, _, _, indicated⟩ :=
        TargetSize.atRead unique bounded
          (fun cl (hit : cl ∈ loads) => sub cl (by rw [children]; simp [hit])) later head read loaded
      exact (ne _ rfl indicated).elim
    | .Cons_Induct (cs96 := loads) (ld12 := ld) (ev98 := read) (ld92 := loaded)
        (ev181 := generate) (ev330 := length) (ev352 := recurse) (ev455 := append)
        (hc472 := children) .. =>
      obtain ⟨_, _, same, eq, restRep⟩ := Lib.rep_cons_of_load rep ld
      injection same with front back
      subst front back
      unfold ExactValue at eq
      rw [eq] at head
      obtain ⟨small, _, _, _, _, _, _, _, indicated⟩ :=
        TargetSize.atRead unique bounded
          (fun cl (hit : cl ∈ loads) => sub cl (by rw [children]; simp [hit])) later head read loaded
      have counts := (Value.construct.inj indicated).2.2
      simp only [List.cons.injEq] at counts
      obtain ⟨_, _, _, _, count, _⟩ := counts
      rw [count] at generate
      have built := build_minor_doms_rawLen (numCtors := n) (by omega) n 0 (by omega) (by simpa using generate)
      have toTail := read.heap_extends.trans (generate.heap_extends.trans length.heap_extends)
      have restBuilt := ih (fun cl hit => sub cl (by rw [children]; simp [hit]))
        (append.heap_extends.trans after) (FlatValues.mono toTail restRep) recurse
      have joined := kexpr_unit_concat_spec append
        (RepLinkedList.mono (fun _ _ _ _ _ t => t) (length.heap_extends.trans recurse.heap_extends) built)
        restBuilt
      rw [List.sum_cons, List.replicate_add]
      exact joined

end IxVM_A.Ordinary

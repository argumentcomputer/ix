import IxVM_A_Refinement.Decl.Common
import IxVM_A_Refinement.Lib.Words
import IxVM_A.Obs.KernelModeled
import IxVM_A.Obs.KernelWhnf

/-! # Pure spine and descending bvar list representation helpers

* `bvars_desc_exact_wide`: `KernelModeled::bvars_desc` represents descending free variables
  `d - top ..< d - top + cnt` via `TmExact`.
* `apply_spine_tm`: `KernelWhnf::apply_spine` represents `Expr.mkAppN H As` via `Tm`. -/

namespace IxVM.Refinement.Decl

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM_A (F)
open IxVM.Refinement.Core
open Ix.Kernel (Expr)

set_option linter.unusedVariables false

private theorem bvars_desc_go_wide (rem : Nat) :
    ∀ {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
      {top cnt : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      ZMod.val cnt = rem →
      rem ≤ ZMod.val top →
      ZMod.val top ≤ d →
      d < 4611686018427387904 →
      ObsFn W "KernelModeled::bvars_desc" [.field top, .field cnt] h r h' cs →
      RepList kexprListEnum (fun h E p => TmExact κ d Γ h 0 E p) h'
        ((List.range rem).map fun m => .fvar (d - ZMod.val top + m) (Γ (d - ZMod.val top + m))) r := by
  induction rem with
  | zero =>
    intro κ d Γ top cnt r h h' cs hrem _ _ _ ev
    match Obs.«KernelModeled::bvars_desc».obs ev with
    | .n0 (he19 := hr) (hm18 := hh) .. =>
      subst hr hh; exact .nil (by simp)
    | .other (hne24 := hne) .. =>
      have := Lib.val_sub_one (fun (e : cnt = 0) => hne (by rw [e])); omega
  | succ rem ih =>
    intro κ d Γ top cnt r h h' cs hrem hle_top htop_d hd_lt ev
    have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
    match Obs.«KernelModeled::bvars_desc».obs ev with
    | .n0 (hv14 := hv) .. => injection hv with h0; subst h0; simp at hrem
    | .other (m39 := m39) (hne24 := hne)
        (he32 := hr) (hm31 := hh) (hm47 := hm39) (op65 := op_t1) (op94 := op_t2)
        (op109 := op_c1) (ev78 := ev_rec) .. =>
      subst hr hh hm39
      obtain rfl := Lib.sub_one_inv op_t1
      obtain rfl := Lib.sub_one_inv op_t2
      obtain rfl := Lib.sub_one_inv op_c1
      have hcnt1 := Lib.val_sub_one (fun (e : cnt = 0) => hne (by rw [e]))
      have htop_ne : top ≠ 0 := by intro e; subst e; simp at hle_top
      have htop1 := Lib.val_sub_one htop_ne
      have hhead0 : TmExact κ d Γ (h ++ [.construct kexprEnum "BVar" [.field (top - 1)]]) 0
          (.fvar (fvIdx d 0 (ZMod.val (top - 1))) (Γ (fvIdx d 0 (ZMod.val (top - 1)))))
          (.ptr (.enum kexprEnum) h.length) :=
        .bvarFree (by simp) (by omega) (by omega) (by omega)
      have hfv_eq : fvIdx d 0 (ZMod.val (top - 1)) = d - ZMod.val top := by
        unfold fvIdx; omega
      have hhead : TmExact κ d Γ (h ++ [.construct kexprEnum "BVar" [.field (top - 1)]]) 0
          (.fvar (d - ZMod.val top) (Γ (d - ZMod.val top)))
          (.ptr (.enum kexprEnum) h.length) := by
        rwa [hfv_eq] at hhead0
      have htail := ih (κ := κ) (Γ := Γ) (top := top - 1) (cnt := cnt - 1)
        (by omega) (by omega) (by omega) hd_lt ev_rec
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      have htail_eq :
          ((List.range rem).map
            ((fun m => Expr.fvar (d - ZMod.val top + m) (Γ (d - ZMod.val top + m))) ∘ (· + 1))) =
          (List.range rem).map
            (fun m => .fvar (d - ZMod.val (top - 1) + m) (Γ (d - ZMod.val (top - 1) + m))) := by
        apply List.map_congr_left
        intro m _; simp only [Function.comp_apply]
        have heq_idx : d - ZMod.val top + (m + 1) = d - ZMod.val (top - 1) + m := by omega
        rw [heq_idx]
      rw [htail_eq]
      exact Lib.rep_store_cons (fun _ _ _ _ e x => x.mono e) (hhead.mono ev_rec.heap_extends) htail

theorem bvars_desc_exact_wide {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {top cnt : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hle_top : ZMod.val cnt ≤ ZMod.val top) (htop_d : ZMod.val top ≤ d)
    (hd_lt : d < 4611686018427387904)
    (ev : ObsFn W "KernelModeled::bvars_desc" [.field top, .field cnt] h r h' cs) :
    RepList kexprListEnum (fun h E p => TmExact κ d Γ h 0 E p) h'
      ((List.range (ZMod.val cnt)).map fun m =>
        .fvar (d - ZMod.val top + m) (Γ (d - ZMod.val top + m))) r :=
  bvars_desc_go_wide (ZMod.val cnt) rfl hle_top htop_d hd_lt ev

theorem apply_spine_tm {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {k : Nat} {As : List KExpr} :
    ∀ {H : KExpr} {head spine r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      ObsFn W "KernelWhnf::apply_spine" [head, spine] h r h' cs →
      Tm κ d Γ h k H head →
      RepList kexprListEnum (fun h A p => Tm κ d Γ h k A p) h As spine →
      Tm κ d Γ h' k (Expr.mkAppN H As) r := by
  induction As with
  | nil =>
    intro H head spine r h h' cs ev hH hAs
    match Obs.«KernelWhnf::apply_spine».obs ev with
    | .Nil (he21 := hr) (he22 := hh) .. => subst hr hh; exact hH
    | .Cons (ld12 := ld) .. => obtain ⟨_, _, he, _, _⟩ := Lib.rep_cons_of_load hAs ld; cases he
  | cons A As ih =>
    intro H head spine r h h' cs ev hH hAs
    match Obs.«KernelWhnf::apply_spine».obs ev with
    | .Nil (ld12 := ld) .. => cases Lib.rep_nil_of_load hAs ld
    | .Cons (x_a := xa) (x_rest := xrest) (m50 := m50) (ld12 := ld) (hm58 := hm)
        (ev46 := ev_rec) .. =>
      subst hm
      obtain ⟨A', As', he, hA, hAs'⟩ := Lib.rep_cons_of_load hAs ld
      injection he with h1 h2; subst h1 h2
      have ext := Heap.Extends.snoc h (.construct kexprEnum "App" [head, xa])
      exact ih ev_rec (Tm.store_app hH hA)
        (RepLinkedList.mono (fun _ _ _ _ e x => x.mono e) ext hAs')

end IxVM.Refinement.Decl

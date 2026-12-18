module

import IxCK.Kernel.Model.Annot.LfpFormer
import IxCK.Kernel.Model.Annot.LfpAcc
import IxCK.Kernel.Model.Inductives.StructRecKit
import IxCK.Kernel.Semantics.Tower.FixTower
import IxCK.Kernel.Semantics.Tower.TowerKit
import IxCK.Kernel.Model.Annot.BitLemmas
public import IxCK.Kernel.Model.Annot.BitSubstFvars
public import IxCK.Kernel.Model.Inductives.NestPosMono
public import IxCK.Kernel.Model.Annot.BlockLfp
public import IxCK.Kernel.Model.Annot.EnvModelL
public import IxCK.Kernel.Semantics.Tower.FixLeafI
public import IxCK.Kernel.Semantics.Tower.IdxEq

public section

/-!
# The calls' landing kit

* `holeVal_foldl_mem`, `former_foldl_mem` — an element of a hole value
  applied to an index spine (or a recorded member's former applied to a
  parameter frame and an index spine): the spine fits and the element is in the tuple's (the carrier's)
  component there — off the index telescope the application is empty;
* `wStar_agree` — the rule's valuation seen through the walk's
  substitution agrees off the holes with a walk valuation holding the
  prefix's parameters, the earlier fields and the rule's tail.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level NestCtx NestHole)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Hole values and formers, applied -/

/-- **An element of a hole value applied to an index spine**: the spine
fits the component's index telescope and the element is in the tuple's
component there. -/
theorem holeVal_foldl_mem {D : LfpDatum md V} {mm : Nat} {ψ : LevelParam → Nat} {ρp Y : Nat → V}
    {is : List V} (his : is.length = (D.ids mm ψ).length)
    {y : V} (hy : y ∈ˢ is.foldl app (D.holeVal ψ ρp Y mm)) :
    SpineFit ρp (D.ids mm ψ) is ∧ y ∈ˢ app (Y mm) (tupW (D.u mm ψ) is) := by
  unfold LfpDatum.holeVal at hy
  rcases holeFam_foldl_full (ρ := ρp) (Fs := D.ids mm ψ) (vs := is)
      (fun vs => app (Y mm) (tupW (D.u mm ψ) vs)) his with ⟨hfit, heq⟩ | he
  · rw [heq] at hy
    exact ⟨hfit, hy⟩
  · rw [he] at hy
    exact absurd hy (not_mem_empty y)

/-- **An element of a recorded member's former applied at the block's
parameters**: the index spine fits and the element is in the carrier's
component there. -/
theorem former_foldl_mem {env : (Env md)} {μ : Ix.Kernel.CheckMode} (mp : EnvModelL V μ env)
    {D : LfpDatum md V} (hD : D ∈ mp.lfpBlocks) {mm : Nat} (hmm : mm < D.k) {ψ : LevelParam → Nat}
    {ρp : Nat → V} (hs : Sat V (D.params ψ).reverse ρp) (ρ : Nat → V) {is : List V}
    (his : is.length = (D.ids mm ψ).length) {y : V}
    (hy : y ∈ˢ (frameIdx (D.params ψ).length ρp ++ is).foldl app
      (interp V ρ (mp.base2.acval (D.member mm) ψ))) :
    SpineFit ρp (D.ids mm ψ) is ∧ y ∈ˢ app (D.carrier ψ ρp mm) (tupW (D.u mm ψ) is) := by
  rw [List.foldl_append, former_app_eq mp hD hmm hs ρ] at hy
  exact holeVal_foldl_mem his hy

/-! ## The rule's valuation through the walk's substitution -/

/-- **The substituted rule valuation agrees off the holes with the walk's**
(see the module docstring). -/
theorem wStar_agree {nP hiP i rP B : Nat} {x : Nat → AnnotTerm} {xs fs : List V}
    (hB : B = rP + fs.length) (hxl : xs.length = rP) (hnP : nP ≤ rP) (hi : i ≤ fs.length)
    (hnh : nP ≤ hiP)
    (hxP : ∀ v, v < nP → x v = .bvar (B - 1 - v))
    (hxF : ∀ l, l < i → x (hiP + l) = .bvar (B - 1 - (rP + l)))
    {ρ σW : Nat → V}
    (hpar : ∀ v, v < nP → σW (hiP - 1 - v) = xs.getD v pt)
    (htail : ∀ q, σW (q + hiP) = ρ q) :
    AgreeOff (holeP (hiP + i) nP hiP)
      (substE V (substTau (hiP + i) B x) 0 (consList (xs ++ fs) ρ)) (consList (fs.take i) σW) := by
  intro p hp
  have hlen : (xs ++ fs).length = B := by rw [List.length_append, hxl, hB]
  have hti : (fs.take i).length = i := by rw [List.length_take]; omega
  simp only [substE, Nat.not_lt_zero, if_false, shiftE_zero_zero, Nat.sub_zero, substTau]
  by_cases hpb : p < hiP + i
  · rw [if_pos hpb]
    by_cases hv : hiP + i - 1 - p < nP
    · -- a parameter
      obtain ⟨a, ha⟩ : ∃ a, xs[hiP + i - 1 - p]? = some a :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hxP _ hv, interp_bvar, consList_apply_lt _ _ _ (by omega), hlen,
        show B - 1 - (B - 1 - (hiP + i - 1 - p)) = hiP + i - 1 - p by omega,
        List.getElem?_append_left (by omega), ha, Option.getD_some]
      rw [show p = (hiP - 1 - (hiP + i - 1 - p)) + (fs.take i).length by omega,
        consList_apply_add, hpar _ hv, List.getD_eq_getElem?_getD, ha, Option.getD_some]
    · -- a field
      have hnh' : ¬ (nP ≤ hiP + i - 1 - p ∧ hiP + i - 1 - p < hiP) := fun h => hp ⟨hpb, h⟩
      have hl : hiP + i - 1 - p - hiP < i := by omega
      obtain ⟨a, ha⟩ : ∃ a, fs[hiP + i - 1 - p - hiP]? = some a :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [show hiP + i - 1 - p = hiP + (hiP + i - 1 - p - hiP) by omega, hxF _ hl, interp_bvar,
        consList_apply_lt _ _ _ (by omega), hlen,
        show B - 1 - (B - 1 - (rP + (hiP + i - 1 - p - hiP))) = rP + (hiP + i - 1 - p - hiP) by
          omega, List.getElem?_append_right (by omega), hxl, Nat.add_sub_cancel_left, ha,
        Option.getD_some, consList_apply_lt _ _ _ (by omega), hti,
        List.getElem?_take_of_lt (by omega),
        show i - 1 - p = hiP + i - 1 - p - hiP by omega, ha, Option.getD_some]
  · rw [if_neg hpb, interp_bvar, show p - (hiP + i) + B = (p - (hiP + i)) + (xs ++ fs).length by
      omega, consList_apply_add]
    rw [show p = (p - (hiP + i) + hiP) + (fs.take i).length by omega, consList_apply_add, htail]
    congr 1
    omega

end Ix.Kernel.Model

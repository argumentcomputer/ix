import IxVM_A_Refinement.Binding.FoldFamily
import IxVM_A_Refinement.Binding.AxiomValidation
import IxVM_A_Refinement.Binding.FamilyReconLevels

/-! # The role units with walked record coverage

A role unit (an operation or a standard axiom) installs one record, at the role's address `a`,
after the group's closure: the store grows from the closure's `R₁` to `R'` by that record
(`AddsAt R₁ R' a`) and the environment from `env₁` to `env'` by the role's constant.

* `walkedStored_roleUnit`: the walked records stored on the groups up to `g`, at `R'` and `env'`,
  if `env'` keeps every successful lookup of `env₁` and stores the key of `a`.
* `standardAxiomRoleUnitW_of_validation`, `standardAxiomRoleUnitW_closed`: **the standard axioms'
  role unit**, from the axiom's observed validation (`AxiomInstall.AxiomValidationFacts`, proved
  by `axiomValidationFacts`), with no premise.
-/

universe u

set_option linter.unusedVariables false

namespace IxVM.Refinement.Binding

open IxVM.Consistency
open IxVM.Refinement.Typing
open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open Ix.Kernel.Semantics (NativeFam)

/-- **The walked records stored after a role unit** (module docstring). -/
theorem walkedStored_roleUnit {ρ : BRun} {t : Ix.Kernel.RoleTable} {g : Nat}
    {r : Ix.Kernel.Role} {a : _root_.Address} {R₁ R' : Ixon.Env}
    {env₁ env' : Ix.Kernel.Env .anon} (hgrp : roleGroup g = [r]) (ha : t.addressOf? r = some a)
    (hadds : AddsAt R₁ R' a) (hW : WalkedStored ρ t (· < g) R₁ env₁)
    (hsome : ∀ k, (env₁.find? k).isSome = true → (env'.find? k).isSome = true)
    (hself : (env'.find? (keyOf t a)).isSome = true) :
    WalkedStored ρ t (· < g + 1) R' env' := by
  refine ⟨fun x c n hx hnb hlog hlogB hchk => ?_, fun r' x hw hgr ha' => ?_⟩
  · by_cases hxa : x = a
    · rw [hxa]
      exact hself
    · rw [OpInstall.recordOf_ne hadds hxa] at hx
      exact hsome _ (hW.1 x c n hx hnb hlog
        (fun cb hcb => hlogB cb (OpInstall.recordOf_up hadds hcb)) hchk)
  · by_cases hlt : Ix.SpecDigest.groupOf r' < g
    · exact hsome _ (hW.2 r' x hw hlt ha')
    · have hgr' : Ix.SpecDigest.groupOf r' < g + 1 := hgr
      have e : Ix.SpecDigest.groupOf r' = g := by omega
      have hr' : r' ∈ roleGroup g := by
        rw [← e]
        exact role_mem_roleGroup r'
      rw [hgrp, List.mem_singleton] at hr'
      rw [hr', ha] at ha'
      rw [← Option.some.inj ha']
      exact hself

/-- **The standard axioms' role unit, from the validation facts.** -/
theorem standardAxiomRoleUnitW_of_validation
    {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop} (hL : LinkLaws L)
    {calls : List (Call F)} (hv : AxiomInstall.AxiomValidationFacts.{u} L calls) :
    AtGroups (BindingRun calls) (RoleUnitStepOverW.{u} (· ∈ standardAxioms) L) := by
  intro t ρ Rs hrun hall ht g h6 h77 r a R R₁ R' env₁ hgrp hstd ha hadm hreads hb hadds
    hle hW hLP
  have htwf : t.wf = true := wf_of_check ht
  have hkeya : keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
  obtain ⟨hsolo, hfresh⟩ :=
    hv t ρ Rs hrun hrun.stepStores hall ht g r a R R₁ R' env₁ h6 h77 hgrp hstd ha hadm hreads
      hb hadds
  have hLP' : StoreLevelsParams t R' := by
    refine hLP.extend hb.shape.usedClosed hadm.usedClosed
      (fun y c hy => OpInstall.recordOf_up hadds hy) (fun E_b x cx hx' hx1 _ => ?_)
    have hxa : x = a := by
      by_contra hne
      rw [OpInstall.recordOf_ne hadds hne] at hx'
      rw [hx1] at hx'; cases hx'
    subst hxa
    obtain ⟨c₀, ax₀, hc₀, hinfo₀⟩ := hsolo
    have heq : cx = c₀ := Option.some.inj (hx'.symm.trans hc₀)
    subst heq
    exact FamilyRecon.unitLevelsAndParamsOk_of_nonUnit
      (fun d h => by rw [hinfo₀] at h; cases h)
      (fun ms h => by rw [hinfo₀] at h; cases h)
  cases hf : env₁.find? (Ix.Kernel.Key.role r) with
  | none =>
    obtain ⟨lps, tyD, ty, hcv, hpin, hnaux, hty, hrd, hsize, hreload⟩ := hfresh hf
    have hB := AxiomInstall.roleAxiom_step hL hall hgrp hstd ha hadm hb hadds hf hcv hpin hnaux
      hty hrd hsolo hsize hreload
    have hext : ∀ ci ∈ env₁.consts, ci ∈ (AxiomInstall.axInstalled env₁ r lps ty).consts :=
      fun ci hci => List.mem_cons_of_mem _ hci
    have hnd : ((AxiomInstall.axInstalled env₁ r lps ty).consts.map (·.name)).Nodup :=
      hB.shape.reading.nodup
    have hself : (AxiomInstall.axInstalled env₁ r lps ty).find? (Ix.Kernel.Key.role r) =
        some (.axiomInfo ⟨.role r, lps, ty⟩) := by
      show (⟨(Ix.Kernel.ConstantInfo.axiomInfo ⟨.role r, lps, ty⟩) :: env₁.consts⟩ :
        Ix.Kernel.Env .anon).find? _ = _
      rw [Ix.Kernel.Env.find?_cons]
      exact ite_eq_left rfl
    refine ⟨AxiomInstall.axInstalled env₁ r lps ty, hext, hB, ?_, hLP'⟩
    refine walkedStored_roleUnit hgrp ha hadds hW (fun k hk => ?_) ?_
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
      exact Option.isSome_iff_exists.mpr ⟨ci, find_of_ext hext hnd hci⟩
    · exact Option.isSome_iff_exists.mpr ⟨_, by rw [hkeya]; exact hself⟩
  | some ci =>
    have hB := AxiomInstall.roleAxiom_stored hall hgrp hstd ha hadm hb hadds hsolo hf
    refine ⟨env₁, fun _ h => h, hB, ?_, hLP'⟩
    exact walkedStored_roleUnit hgrp ha hadds hW (fun _ hk => hk)
      (Option.isSome_iff_exists.mpr ⟨ci, by rw [hkeya]; exact hf⟩)

/-- **The standard axioms' role unit, unconditionally.** -/
theorem standardAxiomRoleUnitW_closed
    {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop} (hL : LinkLaws L)
    (calls : List (Call F)) :
    AtGroups (BindingRun calls) (RoleUnitStepOverW.{u} (· ∈ standardAxioms) L) :=
  standardAxiomRoleUnitW_of_validation hL (axiomValidationFacts L calls)

end IxVM.Refinement.Binding

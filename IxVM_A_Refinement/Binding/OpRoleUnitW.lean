import IxVM_A_Refinement.Binding.RoleUnitW
import IxVM_A_Refinement.Binding.OpEquationObs

/-! # The operations' role unit with walked record coverage

The step of a group whose one role is an operation (`RoleUnitStepOverW`): the operation's install
step (`OpInstall.roleOp_step`) at `RoleOps.installed env₁ (.role r) ty val hint`, with the walked
records kept stored (`walkedStored_roleUnit`).

* `operationRoleUnitW_of_validation`: from the operations' validation facts with the closure's
  coverage (`OpValidationFactsW`).
* `operationRoleUnitW_of_certs`: **at the link the composed fold carries**, from the
  certificates' half of the operations' validation (`OpCertFacts`), the recurrences' half being
  proved (`opEquationFacts_struct`).
-/

universe u

set_option linter.unusedVariables false

namespace IxVM.Refinement.Binding

open IxVM.Consistency
open IxVM.Refinement.Typing
open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open Ix.Kernel.Semantics (NativeFam)

/-- **The operations' role unit, from the validation facts with the closure's coverage.** -/
theorem operationRoleUnitW_of_validation
    {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop} (hL : LinkLaws L)
    {calls : List (Call F)} (hv : OpValidationFactsW.{u} L calls) :
    AtGroups (BindingRun calls) (RoleUnitStepOverW.{u} (· ∈ RoleOps.opRoles) L) := by
  intro t ρ Rs hrun hall ht g h6 h77 r a R R₁ R' env₁ hgrp hop ha hadm hreads hb hadds
    hle hW
  have htwf : t.wf = true := wf_of_check ht
  have hkeya : keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
  obtain ⟨ty₀, val₀, ty, val, tyD, valD, hint, hc, hty, hval, hrd, hsolo, hsize, hreload⟩ :=
    hv t ρ Rs hrun hrun.stepStores hall ht g r a R R₁ R' env₁ h6 h77 hgrp hop ha hadm hreads hb
      hadds hle hW
  have hB := OpInstall.roleOp_step hL hall hgrp hop ha hadm hb hadds hc hty hval hrd hsolo hsize
    hreload
  have hext : ∀ ci ∈ env₁.consts, ci ∈ (RoleOps.installed env₁ (.role r) ty val hint).consts :=
    fun ci hci => List.mem_cons_of_mem _ hci
  have hnd : ((RoleOps.installed env₁ (.role r) ty val hint).consts.map (·.name)).Nodup :=
    hB.shape.reading.nodup
  have hself : (RoleOps.installed env₁ (.role r) ty val hint).find? (Ix.Kernel.Key.role r) =
      some (.defnInfo ⟨.role r, [], ty⟩ val hint) :=
    RoleOps.installed_find_self env₁ (.role r) ty val hint
  refine ⟨RoleOps.installed env₁ (.role r) ty val hint, hext, hB, ?_⟩
  refine walkedStored_roleUnit hgrp ha hadds hW (fun k hk => ?_) ?_
  · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
    exact Option.isSome_iff_exists.mpr ⟨ci, find_of_ext hext hnd hci⟩
  · exact Option.isSome_iff_exists.mpr ⟨_, by rw [hkeya]; exact hself⟩

/-- **The operations' role unit at the link the composed fold carries**, from the certificates'
half of the operations' validation. -/
theorem operationRoleUnitW_of_certs
    (hcert : ∀ calls : List (Call F), OpCertFacts.{u} calls) :
    ∀ calls : List (Call F), AtGroups (BindingRun calls)
      (RoleUnitStepOverW.{u} (· ∈ RoleOps.opRoles) Typing.FormerOpenTraceAt) :=
  fun calls => operationRoleUnitW_of_validation linkLaws_formerOpenTrace
    (opValidationFactsW_of_certs Typing.FormerOpenTraceAt (hcert calls))

end IxVM.Refinement.Binding

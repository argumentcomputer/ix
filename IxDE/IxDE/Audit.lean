import IxDE
import IxDE.Server.Cli
import IxDE.Console.Cli
import IxDE.Git.ProofCli
import IxCK.Kernel.Audit.Axioms

/-!
# `IxDE.Audit` — Unified Compile-Time Axiom-Sweep, Zero-JSON & Zero-Mathlib Hygiene Fence

Enforces across **100% of `IxDE/**`** (covering `IxonData`, `PreIxon`, `Store`, `AgentM`,
`Infra`, `IxNS`, `Elab`, `Server`, `Server.Cli`, `Wiki`, `Issues`, `TraceCert`, `Console`,
`Console.Cli`, `Git`, `Git.Cli`, `Git.ProofCli`):
1. `#guard_module_axioms_under IxDE`: every safe declaration in every imported `IxDE.*`
   module depends ONLY on standard logical axioms `[propext, Classical.choice, Quot.sound]`
   (0 `sorryAx`, 0 custom axioms, 0 `Lean.ofReduceBool` / `native_decide` / `Lean.trustCompiler`).
2. `#guard_kernel_axioms`: pins exact axiom sets on headline theorems across `IxDE`.
3. **Zero-JSON import fence**: fails elaboration if ANY `IxDE` or `IxDE.*` module imports
   `Lean.Data.Json` (directly or any submodule `Lean.Data.Json.*`).
4. **Zero-Mathlib import fence**: fails elaboration if ANY `IxDE` or `IxDE.*` module imports
   `Mathlib` (directly or any submodule `Mathlib.*`).
-/

set_option autoImplicit false

namespace IxDE.Audit

#guard_module_axioms_under IxDE

-- Pinned exact axiom sets on headline kernel theorems across IxDE 0.7:
#guard_kernel_axioms IxDE.IxonData.DataVal.beq_refl [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxonData.constSymbolAddr_size [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxonData.compileData_address_size [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxonData.compileData_deterministic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxonData.decodeCompiled_rejects_tampered_address [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxNS.Proof.setDelegation_cannot_shadow_protected_zone [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxNS.Proof.custom_transition_preserves_inherited_predicate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxNS.Proof.custom_transition_prefix_confined [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxNS.Proof.custom_transition_rejects_forged_parent_epoch [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxNS.Proof.custom_transition_rejects_invalid_proof [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxNS.Proof.notary_programmable_rejects_rollback_and_detects_equivocation [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.IxNS.Proof.codec_roundtrip_transition_policy [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Issues.verifyWitness_nonElab_rejects_unscoped_theorem [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Issues.closeIssue_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Fronts.canWriteWorkspace_rejects_sibling [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Fronts.canWriteWorkspace_rejects_other_front [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Fronts.canWriteWorkspace_rejects_parent_front [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Fronts.createFront_rejects_nonOwner [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Fronts.updateAgent_rejects_unauthorized [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.DevBuild.parseIxccDevStats_sample [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Approval.submitInteraction_closed_rejects_teammate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Approval.submitInteraction_pending_no_agent_delivery [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Approval.decideInteraction_rejects_unauthorized [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Approval.decideInteraction_rejects_already_decided [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Approval.decideInteraction_reject_leaves_inbox_unchanged [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.Approval.setPolicy_rejects_unauthorized [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.SpecAudit.allAxiomsStandard_rejects_sorryAx [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.SpecAudit.allAxiomsStandard_rejects_custom [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.splitCoreSet_disjoint_and_union [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.mergeCoreSet_disjoint_housekeeping [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.sendOfferLease_blocks_double_lend [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.mintLease_blocks_double_lend [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.claimMailLease_rejects_wrong_recipient [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.revokeLease_rejects_unauthorized [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.returnLease_rejects_non_borrower [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.scrubGpu_bumps_vram_epoch [propext]
#guard_kernel_axioms IxDE.Server.ResourceMail.advanceTick_reclaims_expired_unread_mail [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.reclaimAgentOnCrash_clears_borrower_leases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.ResourceMail.benchQuiet_preserves_housekeeping_cores [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Console.Web.classifyRoute_root [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Console.Web.classifyRoute_resources [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Console.Web.classifyRoute_convergence [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.SelfHost.registerService_rejects_nonOwner [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.SelfHost.registerService_rejects_duplicate [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.SelfHost.promoteVerifiedIxosd_rejects_nonOwner [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.SelfHost.promoteVerifiedIxosd_requires_exit_zero [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.SelfHost.promoteVerifiedIxosd_requires_expected_match [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.SelfHost.promoteVerifiedIxosd_requires_zero_leaks [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.SelfHost.parseMemstatSlabs_sample [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.MilestoneSync.validateMilestoneClean_rejects_conflicts [propext]
#guard_kernel_axioms IxDE.Server.MilestoneSync.validateMilestoneClean_rejects_empty [propext, Quot.sound]
#guard_kernel_axioms IxDE.Server.MilestoneSync.validateMilestoneClean_rejects_sorry [propext, Quot.sound]
#guard_kernel_axioms IxDE.Server.MilestoneSync.validateMilestoneClean_rejects_custom_axiom [propext, Quot.sound]
#guard_kernel_axioms IxDE.Server.MilestoneSync.buildMilestoneWhirEnvelope_rejects_oversized [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.MilestoneSync.buildMilestoneWhirEnvelope_binds_claim [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.MilestoneSync.sealMilestoneAuth_rejects_nonOwner [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.MilestoneSync.sealMilestonePure_rejects_nonOwner [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.MilestoneSync.buildMilestoneHostReceipt_header_and_size [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxDE.Server.MilestoneSync.buildMilestoneWhirEnvelope_gitDiet_inlines [propext, Classical.choice, Quot.sound]

/- Unified compile-time Zero-JSON & Zero-Mathlib import fence across 100% of `IxDE/**`! -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ixdeMods := env.header.moduleNames.filter (fun m =>
    `IxDE == m || (`IxDE).isPrefixOf m)
  let requiredModules : Array Name := #[
    `IxDE,
    `IxDE.IxonData,
    `IxDE.PreIxon,
    `IxDE.Store,
    `IxDE.AgentM,
    `IxDE.Infra,
    `IxDE.Infra.Aws,
    `IxDE.IxNS,
    `IxDE.IxNS.Transition,
    `IxDE.IxNS.Proof,
    `IxDE.Elab,
    `IxDE.Server,
    `IxDE.Server.Fronts,
    `IxDE.Server.Approval,
    `IxDE.Server.SpecAudit,
    `IxDE.Server.DevBuild,
    `IxDE.Server.ResourceMail,
    `IxDE.Server.SelfHost,
    `IxDE.Server.MilestoneSync,
    `IxDE.Server.Cli,
    `IxDE.Wiki,
    `IxDE.Issues,
    `IxDE.TraceCert,
    `IxDE.Console,
    `IxDE.Console.Web,
    `IxDE.Console.Cli,
    `IxDE.Git,
    `IxDE.Git.Cli,
    `IxDE.Git.Proof,
    `IxDE.Git.ProofCli
  ]
  for req in requiredModules do
    if !ixdeMods.contains req then
      throwError m!"IxDE.Audit: expected subsystem module `{req}` in audited module closure"
  let mut checked : Nat := 0
  for modName in ixdeMods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"IxDE.Audit: missing module index for {modName}"
    let some mdata := env.header.moduleData[idx]?
      | throwError m!"IxDE.Audit: missing module data for {modName}"
    for imp in mdata.imports do
      if `Lean.Data.Json == imp.module || (`Lean.Data.Json).isPrefixOf imp.module then
        throwError m!"IxDE.Audit: forbidden JSON import `{imp.module}` in `{modName}`"
      if `Mathlib == imp.module || (`Mathlib).isPrefixOf imp.module then
        throwError m!"IxDE.Audit: forbidden Mathlib import `{imp.module}` in `{modName}`"
    checked := checked + 1
  if checked < 55 then
    throwError m!"IxDE.Audit: expected >= 55 IxDE modules checked across all subsystems, got {checked}"

end IxDE.Audit

import IxCK.Kernel.Model.Inductives.Uniform.DeclBlockStep
import IxCK.Kernel.Model.Inductives.Uniform.TransferExperiment
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports

/-!
# Axiom and import audit for W9 K3 uniform inductive model base (`LfpTuple` + `Uniform.*`)

Verifies:
1. All 23 new additive modules (`IxCK.Kernel.SetTheory.Derive.LfpTuple` and all 22
   `IxCK.Kernel.Model.Inductives.Uniform.*` modules) stay strictly inside the kernel
   import allowlist (no Mathlib, no `IxVMRefinement`, no `Ix`, no `Aiur`, no `Lean`
   outside the ruled elaboration-time importer, and no `Admission`/`Audit` imports).
2. Every safe declaration across all 23 modules depends only on Lean's standard
   logical axioms `⊆ [propext, Classical.choice, Quot.sound]` (`#guard_module_axioms`).
3. Every headline theorem across the set-model, positivity/accessibility, tower,
   recursor, transfer-experiment, block-record, and block-step stack has its exact
   axiom set pinned via `#guard_msgs` `#print axioms`.
-/

namespace Ix.Kernel.UniformIndAudit

private def uniformImportAllowlist : Array Lean.Name :=
  #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]

private def uniformElabImports : Ix.Kernel.Audit.ElaborationImports :=
  { importers := #[`IxCK.Kernel.BasisGen], allowed := #[`Init, `Std, `Lean, `IxCK.Kernel] }

private def uniformImportDenylist : Array Lean.Name :=
  #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit]

private def uniformModules : Array Lean.Name :=
  #[`IxCK.Kernel.SetTheory.Derive.LfpTuple,
    `IxCK.Kernel.Model.Inductives.Uniform.Access,
    `IxCK.Kernel.Model.Inductives.Uniform.HoleClose,
    `IxCK.Kernel.Model.Inductives.Uniform.GraphRec,
    `IxCK.Kernel.Model.Inductives.Uniform.UnionRec,
    `IxCK.Kernel.Model.Inductives.Uniform.NestRec,
    `IxCK.Kernel.Model.Inductives.Uniform.NestRecCls,
    `IxCK.Kernel.Model.Inductives.Uniform.Recursor,
    `IxCK.Kernel.Model.Inductives.Uniform.SetModel,
    `IxCK.Kernel.Model.Inductives.Uniform.HoleMono,
    `IxCK.Kernel.Model.Inductives.Uniform.HoleAcc,
    `IxCK.Kernel.Model.Inductives.Uniform.FieldsEqOn,
    `IxCK.Kernel.Model.Inductives.Uniform.TeleAcc,
    `IxCK.Kernel.Model.Inductives.Uniform.LfpClause,
    `IxCK.Kernel.Model.Inductives.Uniform.WhnfJudge,
    `IxCK.Kernel.Model.Inductives.Uniform.PosDerivJ,
    `IxCK.Kernel.Model.Inductives.Uniform.PosTeleAcc,
    `IxCK.Kernel.Model.Inductives.Uniform.TransferExperiment,
    `IxCK.Kernel.Model.Inductives.Uniform.SubstAV,
    `IxCK.Kernel.Model.Inductives.Uniform.RecLeaf,
    `IxCK.Kernel.Model.Inductives.Uniform.Tower,
    `IxCK.Kernel.Model.Inductives.Uniform.BlockRecord,
    `IxCK.Kernel.Model.Inductives.Uniform.DeclBlockStep]

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith uniformModules uniformImportAllowlist uniformElabImports uniformImportDenylist

#guard_module_axioms
  IxCK.Kernel.SetTheory.Derive.LfpTuple
  IxCK.Kernel.Model.Inductives.Uniform.Access
  IxCK.Kernel.Model.Inductives.Uniform.HoleClose
  IxCK.Kernel.Model.Inductives.Uniform.GraphRec
  IxCK.Kernel.Model.Inductives.Uniform.UnionRec
  IxCK.Kernel.Model.Inductives.Uniform.NestRec
  IxCK.Kernel.Model.Inductives.Uniform.NestRecCls
  IxCK.Kernel.Model.Inductives.Uniform.Recursor
  IxCK.Kernel.Model.Inductives.Uniform.SetModel
  IxCK.Kernel.Model.Inductives.Uniform.HoleMono
  IxCK.Kernel.Model.Inductives.Uniform.HoleAcc
  IxCK.Kernel.Model.Inductives.Uniform.FieldsEqOn
  IxCK.Kernel.Model.Inductives.Uniform.TeleAcc
  IxCK.Kernel.Model.Inductives.Uniform.LfpClause
  IxCK.Kernel.Model.Inductives.Uniform.WhnfJudge
  IxCK.Kernel.Model.Inductives.Uniform.PosDerivJ
  IxCK.Kernel.Model.Inductives.Uniform.PosTeleAcc
  IxCK.Kernel.Model.Inductives.Uniform.TransferExperiment
  IxCK.Kernel.Model.Inductives.Uniform.SubstAV
  IxCK.Kernel.Model.Inductives.Uniform.RecLeaf
  IxCK.Kernel.Model.Inductives.Uniform.Tower
  IxCK.Kernel.Model.Inductives.Uniform.BlockRecord
  IxCK.Kernel.Model.Inductives.Uniform.DeclBlockStep

/-! ## Exact axiom fences for headline theorems (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Kernel.SetTheory.lfpTuple_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.SetTheory.lfpTuple_fixed

/-- info: 'Ix.Kernel.SetTheory.lfpTuple_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.SetTheory.lfpTuple_induction

/-- info: 'Ix.Kernel.SetTheory.AccIter.closed_of_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.SetTheory.AccIter.closed_of_acc

/-- info: 'Ix.Kernel.Model.Uniform.Algebra.Sound.iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.Algebra.Sound.iota

/-- info: 'Ix.Kernel.Model.Uniform.app_lfpFamSet_tagged_eq_lfpTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.app_lfpFamSet_tagged_eq_lfpTuple

/-- info: 'Ix.Kernel.Model.Uniform.denoteMeta_congr_of_memberFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.denoteMeta_congr_of_memberFree

/-- info: 'Ix.Kernel.Model.Uniform.posFieldD_redJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.posFieldD_redJ

/-- info: 'Ix.Kernel.Model.Uniform.posFieldD_accJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.posFieldD_accJ

/-- info: 'Ix.Kernel.Model.Uniform.posTeleD_redJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.posTeleD_redJ

/-- info: 'Ix.Kernel.Model.Uniform.posTeleD_accJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.posTeleD_accJ

/-- info: 'Ix.Kernel.Model.Uniform.ctor_fitAcc_of_posTeleD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.ctor_fitAcc_of_posTeleD

/-- info: 'Ix.Kernel.Model.Uniform.fitAcc_lfpTuple_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.fitAcc_lfpTuple_fixed

/--
info: 'Ix.Kernel.Model.Uniform.TransferExperiment.ctorNf_spine_reads_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.TransferExperiment.ctorNf_spine_reads_eq

/--
info: 'Ix.Kernel.Model.Uniform.TransferExperiment.evenOdd_rulesJW_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.TransferExperiment.evenOdd_rulesJW_model

/-- info: 'Ix.Kernel.Model.Uniform.blockRecAVI_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.blockRecAVI_facts

/-- info: 'Ix.Kernel.Model.Uniform.depCaseAV_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.depCaseAV_facts

/-- info: 'Ix.Kernel.Model.Uniform.uniform_eta_of_lfpClause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.uniform_eta_of_lfpClause

/-- info: 'Ix.Kernel.Model.Uniform.uniformFormerBodyAV_eq_lfpTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.uniformFormerBodyAV_eq_lfpTuple

/-- info: 'Ix.Kernel.Model.Uniform.declUniformBlockJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.declUniformBlockJ

/-- info: 'Ix.Kernel.Model.Uniform.declUniformBlock_rulesJW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.declUniformBlock_rulesJW

/-- info: 'Ix.Kernel.Model.Uniform.declUniformBlock_rulesJNDW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.declUniformBlock_rulesJNDW

/-- info: 'Ix.Kernel.Model.Uniform.declUniformBlock_runJW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.declUniformBlock_runJW

/-- info: 'Ix.Kernel.Model.Uniform.blockModel_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Model.Uniform.blockModel_exists

end Ix.Kernel.UniformIndAudit

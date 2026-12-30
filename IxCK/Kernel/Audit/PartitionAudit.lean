import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports

/-!
# Axiom and import audit for partition coherence (`K1–K5`) and `Red.deltaThm` elimination

Verifies:
1. All three modules (`IxCK.Kernel.Rules.ThmBlind`, `IxCK.Kernel.Verify.CoreFastThmBlind`,
   `IxCK.Kernel.Model.PartitionCoherence`) stay strictly inside the kernel import
   allowlist (no Mathlib, no `Lean` outside the ruled elaboration-time importer, no
   `Admission`/`Audit` imports).
2. Every safe declaration across these modules and the uniform-block weakening modules
   (`IxCK.Kernel.Semantics.WeakenU.*`) depends only on Lean's standard
   logical axioms `[propext, Classical.choice, Quot.sound]` (`#guard_module_axioms`).
3. Every headline theorem is explicitly fenced with `#guard_kernel_axioms`.
-/

namespace Ix.Kernel.PartitionAudit

private def partitionImportAllowlist : Array Lean.Name :=
  #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]

private def partitionElabImports : Ix.Kernel.Audit.ElaborationImports :=
  { importers := #[`IxCK.Kernel.BasisGen], allowed := #[`Init, `Std, `Lean, `IxCK.Kernel] }

private def partitionImportDenylist : Array Lean.Name :=
  #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit]

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Rules.ThmBlind, `IxCK.Kernel.Verify.CoreFastThmBlind, `IxCK.Kernel.Model.PartitionCoherence] partitionImportAllowlist partitionElabImports partitionImportDenylist

#guard_module_axioms
  IxCK.Kernel.Rules.ThmBlind
  IxCK.Kernel.Verify.CoreFastThmBlind
  IxCK.Kernel.Model.PartitionCoherence
  IxCK.Kernel.Semantics.WeakenU.Core
  IxCK.Kernel.Semantics.WeakenU.Stages
  IxCK.Kernel.Semantics.WeakenU.Pos
  IxCK.Kernel.Semantics.WeakenU.Recs
  IxCK.Kernel.Semantics.WeakenU.Shape
  IxCK.Kernel.Semantics.WeakenU.Block

#guard_kernel_axioms Ix.Kernel.k1_thm_placeholder_coherent [propext, Classical.choice]
#guard_kernel_axioms Ix.Kernel.checkDeclTrieFinal_step_rulesJND [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.foldRulesRoutesND [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.DeclRunJ.weaken_thmBlind_indRoutes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.DeclUniformRunJ.weakenU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.DeclRunJ.congr_cohEquiv_uniform [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.DeclRunJ.congr_thmEquiv_uniform [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.DeclRunJ.weaken_coherent_uniform [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.DeclRunJ.weaken_thmBlind_uniform [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.declRunJ_preserves_noProjFnNames_uniform [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.foldRulesUniformND [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.declStep_preservesTU_rulesJND [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.declRunJ_preserves_natOpGuardInv_uniform [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_owned_step_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_owned_idemp_step_envModelT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.advanceAssumed_preserves_envExtThmBlind [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_step_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_fold_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_fold_envModelT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.leafStep_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.leafScheduleFrom_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_glued_model_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_leaf_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_leaf_no_proof_of_Empty [propext, Classical.choice, Quot.sound]

end Ix.Kernel.PartitionAudit

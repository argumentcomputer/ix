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
2. Every safe declaration across all three modules depends only on Lean's standard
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
run_cmd Ix.Kernel.Audit.checkImportsWith
  #[`IxCK.Kernel.Rules.ThmBlind,
    `IxCK.Kernel.Verify.CoreFastThmBlind,
    `IxCK.Kernel.Model.PartitionCoherence]
  partitionImportAllowlist partitionElabImports partitionImportDenylist

#guard_module_axioms
  IxCK.Kernel.Rules.ThmBlind
  IxCK.Kernel.Verify.CoreFastThmBlind
  IxCK.Kernel.Model.PartitionCoherence

#guard_kernel_axioms Ix.Kernel.Rules.no_deltaThm_eraseThmVals [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Rules.redND_to_red [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Rules.defEqND_to_defEq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Rules.inferND_to_infer [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.whnfFinal_sound_thmBlind [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.inferFinal_sound_thmBlind [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.isDefEqFinal_sound_thmBlind [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.fastOpsPack_rulesJND [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkDeclTrieFinal_step_rulesJND [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.foldRulesRoutesND [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.DeclRunJ.congr_thmEquiv_indRoutes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Semantics.DeclRunJ.weaken_thmBlind_indRoutes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_owned_step_envModelT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.advanceAssumed_preserves_envExtThmBlind [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.k1_thm_placeholder_coherent [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.k2_nativeCaps_multiCtor_default [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.k3_modeled_members_default_caps_no_table [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.k4_recInfo_coherent_iff_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.k5_coherent_toConstantVal_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_fold_envModelT [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_glued_model_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_leaf_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.partition_leaf_no_proof_of_Empty [propext, Classical.choice, Quot.sound]

end Ix.Kernel.PartitionAudit

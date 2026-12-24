import IxCK.Kernel.Semantics.DeclWeaken
import IxCK.Kernel.Model.DeclWeakenRules
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports

/-!
# Axiom and import audit for `IxCK` declaration weakening (`DeclRunJ.weaken`)

Verifies:
1. Both `IxCK.Kernel.Semantics.DeclWeaken` and `IxCK.Kernel.Model.DeclWeakenRules`
   stay strictly inside the kernel import allowlist (no Mathlib, no `IxVMRefinement`,
   no `Ix`, no `Aiur`, no `Lean` outside the ruled elaboration-time importer, and no
   `Admission`/`Audit` imports).
2. Every safe declaration across `IxCK.Kernel.Semantics.DeclWeaken` and
   `IxCK.Kernel.Model.DeclWeakenRules` depends only on Lean's standard logical axioms
   `[propext, Classical.choice, Quot.sound]` (`#guard_module_axioms`).
3. Every headline declaration-weakening theorem has its exact axiom set pinned via
   `#guard_msgs` `#print axioms`.
-/

namespace Ix.Kernel.DeclWeakenAudit

private def declWeakenImportAllowlist : Array Lean.Name :=
  #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]

private def declWeakenElabImports : Ix.Kernel.Audit.ElaborationImports :=
  { importers := #[`IxCK.Kernel.BasisGen], allowed := #[`Init, `Std, `Lean, `IxCK.Kernel] }

private def declWeakenImportDenylist : Array Lean.Name :=
  #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit]

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Semantics.DeclWeaken, `IxCK.Kernel.Model.DeclWeakenRules] declWeakenImportAllowlist declWeakenElabImports declWeakenImportDenylist

#guard_module_axioms
  IxCK.Kernel.Semantics.DeclWeaken
  IxCK.Kernel.Model.DeclWeakenRules

/-! ## Exact axiom fences for headline weakening theorems -/

/-- info: 'Ix.Kernel.Semantics.ConstantValRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.ConstantValRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.ValueFrontRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.ValueFrontRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclThmRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclThmRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclOpaqueRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclOpaqueRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclDefnRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclDefnRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclAxiomRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclAxiomRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclBasisRun.weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclBasisRun.weaken

/-- info: 'Ix.Kernel.Semantics.DeclIndRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclIndRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclNativeRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclNativeRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclNativeNoRecRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclNativeNoRecRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclRecTwinRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclRecTwinRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.IndRoutesJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.IndRoutesJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclRunJ.weaken_rulesJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclRunJ.weaken_rulesJ

/-- info: 'Ix.Kernel.Semantics.DeclRunJ.weaken_rulesJ_modeled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclRunJ.weaken_rulesJ_modeled

/-- info: 'Ix.Kernel.Semantics.DeclRunJ.weaken_rulesJ_indRoutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Semantics.DeclRunJ.weaken_rulesJ_indRoutes

end Ix.Kernel.DeclWeakenAudit

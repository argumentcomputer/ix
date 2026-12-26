import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports
import IxCK.Kernel.Binding.BitVecEqns
import IxCK.Kernel.Binding.Witness

/-! # Axiom and import audit for `IxCK.Kernel.Binding`

Verifies that:
1. Every safe declaration across all seven standalone native-op equation and
   witness modules (`Spec`, `EqnsKit`, `Defs`, `IntEqns`, `StrEqns`,
   `BitVecEqns`, `Witness`) depends on no axiom beyond Lean's three standard
   logical axioms (`[propext, Classical.choice, Quot.sound]`).
2. The transitive import closure of `IxCK.Kernel.Binding.BitVecEqns` and
   `IxCK.Kernel.Binding.Witness` stays strictly within the kernel import
   allowlist (`Init`, `Std`, `IxCK.Kernel`, `IxCK.Address.Core`,
   `IxCK.Ixon.Types`, with `Lean` permitted only below `IxCK.Kernel.BasisGen`'s
   elaboration-time `meta import`, and denying `IxCK.Kernel.Admission` /
   `IxCK.Kernel.Audit`), with zero `IxVMRefinement`, `Ix`, `Aiur`, or `Mathlib`
   dependencies. -/

#guard_module_axioms
  IxCK.Kernel.Binding.Spec
  IxCK.Kernel.Binding.EqnsKit
  IxCK.Kernel.Binding.Defs
  IxCK.Kernel.Binding.IntEqns
  IxCK.Kernel.Binding.StrEqns
  IxCK.Kernel.Binding.BitVecEqns
  IxCK.Kernel.Binding.Witness.Defs
  IxCK.Kernel.Binding.Witness.Chunks1a
  IxCK.Kernel.Binding.Witness.Chunks1b1
  IxCK.Kernel.Binding.Witness.Chunks1b2
  IxCK.Kernel.Binding.Witness.Chunks2a
  IxCK.Kernel.Binding.Witness.Chunks2b
  IxCK.Kernel.Binding.Witness.Chunks2c
  IxCK.Kernel.Binding.Witness.Chunks2d
  IxCK.Kernel.Binding.Witness.Chunks3a
  IxCK.Kernel.Binding.Witness.Chunks3b
  IxCK.Kernel.Binding.Witness.Chunks3c
  IxCK.Kernel.Binding.Witness.Chunks3
  IxCK.Kernel.Binding.Witness.Chunks4a1
  IxCK.Kernel.Binding.Witness.Chunks4a2
  IxCK.Kernel.Binding.Witness.Chunks4a
  IxCK.Kernel.Binding.Witness.Chunks4b1
  IxCK.Kernel.Binding.Witness.Chunks4b2
  IxCK.Kernel.Binding.Witness.Chunks4b
  IxCK.Kernel.Binding.Witness.Chunks5
  IxCK.Kernel.Binding.Witness.Chunks6a
  IxCK.Kernel.Binding.Witness.Chunks6b
  IxCK.Kernel.Binding.Witness.Chunks6
  IxCK.Kernel.Binding.Witness.PostChecks
  IxCK.Kernel.Binding.Witness.Eqns1
  IxCK.Kernel.Binding.Witness.Eqns2
  IxCK.Kernel.Binding.Witness.Eqns3
  IxCK.Kernel.Binding.Witness

#guard_kernel_axioms Ix.Kernel.Binding.binding_108_witness [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Binding.synthEnv_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Binding.synthEnv_consistent [propext, Classical.choice, Quot.sound]

private def bindingImportAllowlist : Array Lean.Name :=
  #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]

private def bindingElabImports : Ix.Kernel.Audit.ElaborationImports :=
  { importers := #[`IxCK.Kernel.BasisGen], allowed := #[`Init, `Std, `Lean, `IxCK.Kernel] }

private def bindingImportDenylist : Array Lean.Name :=
  #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit]

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Binding.BitVecEqns, `IxCK.Kernel.Binding.Witness] bindingImportAllowlist bindingElabImports bindingImportDenylist

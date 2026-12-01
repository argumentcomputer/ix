import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports
import IxCK.Kernel.Binding.BitVecEqns

/-! # Axiom and import audit for `IxCK.Kernel.Binding`

Verifies that:
1. Every safe declaration across all six standalone native-op equation modules
   (`Spec`, `EqnsKit`, `Defs`, `IntEqns`, `StrEqns`, `BitVecEqns`) depends on
   no axiom beyond Lean's three standard logical axioms
   (`[propext, Classical.choice, Quot.sound]`).
2. The transitive import closure of `IxCK.Kernel.Binding.BitVecEqns` stays
   strictly within the kernel import allowlist (`Init`, `Std`, `IxCK.Kernel`,
   `IxCK.Address.Core`, `IxCK.Ixon.Types`, with `Lean` permitted only below
   `IxCK.Kernel.BasisGen`'s elaboration-time `meta import`, and denying
   `IxCK.Kernel.Admission` / `IxCK.Kernel.Audit`), with zero `IxVMRefinement`,
   `Ix`, `Aiur`, or `Mathlib` dependencies. -/

#guard_module_axioms
  IxCK.Kernel.Binding.Spec
  IxCK.Kernel.Binding.EqnsKit
  IxCK.Kernel.Binding.Defs
  IxCK.Kernel.Binding.IntEqns
  IxCK.Kernel.Binding.StrEqns
  IxCK.Kernel.Binding.BitVecEqns

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith
  #[`IxCK.Kernel.Binding.BitVecEqns]
  #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]
  { importers := #[`IxCK.Kernel.BasisGen],
    allowed := #[`Init, `Std, `Lean, `IxCK.Kernel] }
  #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit]

import IxCK.Kernel.Audit.Roots
import IxCK.Kernel.Admission.UniformFidelity
import IxCK.Kernel.Admission.UniformTierProof
import IxCK.Kernel.Admission.BlockFidelity

/-! # Import, axiom and runtime boundaries of the uniform artifact checker -/

#guard_module_axioms
  IxCK.Kernel.Ixon.DefinitionOrder
  IxCK.Kernel.Ixon.DefinitionRead
  IxCK.Kernel.Verify.BinderFidelity
  IxCK.Kernel.Verify.Cached.RecErasure
  IxCK.Kernel.Verify.Cached.StoredRecErasure
  IxCK.Kernel.Verify.Cached.FormerFidelity
  IxCK.Kernel.Verify.Cached.ConstructorFidelity
  IxCK.Kernel.Admission.RecursorRead
  IxCK.Kernel.Admission.TwinFidelity
  IxCK.Kernel.Admission.MemberFidelity
  IxCK.Kernel.Admission.MemberCoverage
  IxCK.Kernel.Admission.ValueFidelity
  IxCK.Kernel.Admission.BlockFidelity
  IxCK.Kernel.Admission.Except
  IxCK.Kernel.Ixon.StoredRead
  IxCK.Kernel.Ixon.PreludeStored
  IxCK.Kernel.Frontend.PrepareStored
  IxCK.Kernel.Cached.UniformBlock
  IxCK.Kernel.Cached.UniformFold
  IxCK.Kernel.Verify.Cached.UniformBlock
  IxCK.Kernel.Verify.Cached.UniformPush
  IxCK.Kernel.Verify.Cached.StoredSound
  IxCK.Kernel.Verify.Frontend.PrepareStored
  IxCK.Kernel.Admission.StoredRead
  IxCK.Kernel.Admission.Uniform
  IxCK.Kernel.Admission.UniformProof
  IxCK.Kernel.Admission.UniformFidelity
  IxCK.Kernel.Admission.UniformTier
  IxCK.Kernel.Admission.UniformTierProof

#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_fidelity [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformTieredUsing_fidelity [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformTieredUsing_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.inferTypeCore_binderFidelity [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.readUniform_primary [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.StoredRecFidelity.ruleAt [propext, Quot.sound]
#guard_kernel_axioms Ix.Kernel.checkBlockTail_recursors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkBlockPassTail_formers [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkBlockPassTail_constructor_lookups [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkIndDeclUFC_run [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDeclsStored_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_input [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.readUniform_nonempty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_inductive [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformTieredUsing_inductive [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.readRecordBare_inductive_stored [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_consts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformWith_no_False_theorem [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformUnder_strict_of_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformTieredUsingUnder_strict_of_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformTiered_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkUniformTieredUsing_ok [propext, Classical.choice, Quot.sound]

open Ix.Kernel.Audit in
#guard_msgs (drop info) in
run_cmd checkImportsWith #[`IxCK.Kernel.Admission.UniformTier] importAllowlist elaborationImports (importDenylist ++ #[`IxCK.Kernel.Admission.UniformProof, `IxCK.Kernel.Admission.UniformTierProof,
    `IxCK.Kernel.Admission.UniformFidelity, `IxCK.Kernel.Admission.ValueFidelity,
    `IxCK.Kernel.Admission.MemberFidelity, `IxCK.Kernel.Admission.MemberCoverage,
    `IxCK.Kernel.Admission.TwinFidelity, `IxCK.Kernel.Admission.RecursorRead, `IxCK.Kernel.Admission.BlockFidelity])

open Ix.Kernel.Audit in
#guard_msgs (drop info) in
run_cmd checkImportsWith #[`IxCK.Kernel.Admission.BlockFidelity] proofImportAllowlist elaborationImports

/-- info: runtime closure of [Ix.Kernel.Admission.checkUniformWith,
 Ix.Kernel.Admission.checkUniformUnder,
 Ix.Kernel.Admission.checkUniformTieredUsing,
 Ix.Kernel.Admission.checkUniformTieredUsingUnder]: 16929 compiled functions; inherited externs 118, implemented_by 0, unsafe 43, csimp 15; ruled computed_field 31, implemented_by 1, csimp 63 -/
#guard_msgs (whitespace := lax) in
open Ix.Kernel.Audit in
run_cmd checkRuntimeWith #[``Ix.Kernel.Admission.checkUniformWith,
  ``Ix.Kernel.Admission.checkUniformUnder, ``Ix.Kernel.Admission.checkUniformTieredUsing,
  ``Ix.Kernel.Admission.checkUniformTieredUsingUnder] runtimeAllowlist runtimeRulings

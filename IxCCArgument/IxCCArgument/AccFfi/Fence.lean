import IxCCArgument.AccFfi.Claim
import IxCCArgument.AccFfi.Codec
import IxCCArgument.AccFfi.StaticCheck
import IxCCArgument.AccFfi.SafeStepsBridge
import IxCCArgument.AccFfi.Verify
import IxCCArgument.AccFfi.Soundness
import IxCCArgument.AccFfi.IxmpWitness
import IxCCArgument.AccFfi.LinkVerify

/-!
# Strict Trust-Boundary Axiom Fences for Argument-Carrying FFI (`IxCCArgument.AccFfi.Fence`)

Machine-checked `#guard_msgs in #print axioms` fences verifying that EVERY public
theorem across the entire `AccFfi` stack depends strictly on
`⊆ [propext, Classical.choice, Quot.sound]`, with:
- ZERO `sorryAx`,
- ZERO custom `axiom`,
- ZERO `Lean.ofReduceBool` (`native_decide`),
- ZERO `Lean.trustCompiler`.
-/

namespace IxCC.Argument.AccFfi.Fence

/-! ## 1. `Claim.lean` & `Codec.lean` Fences -/

/-- info: 'IxCC.Argument.AccFfi.accFfiPolicy_allows_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.accFfiPolicy_allows_eq_true_iff

/-- info: 'IxCC.Argument.AccFfi.decodeAccFfiClaim_encodeAccFfiClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiClaim_encodeAccFfiClaim

/-- info: 'IxCC.Argument.AccFfi.decodeAccFfiClaim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiClaim_eq

/--
info: 'IxCC.Argument.AccFfi.decodeAccFfiArtifact_encodeAccFfiArtifact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiArtifact_encodeAccFfiArtifact

/-- info: 'IxCC.Argument.AccFfi.decodeAccFfiArtifact_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiArtifact_eq

/-- info: 'IxCC.Argument.AccFfi.accFfiClaim_disjoint_from_ixClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.accFfiClaim_disjoint_from_ixClaim

/-- info: 'IxCC.Argument.AccFfi.accFfiArtifact_disjoint_from_ixClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.accFfiArtifact_disjoint_from_ixClaim

/--
info: 'IxCC.Argument.AccFfi.accFfiClaim_disjoint_from_unifiedBinaryCert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.accFfiClaim_disjoint_from_unifiedBinaryCert

/--
info: 'IxCC.Argument.AccFfi.accFfiArtifact_disjoint_from_unifiedBinaryCert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.accFfiArtifact_disjoint_from_unifiedBinaryCert

/-! ## 2. `StaticCheck.lean` & `IxmpWitness.lean` Fences -/

/-- info: 'IxCC.Argument.AccFfi.checkCodeSafe_ok_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.checkCodeSafe_ok_bounds

/-- info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_add_n_codeSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_add_n_codeSafe

/-- info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_sub_n_codeSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_sub_n_codeSafe

/-- info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_addmul1_adx_codeSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_addmul1_adx_codeSafe

/-- info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_addmul2_adx_codeSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_addmul2_adx_codeSafe

/--
info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_add_n_safeStepsContract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_add_n_safeStepsContract

/--
info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_sub_n_safeStepsContract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_sub_n_safeStepsContract

/--
info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_addmul1_adx_safeStepsContract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_addmul1_adx_safeStepsContract

/--
info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_addmul2_adx_safeStepsContract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_addmul2_adx_safeStepsContract

/-! ## 3. `SafeStepsBridge.lean` Fences -/

/--
info: 'IxCC.Argument.AccFfi.SafeStepsExternContract.frame_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.SafeStepsExternContract.frame_preserved

/-- info: 'IxCC.Argument.AccFfi.SafeStepsExternContract.of_callSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.SafeStepsExternContract.of_callSpec

/-- info: 'IxCC.Argument.AccFfi.safeSteps_extern_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.safeSteps_extern_call_sound

/-- info: 'IxCC.Argument.AccFfi.linked_extern_elf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.linked_extern_elf_sound

/-! ## 4. `Verify.lean` Negative & Positive Fences -/

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfiArtifact_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfiArtifact_ok_spec

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfi_rejects_header_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfi_rejects_header_only

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfi_rejects_vk_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfi_rejects_vk_mismatch

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfi_rejects_code_tamper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfi_rejects_code_tamper

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfi_rejects_spec_tamper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfi_rejects_spec_tamper

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfi_rejects_policy_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfi_rejects_policy_violation

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfi_rejects_unsafe_cfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfi_rejects_unsafe_cfg

/-! ## 5. `Soundness.lean` & `LinkVerify.lean` Capstones -/

/-- info: 'IxCC.Argument.AccFfi.acc_ffi_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.acc_ffi_capstone

/-- info: 'IxCC.Argument.AccFfi.acc_ffi_capstone_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.acc_ffi_capstone_qrom

/-- info: 'IxCC.Argument.AccFfi.linkVerifiedAccFfi_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.linkVerifiedAccFfi_sound

end IxCC.Argument.AccFfi.Fence

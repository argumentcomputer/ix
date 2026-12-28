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

/-- info: 'IxCC.Argument.AccFfi.externAbi_wfBool_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.externAbi_wfBool_eq_true_iff

/-- info: 'IxCC.Argument.AccFfi.accFfiPolicy_allows_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.accFfiPolicy_allows_eq_true_iff

/-- info: 'IxCC.Argument.AccFfi.decodeAccFfiClaim_encodeAccFfiClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiClaim_encodeAccFfiClaim

/-- info: 'IxCC.Argument.AccFfi.decodeAccFfiClaim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiClaim_eq

/-- info: 'IxCC.Argument.AccFfi.encodeAccFfiClaim_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.encodeAccFfiClaim_injective

/--
info: 'IxCC.Argument.AccFfi.decodeAccFfiClaim_rejects_truncated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiClaim_rejects_truncated

/--
info: 'IxCC.Argument.AccFfi.decodeAccFfiClaim_rejects_trailing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiClaim_rejects_trailing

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

/-- info: 'IxCC.Argument.AccFfi.encodeAccFfiArtifact_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.encodeAccFfiArtifact_injective

/-- info: 'IxCC.Argument.AccFfi.decodeAccFfiArtifact_rejects_truncated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiArtifact_rejects_truncated

/-- info: 'IxCC.Argument.AccFfi.decodeAccFfiArtifact_rejects_trailing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiArtifact_rejects_trailing

/-- info: 'IxCC.Argument.AccFfi.decodeAccFfiArtifact_rejects_bad_magic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.decodeAccFfiArtifact_rejects_bad_magic

/-- info: 'IxCC.Argument.AccFfi.accFfi_tags_disjoint_from_tagRegistry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.accFfi_tags_disjoint_from_tagRegistry

/--
info: 'IxCC.Argument.AccFfi.accFfiClaim_peekHeader_unallocated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.accFfiClaim_peekHeader_unallocated

/-- info: 'IxCC.Argument.AccFfi.accFfiArtifact_peekHeader_unallocated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.accFfiArtifact_peekHeader_unallocated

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

/-- info: 'IxCC.Argument.AccFfi.rspDepthDelta_pop_rsp_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.rspDepthDelta_pop_rsp_none

/-- info: 'IxCC.Argument.AccFfi.checkCodeSafe_ok_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.checkCodeSafe_ok_bounds

/-- info: 'IxCC.Argument.AccFfi.checkCodeSafe_ok_abi_and_ct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.checkCodeSafe_ok_abi_and_ct

/-- info: 'IxCC.Argument.AccFfi.checkCodeSafe_rejects_pop_rsp_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.checkCodeSafe_rejects_pop_rsp_sample

/--
info: 'IxCC.Argument.AccFfi.checkCodeSafe_rejects_sub_pop_rsp_sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.checkCodeSafe_rejects_sub_pop_rsp_sample

/--
info: 'IxCC.Argument.AccFfi.checkCodeSafe_rejects_unaligned_rsp_sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.checkCodeSafe_rejects_unaligned_rsp_sample

/--
info: 'IxCC.Argument.AccFfi.checkCodeSafe_rejects_ct_violations_sample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.checkCodeSafe_rejects_ct_violations_sample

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
info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_add_n_return_slot_satisfiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_add_n_return_slot_satisfiable

/--
info: 'IxCC.Argument.AccFfi.IxmpWitness.ixmp_add_n_linked_extern_nonvac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.ixmp_add_n_linked_extern_nonvac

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

/-- info: 'IxCC.Argument.AccFfi.IxmpWitness.mkIxmpAddNClaim_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.mkIxmpAddNClaim_wf

/-- info: 'IxCC.Argument.AccFfi.IxmpWitness.mkIxmpSubNClaim_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.mkIxmpSubNClaim_wf

/-- info: 'IxCC.Argument.AccFfi.IxmpWitness.mkIxmpAddMul1Claim_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.mkIxmpAddMul1Claim_wf

/-- info: 'IxCC.Argument.AccFfi.IxmpWitness.mkIxmpAddMul2Claim_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.IxmpWitness.mkIxmpAddMul2Claim_wf

/-! ## 3. `SafeStepsBridge.lean` Fences -/

/-- info: 'IxCC.Argument.AccFfi.specRun_preserves_unwritable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.specRun_preserves_unwritable

/-- info: 'IxCC.Argument.AccFfi.byteRun_writable_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.byteRun_writable_mono

/-- info: 'IxCC.Argument.AccFfi.byteRun_of_text_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.byteRun_of_text_slice

/-- info: 'IxCC.Argument.AccFfi.specRun_of_text_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.specRun_of_text_slice

/-- info: 'IxCC.Argument.AccFfi.eventually_stepAt_to_specRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.eventually_stepAt_to_specRun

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

/-- info: 'IxCC.Argument.AccFfi.committedProdVkPin?_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.committedProdVkPin?_size

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfiV7Stark_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfiV7Stark_ok_spec

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfiArtifact_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfiArtifact_ok_spec

/-- info: 'IxCC.Argument.AccFfi.verifyAccFfiProduction_ok_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfiProduction_ok_spec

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

/--
info: 'IxCC.Argument.AccFfi.verifyAccFfi_rejects_invalid_or_vacuous_vk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfi_rejects_invalid_or_vacuous_vk

/--
info: 'IxCC.Argument.AccFfi.verifyAccFfiProduction_rejects_unpinned_vk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAccFfiProduction_rejects_unpinned_vk

/-! ## 5. `Soundness.lean` & `LinkVerify.lean` Capstones -/

/-- info: 'IxCC.Argument.AccFfi.acc_ffi_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.acc_ffi_capstone

/-- info: 'IxCC.Argument.AccFfi.acc_ffi_production_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.acc_ffi_production_capstone

/-- info: 'IxCC.Argument.AccFfi.acc_ffi_capstone_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.acc_ffi_capstone_qrom

/-- info: 'IxCC.Argument.AccFfi.acc_ffi_hashOnly_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.acc_ffi_hashOnly_sound

/-- info: 'IxCC.Argument.AccFfi.verifyAndPackageArtifacts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.verifyAndPackageArtifacts_sound

/-- info: 'IxCC.Argument.AccFfi.linkVerifiedAccFfi_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.linkVerifiedAccFfi_sound

/--
info: 'IxCC.Argument.AccFfi.linkVerifiedAccFfi_rejects_reserved_symbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxCC.Argument.AccFfi.linkVerifiedAccFfi_rejects_reserved_symbol

end IxCC.Argument.AccFfi.Fence

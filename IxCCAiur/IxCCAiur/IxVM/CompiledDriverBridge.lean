import IxCCAiur.IxVM.CompiledDriverBridge.CoreCertAndRom
import IxCCAiur.IxVM.CompiledDriverBridge.VSetAndStrict
import IxCCAiur.IxVM.CompiledDriverBridge.StageAStream

/-! # Certified Driver-to-CompiledEndToEnd Bridge (`IxCCAiur.IxVM.CompiledDriverBridge`)

These driver theorems are conditional. The stream-eliminating per-chip route
requires a clocked simulation for the actual linked functions (`hBound`).
The library checks alone do not instantiate the theorems for a pinned package.

1. **Automatic Single-Entry & Certificate Construction:**
   - `linkTypedWithEnv_prepared_entries_eq`: proves `l.prepared.entries = [l.entry]` directly
     from `Driver.linkTypedWithEnv ... = .ok l` and `CertifiedCutoverHyps.aliasSelected`.
   - `certifiedIxVMLinkedBelow_of_certifiedCutover` and `certifiedIxVMLinkedBelow_of_driverCertified`:
     construct `CompiledVerifyBridge.CertifiedIxVMLinkedBelow` directly from
     `Driver.frontCertified` + `Driver.linkTypedWithEnv` +
     `(CertifiedBuild.evaluateCertifiedCutoverChecks ...).mandatoryOk = true` +
     `Translate.checkTranslatorBinding` + translator execution `hRunTrans` +
     `CertifiedBindings23.CertifiedBindings23Cert` (across all 23 certified bindings via
     `BoundHookBelow`).
2. **Driver-Certified End-to-End Classical Byte-ROM Soundness (16-Scalar-Field `--params-entry` ABI):**
   - `compiled_ixvm_driver_single_run_soundness` (and `_strict`, `_hfuel55` variants):
     composes the certified driver directly with `.ixa`/VK pinning (`ixvmClaimLength = 10`) and
     CertiFRI's classical byte-ROM single-run tight bound (`min 1 (tightBound ...)`).
   - `compiled_ixvm_driver_two_run_soundness` (and `_strict`, `_hfuel55` variants):
     composes the certified driver directly with `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`,
     `.ixa`/VK pinning, and CertiFRI's classical byte-ROM `twoBatchExperiment` into
     `IxVMTwoRunConclusion V dA dB`.
3. **Driver-Certified Probabilistic Random-Oracle `VSet.{u}` `no-False` Headlines:**
   - `compiled_ixvm_driver_single_run_no_False_prob` (and `_strict`),
   - `compiled_ixvm_driver_two_run_no_False_prob` (and `_strict`, with `ModulesArtifact`),
     proving under `Ix.Kernel.VSet.OmegaUniverses.{u}` that the probability a bounded-query
     byte-ROM adversary produces an accepted proof of any self-contained `False`-typed `Check`
     claim without triggering a run-tied BLAKE3 collision (or channel-7 advice remap) is bounded
     by CertiFRI's single-run / two-run tight bound.

All headline theorems depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledDriverBridge

/-! ## Section 4: Mechanical Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fields16_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fields16_withCap_fused_stream_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fields16_withCap_fused_stream

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_withCap_fused_stream

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.linkTypedWithEnv_prepared_entries_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkTypedWithEnv_prepared_entries_eq

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelow_of_driverCertified

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertifiedOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelow_of_driverCertifiedOpt

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertifiedFused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelow_of_driverCertifiedFused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_soundness_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness_hfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_soundness_hfuel55

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_hfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_hfuel55

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_soundness_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.strictOk_parts_opt_cdb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictOk_parts_opt_cdb

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_c_driver_opt_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_ixvm_c_driver_opt_ok

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_c_driver_fused_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_ixvm_c_driver_fused_ok

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fields16_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_fidelity_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_fidelity_soundness

end IxCCAiur.IxVM.CompiledDriverBridge

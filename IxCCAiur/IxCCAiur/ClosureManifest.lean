import IxCCAiur.IxVM.ReceiptConsumers
import IxCCAiur.IxVM.RecursorIndex
import IxCCAiur.IxVM.RoleAgreement
import IxCCAiur.IxVM.ParamsChannels
import IxCCAiur.IxVM.ShardManifest
import IxCCAiur.IxVM.LevelReading
import IxCCAiur.IxVM.ApplicationReading
import IxCK.Kernel.Audit.ClosureManifest
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.CollectorKeys
import IxCCAiur.IxVM.ConsistencyCorollary
import IxCCAiur.IxVMCertChain
import IxCCAiur.CertifiedBuild
import IxCCAiur.CertifiedBindings23
import IxCCAiur.Translate.PureVerifyBridge
import IxCCAiur.GeneralDriverSound
import IxCCAiur.IxVM.CompiledDriverBridge

/-! # The definitional closure of compiled IxVM-C, pinned (91 roots)

Pins the kernel-level definitional closure of all 60 public compiled IxVM-C subjects, headline
soundness variants, sharded/partition-glued theorems, run-hashed `no-False` corollaries, certified
build gates, driver-certified probabilistic theorems, and `CD3RootAgreement` front bridges:
* installed annotation wrappers in an accepted binding (`verifyBindingStore_wrappers`),
* the collector and the three prepared claims preserve the empty key override table,
* `IxCCAiur.IxVM.verify` (the single-source pure Lean IxVM verifier),
* `IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion` (the public kernel-admissibility conclusion),
* `IxCC.AiurBackend.IxVMCertChain.ixvmC_sound`, `_of_rowCap`, `_of_minFuel55`,
  `_of_compileAndReplayParCertified` (end-to-end grouped soundness and certified-compile path),
* `IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse`, `_of_rowCap`, `_of_minFuel55`,
  `ixvmC_sound_inlineFuse_except`, `_of_rowCap`, `_of_minFuel55`,
  `ixvmC_sound_inlineFuse_except_alias`, `_of_rowCap` (fused, skip-exempt, and canonical
  `"IxVM::verify_claim"` alias-wrapper headlines),
* `IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_consumer_ref` (run-scoped consumer reference-claim
  soundness),
* `IxCC.AiurBackend.IxVMCertChain.ixvmC_partition_glued_sound`, `compiledLeafSound_of_ixvmC`,
  `ixvmC_aggregated_root_sharded_model`, `ixvmC_partition_glued_of_runOk`,
  `ixvmC_compiled_partition_glued_sound`, and `IxCCAiur.IxVM.PartitionGlue.{
  gluePartition_actually_hashed_byte_tied,compiledPartitionCoherence_of_partitionGlue}`
  (sharded / compiled-leaf / partition-glued theorems, pinning `PartitionCoherence`,
  `PartitionGlue`, and `Ix.Cert.Aggr.CompiledLeaf`),
* `IxCCAiur.IxVM.ConsistencyCorollary` (`ixvmC_*_check_no_False_VSet`,
  `ixvmC_partition_glued_sound_VSet`) and `IxCCAiur.IxVM.AxiomsTreeSemantics`
  (run-hashed `no-False` theorems for `Check`, `CheckEnv`, `Binding + Check`, `Binding + CheckEnv`),
* `IxCC.AiurBackend.CertifiedBuild.{certifiedBuildChecks_implies_decidable_hyps,
  certifiedCutoverChecks_implies_hyps}` and `CertifiedBindings23.certifiedBindings23_bigBoundHookBelow`,
* `IxCC.AiurBackend.Translate` (`ixvmC_sound_alias`, `h10_ixvmC_*`, and front-to-`P4`
  `CD3RootAgreement` bridges),
* `IxCCAiur.IxVM.CompiledDriverBridge` (driver-certified single-run/two-run soundness,
  probabilistic `no-False` capstones, and shipped `rowCap`/`hfuel` checks),
* `IxCC.AiurBackend.BoundHookBelow.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_strict_below`
  and `IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_grounded_nat_firChain_VSet`.

A change to any definition, inductive, constructor, recursor, or statement type reachable
from these declarations changes the SHA-256 digest and fails the build of this module.

Updating it (only with a reviewed change to the statements' meaning): build this module
with `IXVM_C_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/ixvm-c-closure-manifest.txt`, then
update `pinnedDigest` below with the reported SHA-256 digest and commit both. -/

namespace IxCC.AiurBackend.ClosureManifest

/-- Public IxVM-C subjects, headline soundness variants, sharded/partition-glued theorems,
driver-certified probabilistic capstones, and `CD3RootAgreement` bridges whose definitional closure
is pinned. -/
def roots : Array Lean.Name := #[
  ``IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.receipt,
  ``IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.canonicalTheorem,
  ``IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.canonicalMemberTheorem,
  ``IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.theoremAt,
  ``IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.bindingWrappers,
  ``IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.theoremAt,
  ``IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.canonicalTheorem,
  ``IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.canonicalMemberTheorem,
  ``IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.bindingWrappers,
  ``IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.bindingAt,
  ``IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.noFalse,
  ``IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.noFalseEnv,
  ``IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.noFalseMember,
  ``IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.noFalseMemberEnv,
  ``IxCCAiur.IxVM.verify_advice_irrelevant,
  ``IxCCAiur.IxVM.ParamsChannels.readParams_channels,
  ``IxCCAiur.IxVM.ParamsChannels.readParamsStream_channels,
  ``IxCCAiur.IxVM.RecursorIndex.authenticated,
  ``IxCCAiur.IxVM.RecursorIndex.load_authenticated,
  ``IxCCAiur.IxVM.RoleAgreement.keyEq_of_bytes,
  ``IxCCAiur.IxVM.LevelReading.resolve,
  ``IxCCAiur.IxVM.ApplicationReading.Reads.exact,
  ``IxCCAiur.IxVM.ProjectionIndex.referenceIndex_lt,
  ``IxCCAiur.IxVM.ProjectionIndex.serWProjConstant7_inj,
  ``IxCCAiur.IxVM.ShardCoherence.checkAssumed_iff,
  ``IxCCAiur.IxVM.ShardCoherence.check_sound,
  ``IxCCAiur.IxVM.ShardCoherence.verifyFrames_sound,
  ``IxCCAiur.IxVM.ShardCoherence.verifyManifest_sound,
  ``IxCC.AiurBackend.ParamsEntry.read_params_sound_N_empty,
  ``IxCC.AiurBackend.ParamsEntry.read_params_stream_sound_N_empty,
  ``IxCCAiur.IxVM.verify,
  ``IxCCAiur.IxVM.verifyBindingStore_wrappers,
  ``IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_of_rowCap,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_of_minFuel55,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_of_compileAndReplayParCertified,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_of_rowCap,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_of_minFuel55,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except_of_rowCap,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except_of_minFuel55,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except_alias,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except_alias_of_rowCap,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_consumer_ref,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_partition_glued_sound,
  ``IxCC.AiurBackend.IxVMCertChain.compiledLeafSound_of_ixvmC,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_aggregated_root_sharded_model,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_partition_glued_of_runOk,
  ``IxCC.AiurBackend.IxVMCertChain.ixvmC_compiled_partition_glued_sound,
  ``IxCCAiur.IxVM.PartitionGlue.gluePartition_actually_hashed_byte_tied,
  ``IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_of_partitionGlue,
  ``IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_VSet,
  ``IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_check_no_False_VSet,
  ``IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_certified_check_no_False_VSet,
  ``IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_fused_check_no_False_VSet,
  ``IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_alias_check_no_False_VSet,
  ``IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_partition_glued_sound_VSet,
  ``IxCC.AiurBackend.CertifiedBuild.certifiedBuildChecks_implies_decidable_hyps,
  ``IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_implies_hyps,
  ``IxCC.AiurBackend.CertifiedBindings23.certifiedBindings23_bigBoundHookBelow,
  ``IxCC.AiurBackend.Translate.ixvmC_sound_alias,
  ``IxCC.AiurBackend.Translate.h10_ixvmC_sound_of_driverCertified,
  ``IxCC.AiurBackend.Translate.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified,
  ``IxCC.AiurBackend.Translate.cd3RootAgreement_of_pureVerifyRun,
  ``IxCC.AiurBackend.Translate.cd3RootAgreement_of_frontCtorsOk,
  ``IxCC.AiurBackend.Translate.cd3RootAgreement_of_frontCtorsOk_firChain,
  ``IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_no_False_runHashed_anyAdvice,
  ``IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice,
  ``IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_check_no_False_runHashed_anyAdvice,
  ``IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_checkEnv_no_False_runHashed_anyAdvice,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob_strict,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict_withCap,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap,
  ``IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_driver_rowCap_2p30_hfuel_2p55_ok,
  ``IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_driver_rowCap_2p39_hfuel_2p61_ok,
  ``IxCC.AiurBackend.BoundHookBelow.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_strict_below,
  ``IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_grounded_nat_firChain_VSet,
  ``IxCCAiur.IxVM.CollectorKeys.annot_refsIn,
  ``IxCCAiur.IxVM.CollectorKeys.singleton_keys,
  ``IxCCAiur.IxVM.CollectorKeys.singleton_type_keys,
  ``IxCCAiur.IxVM.CollectorKeys.singleton_theorem_keys]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/ixvm-c-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline).
Regenerate with `IXVM_C_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/ixvm-c-closure-manifest.txt`. -/
def pinnedDigest : String := "ec99830ec62f3278b1820bfa618c81bb264013474bbbfc225fcce7a8f7492ddd"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IXVM_C_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end IxCC.AiurBackend.ClosureManifest

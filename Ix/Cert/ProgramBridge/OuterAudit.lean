import Ix.Cert.ProgramBridge.OuterSourceSound
import Ix.Cert.ProgramBridge.OuterLinkKey
import Ix.Cert.ProgramBridge.OuterZkSourceSound
import Ix.Cert.ProgramBridge.ClaimedTable

set_option autoImplicit false

/-! # Axiom audit of the outer program bridge

The statements of the outer link, its consumer and the composition with CertiFRI's outer
soundness, transparent and hiding, depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`; the build
fails otherwise.
-/

open Lean in
run_cmd do
  let roots : List Name := [
    ``Ix.Cert.ProgramBridge.fixedTableSem_of_padRel,
    ``Ix.Cert.ProgramBridge.keyGraphSem_of_agree,
    ``Ix.Cert.ProgramBridge.extractWidthROMSharded_valid_unsegmented,
    ``Ix.Cert.ProgramBridge.shardTraces_length_le_one,
    ``Ix.Cert.ProgramBridge.outerMemoFacts_of_fieldPlainBase,
    ``Ix.Cert.ProgramBridge.outerConsumerOf_fieldPlainBase,
    ``Ix.Cert.ProgramBridge.outerConsumerOf_fieldPlainBase_claimed,
    ``Ix.Cert.ProgramBridge.keyGraphSem_of_refines_toSystem,
    ``Ix.Cert.ProgramBridge.outerKeyOfPlan_spec,
    ``Ix.Cert.ProgramBridge.outerLinkChecksB_spec,
    ``Ix.Cert.ProgramBridge.outerLink_formalKey_of_checks,
    ``Ix.Cert.ProgramBridge.outerRecursionLink_formalKey_of_checks,
    ``Ix.Cert.ProgramBridge.outerSourceHolds_of_statement,
    ``Ix.Cert.ProgramBridge.outerAccept_facts,
    ``Ix.Cert.ProgramBridge.outerVerify_source_sound,
    ``Ix.Cert.ProgramBridge.outerSource_mirror,
    ``Ix.Cert.ProgramBridge.zkSysAgreeB_spec,
    ``Ix.Cert.ProgramBridge.outerZkLinkChecksB_spec,
    ``Ix.Cert.ProgramBridge.outerZkLink_formalKey_of_checks,
    ``Ix.Cert.ProgramBridge.outerMemoFacts_of_satisfied,
    ``Ix.Cert.ProgramBridge.outerZkConsumerOf_fieldPlainFixedBaseZk,
    ``Ix.Cert.ProgramBridge.outerSourceHolds_of_zkStatement,
    ``Ix.Cert.ProgramBridge.outerZkAccept_facts,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_source_sound,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_source_sound_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_source_sound_bits_123,
    ``Ix.Cert.ProgramBridge.circuitSoundClaimedTableOf_of_sourceSoundOf,
    ``Ix.Cert.ProgramBridge.consumerOf_fieldPlainBase_claimedTable,
    ``Ix.Cert.ProgramBridge.consumerOf_fieldPlainBase_claimedTable_obs,
    ``Ix.Cert.ProgramBridge.retained_ch_sample_of_retainedOkB_aggr,
    ``Ix.Cert.ProgramBridge.retained_ch_sample_of_retainedOkB_rec]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for r in roots do
    let axs ← Lean.collectAxioms r
    for a in axs do
      unless allowed.contains a do
        throwError "unexpected axiom {a} in {r} (axioms: {axs.toList})"

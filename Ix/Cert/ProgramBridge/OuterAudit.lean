import Ix.Cert.ProgramBridge.OuterSourceSound
import Ix.Cert.ProgramBridge.OuterLinkKey
import Ix.Cert.ProgramBridge.OuterZkSourceSound
import Ix.Cert.ProgramBridge.ClaimedTable
import Ix.Cert.ProgramBridge.OuterTiling2Sound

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
    ``Ix.Cert.ProgramBridge.retained_ch_sample_of_retainedOkB_rec,
    -- LeanTiling2V1 (`OuterTiling2Key`, `OuterTiling2Link`, `OuterTiling2Sound`)
    ``Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk_spec,
    ``Ix.Cert.ProgramBridge.keyChecksOneShardImported_of_pinnedVk,
    ``Ix.Cert.ProgramBridge.keyChecksOneShardImported_of_outerKeyCheckPinnedVk,
    ``Ix.Cert.ProgramBridge.outerSoundImportedInt_of_check,
    ``Ix.Cert.ProgramBridge.outerSoundImported_of_pinnedVk,
    ``Ix.Cert.ProgramBridge.outerSoundImportedInt_of_pinnedVk,
    ``Ix.Cert.ProgramBridge.oneShardStatementHoldsFieldPlainBase_of_plainBase,
    ``Ix.Cert.ProgramBridge.trimmed_padded2_request_ne_zero,
    ``Ix.Cert.ProgramBridge.outerTiling2Mixed_evalFn_of_fieldPlainBase,
    ``Ix.Cert.ProgramBridge.outerTiling2Mixed_evalFn_of_plainBase,
    ``Ix.Cert.ProgramBridge.outerTiling2Single_evalFn_of_fieldPlainBase,
    ``Ix.Cert.ProgramBridge.outerTiling2Single_evalFn_of_plainBase,
    ``Ix.Cert.ProgramBridge.outerAccept_facts_with_fixedActive,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompact,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerify,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerifyStrict,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerVerifyStrict_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerCompact,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerCompact_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify_bits_124,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_bits_124,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_sound_pinnedVk_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_pinnedVk_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Mixed_sound_guarded_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.modules_evalFn_of_tiling2Mixed,
    ``Ix.Cert.ProgramBridge.modules_evalFn_of_tiling2Single,
    ``Ix.Cert.ProgramBridge.starkShrinkNarrow_recursion_evalFn_of_mixed,
    ``Ix.Cert.ProgramBridge.starkShrinkNarrow_recursion_evalFn_of_single,
    ``Ix.Cert.ProgramBridge.starkShrinkNarrow_compressWrap_evalFn_of_single,
    ``Ix.Cert.ProgramBridge.starkShrinkNarrow_fixedHop_evalFn_of_single,
    -- Hiding (`--stark-zk`) `LeanTiling2V1` (`OuterTiling2Link`, `OuterTiling2Sound`)
    ``Ix.Cert.ProgramBridge.outerTiling2Mixed_evalFn_of_fieldPlainFixedBaseZk,
    ``Ix.Cert.ProgramBridge.outerTiling2Single_evalFn_of_fieldPlainFixedBaseZk,
    ``Ix.Cert.ProgramBridge.outerZkAccept_facts_with_fixedActive,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerCompact_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompact,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerCompactStrict_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVk_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerify_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123,
    -- Claimed `ObsFn + FieldArgsBoundedOn (2 ^ 39)` `LeanTiling2V1` (`OuterTiling2Link`, `OuterTiling2Sound`)
    ``Ix.Cert.ProgramBridge.tiling2RetainedOkB_spec,
    ``Ix.Cert.ProgramBridge.fieldArgsBoundedOn_of_tiling2RetainedOkB,
    ``Ix.Cert.ProgramBridge.outerTiling2Mixed_obsFn_of_fieldPlainBase,
    ``Ix.Cert.ProgramBridge.outerTiling2Mixed_obsFn_of_plainBase,
    ``Ix.Cert.ProgramBridge.outerTiling2Mixed_obsFn_of_fieldPlainFixedBaseZk,
    ``Ix.Cert.ProgramBridge.outerTiling2Single_obsFn_of_fieldPlainBase,
    ``Ix.Cert.ProgramBridge.outerTiling2Single_obsFn_of_plainBase,
    ``Ix.Cert.ProgramBridge.outerTiling2Single_obsFn_of_fieldPlainFixedBaseZk,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_of_outerCompact,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_of_outerVerify,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_of_outerCompact,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_of_outerCompact_bits_124,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_of_outerVerify,
    ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_of_outerVerify_bits_124,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_obs_sound_bits_124,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_obs_sound_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_obs_sound_pinnedVk_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_bits_124,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_pinnedVk_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Mixed_obs_sound_guarded_bits_124_ep1,
    ``Ix.Cert.ProgramBridge.modules_obsFn_of_tiling2Mixed,
    ``Ix.Cert.ProgramBridge.modules_obsFn_of_tiling2Single,
    ``Ix.Cert.ProgramBridge.starkShrinkNarrow_recursion_obsFn_of_mixed,
    ``Ix.Cert.ProgramBridge.starkShrinkNarrow_recursion_obsFn_of_single,
    ``Ix.Cert.ProgramBridge.starkShrinkNarrow_compressWrap_obsFn_of_single,
    ``Ix.Cert.ProgramBridge.starkShrinkNarrow_fixedHop_obsFn_of_single,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerCompact,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerCompact_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerCompact_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerVerify,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompact,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompactStrict,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVk_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVk_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerify,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerify_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerify_bits_123,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123_7,
    ``Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for r in roots do
    let axs ← Lean.collectAxioms r
    for a in axs do
      unless allowed.contains a do
        throwError "unexpected axiom {a} in {r} (axioms: {axs.toList})"

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_sound_of_outerVerify_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_sound_of_outerVerifyStrict_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_of_outerVerify_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Single_obs_sound_of_outerVerify_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_124

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_obs_sound_pinnedVk_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.verifyEp1BalancedCompiled_tiling2Single_obs_sound_pinnedVk_bits_124_ep1

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_pinnedVk_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.verifyEp1BalancedCompiledStrict_tiling2Mixed_obs_sound_pinnedVk_bits_124_ep1

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Single_obs_sound_of_outerVerify_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ProgramBridge.outerVerify_zk_tiling2Mixed_obs_sound_of_outerVerifyStrict_bits_123

import IxOS
import IxOSTests.Util.PrintTest
import IxOSTests.Util.NlTest
import IxOSTests.Util.HeadTest
import IxOSTests.Util.TailTest
import IxOSTests.Util.LinesTest
import IxOSTests.Util.GrepnTest
import IxOSTests.Util.GrepvTest
import IxOSTests.Util.LowerTest
import IxOSTests.Util.ReplaceTest
import IxOSTests.Util.CutTest
import IxOSTests.Util.UniqTest
import IxOSTests.Util.CksumTest
import IxOSTests.Util.TreeTest
import IxOSTests.Util.AppendTest
import IxOSTests.Util.ConcatTest
import IxOSTests.Util.EchoTest
import IxOSTests.Util.TouchTest
import IxOSTests.Util.CpTest
import IxOSTests.Util.HexdumpTest
import IxOSTests.Util.MkdirpTest
import IxOSTests.Util.DuTest
import IxOSTests.Util.CountTest
import IxOSTests.Util.RmrTest
import IxOSTests.Util.CmpTest
import IxOSTests.Util.DiffTest
import IxOSTests.Util.FindTest
import IxOSTests.Util.RgTest
import IxOSTests.Util.DellinesTest
import IxOSTests.Util.TrTest
import IxOSTests.Util.SortTest
import IxOSTests.Util.BytesTest

/-!
# IxOS Axiom Fences, Non-Vacuity & Multi-SIP Execution Suite (`IxOSTests.Main`)

1. **Exact `#print axioms` fences** verifying that every headline theorem in `IxOS.Proof`
   depends solely on Lean's standard axioms (zero `sorry`, zero `native_decide`, zero custom
   axioms).
2. **Concrete end-to-end positive and adversarial tests** exercising the executed
   `MonitorState.step` function:
   - Fail-closed rejection of unadmitted code (`ring0Admitted = false`) + `elfHash` deduplication;
   - Cross-class and cross-SIP slab reuse without a tracing GC (SIP 0 class 4 → free → SIP 1
     class 50 gets the exact same physical slab!);
   - Zero-copy frozen immutable arena (`rc < 0`) sharing across SIPs + adversarial rejection of
     mismatched 256-bit Ixon type addresses and unauthorized senders;
   - Zero-copy unique (`!`) exchange-slab ownership transfer (`sendOwned` → `.inTransit` →
     `recvMsg`) verifying sender immediately loses write access and receiver gains exclusive
     write access;
   - Cooperative M:N round-robin fuel-safepoint scheduling (`dispatch` / `yieldFuel`);
   - Forcible SIP kill reclaiming 100% of private slabs, in-flight channel exchange slabs, and
     frozen-arena references without disturbing peer SIPs.
-/

set_option autoImplicit false

namespace IxOSTests

open IxOS

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.step_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.step_preserves_wellFormed

/-- info: 'IxOS.steps_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.steps_preserves_wellFormed

/-- info: 'IxOS.step_conserves_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.step_conserves_slabs

/-- info: 'IxOS.unadmitted_code_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unadmitted_code_refused

/-- info: 'IxOS.ipc_type_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ipc_type_soundness

/-- info: 'IxOS.sendOwned_transfers_exclusive_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.sendOwned_transfers_exclusive_write

/-- info: 'IxOS.sendFrozen_preserves_readonly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.sendFrozen_preserves_readonly

/-- info: 'IxOS.cross_sip_slab_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.cross_sip_slab_reuse

/-- info: 'IxOS.account_slab_quota_enforced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.account_slab_quota_enforced

/-- info: 'IxOS.grantFsMount_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.grantFsMount_unique

/-- info: 'IxOS.fsMount_revoked_on_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.fsMount_revoked_on_exit

/-- info: 'IxOS.fsMount_revoked_on_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.fsMount_revoked_on_kill

/-- info: 'IxOS.killSip_reclaims_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.killSip_reclaims_all

/-- info: 'IxOS.init_mkUniform_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.init_mkUniform_wellFormed

/-- info: 'IxOS.Format.decodeImage_encodeImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.decodeImage_encodeImage

/-- info: 'IxOS.Format.patchImageText_preserves_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.patchImageText_preserves_length

/-- info: 'IxOS.Format.patchImageText_only_writes_disp_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.patchImageText_only_writes_disp_slots

/-- info: 'IxOS.Format.admitImage_prod_rejects_devUnsigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_prod_rejects_devUnsigned

/-- info: 'IxOS.Format.admitImage_rejects_wrong_vkHash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_rejects_wrong_vkHash

/-- info: 'IxOS.Format.admitImage_cache_hit_skips_verifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_cache_hit_skips_verifier

/-- info: 'IxOS.Format.admitImage_stark_caches_for_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_stark_caches_for_reuse

/-- info: 'IxOS.Format.validateImage_pure_no_effect_stubs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.validateImage_pure_no_effect_stubs

/-- info: 'IxOS.spawnEntry_unloaded_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.spawnEntry_unloaded_rejected

/-- info: 'IxOS.RtM.head_usesOnly' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.RtM.head_usesOnly

/-- info: 'IxOS.RtM.stepRtM_preserves_wellFormed_and_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.RtM.stepRtM_preserves_wellFormed_and_slabs

/-- info: 'IxOS.RtM.RtStepMachine.simulates_next' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.RtM.RtStepMachine.simulates_next

/-- info: 'IxOS.RtM.RtPureStep.toStepMachine_eq_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.RtM.RtPureStep.toStepMachine_eq_next

/-- info: 'IxOS.RtM.StepReq.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.RtM.StepReq.decode_encode

/-- info: 'IxOS.RtM.StepReq.encode_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.RtM.StepReq.encode_lt

/-- info: 'IxOS.HeapAbi.sealImmortalHeader_isImmortal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.HeapAbi.sealImmortalHeader_isImmortal

/-- info: 'IxOS.Fs.TextStats.updateList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Fs.TextStats.updateList_append

/-- info: 'IxOS.Fs.TextStats.unpack_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Fs.TextStats.unpack_pack

/-- info: 'IxOS.Stream.u64Lt_eq_decide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.u64Lt_eq_decide

/-- info: 'IxOS.Stream.asciiUpperByte_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperByte_idem

/-- info: 'IxOS.Stream.asciiUpperList_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperList_eq_map

/-- info: 'IxOS.Stream.asciiUpperList_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperList_length

/-- info: 'IxOS.Stream.asciiUpperList_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperList_append

/-- info: 'IxOS.Stream.asciiUpperList_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperList_idem

/-- info: 'IxOS.Stream.u8Eq_eq_decide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.u8Eq_eq_decide

/-- info: 'IxOS.Stream.listHasPrefix_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.listHasPrefix_nil

/-- info: 'IxOS.Stream.listContains_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.listContains_nil

/-- info: 'IxOS.Stream.listHasPrefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.listHasPrefix_iff

/-- info: 'IxOS.Stream.listContains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.listContains_iff

/-- info: 'IxOS.Stream.grepFlushCarry_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.grepFlushCarry_nil

/-- info: 'IxOS.Stream.grepStepChunk_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.grepStepChunk_append

/-- info: 'IxOS.Stream.grepAll_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.grepAll_append

/-- info: 'IxOS.Shell.runCatalogActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.runCatalogActor

/-- info: 'IxOS.Shell.runShellActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.runShellActor

/-- info: 'IxOS.Shell.parseU64Bytes_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.parseU64Bytes_lt

/-- info: 'IxOS.Shell.listLenExceeds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.listLenExceeds_iff

/-- info: 'IxOS.Shell.catHandleReq_addAlias_rejects_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.catHandleReq_addAlias_rejects_empty

/-- info: 'IxOS.Shell.catHandleReq_addAlias_rejects_long_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.catHandleReq_addAlias_rejects_long_name

/-- info: 'IxOS.Shell.catHandleReq_addAlias_rejects_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.catHandleReq_addAlias_rejects_full

/-- info: 'IxOS.Shell.validatePipeStages_rejects_zero_arg_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.validatePipeStages_rejects_zero_arg_extra

/-- info: 'IxOS.Shell.validatePipeStages_rejects_one_arg_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.validatePipeStages_rejects_one_arg_extra

/-- info: 'IxOS.Util.bytesEq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.bytesEq_iff

/-- info: 'IxOS.Util.u64ToHex16Bytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.u64ToHex16Bytes_length

/-- info: 'IxOS.Util.u64ToDecBytes_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.u64ToDecBytes_digits

/-- info: 'IxOS.Util.sanitizeAscii_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.sanitizeAscii_idem

/-- info: 'IxOS.Util.splitBytesSlice_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.splitBytesSlice_append

/-- info: 'IxOS.Util.splitBytesSlice_fst_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.splitBytesSlice_fst_length_le

/-- info: 'IxOS.Util.parseU64Bound63_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.parseU64Bound63_lt

/-- info: 'IxOS.Util.unescapeBytes_no_backslash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.unescapeBytes_no_backslash

/-- info: 'IxOS.Util.unescapeBytes_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.unescapeBytes_length_le

/-- info: 'IxOS.Util.bytesLexLt_irrefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.bytesLexLt_irrefl

/-- info: 'IxOS.Util.strOfBytes_toByteArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.strOfBytes_toByteArray

/-- info: 'IxOS.Util.u64Fits63_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.u64Fits63_iff

/-- info: 'IxOS.Util.u64AddChecked63_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.u64AddChecked63_spec

/-- info: 'IxOS.Util.u64AddChecked63_eq_none_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.u64AddChecked63_eq_none_of_ge

/-- info: 'IxOS.Util.isSafeAsciiPathByte_lt128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.isSafeAsciiPathByte_lt128

/-- info: 'IxOS.Util.validChildNameAscii_lt128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.validChildNameAscii_lt128

/-- info: 'IxOS.Util.validRelPathBytes_lt128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.validRelPathBytes_lt128

/-- info: 'IxOS.Util.validRelPathBytes_strOfBytes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Util.validRelPathBytes_strOfBytes_exact

/-- info: 'IxOS.NativeMonitor.takeBytesFast_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.NativeMonitor.takeBytesFast_eq

/-- info: 'IxOS.NativeMonitor.decodeImageFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NativeMonitor.decodeImageFast_eq

/-- info: 'IxOS.NativeMonitor.canonicalImageBytesFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NativeMonitor.canonicalImageBytesFast_eq

/-- info: 'IxOS.NativeMonitor.validateImageFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NativeMonitor.validateImageFast_eq

/-- info: 'IxOS.NativeMonitor.admitImageFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NativeMonitor.admitImageFast_eq

/-- info: 'IxOS.NativeMonitor.patchImageTextFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NativeMonitor.patchImageTextFast_eq

/-- info: 'IxOS.HeapAbi.sealImmortalHeader_preserves_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.HeapAbi.sealImmortalHeader_preserves_scan

/-- info: 'IxOS.HeapAbi.sealImmortalHeader_preserves_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.HeapAbi.sealImmortalHeader_preserves_cls

/-- info: 'IxOS.HeapAbi.sealImmortalHeader_preserves_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.HeapAbi.sealImmortalHeader_preserves_tag

/-- info: 'IxOS.HeapAbi.decodeNatWord_encodeNatWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.HeapAbi.decodeNatWord_encodeNatWord

/-- info: 'IxOS.transferSender_wellTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.transferSender_wellTyped

/-- info: 'IxOS.halfCloseSipChannels_wellTyped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.halfCloseSipChannels_wellTyped

/-- info: 'IxOS.no_cap_lookup_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.no_cap_lookup_refused

/-- info: 'IxOS.no_cap_load_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.no_cap_load_refused

/-- info: 'IxOS.no_cap_spawn_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.no_cap_spawn_refused

/-- info: 'IxOS.spawn_amplification_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.spawn_amplification_refused

/-- info: 'IxOS.spawn_non_amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.spawn_non_amplification

/-- info: 'IxOS.no_cap_kill_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.no_cap_kill_refused

/-- info: 'IxOS.no_cap_monitorView_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.no_cap_monitorView_refused

/-- info: 'IxOS.dropCaps_revokes_and_monotonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.dropCaps_revokes_and_monotonic

/-- info: 'IxOS.confined_sip_zero_control_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.confined_sip_zero_control_plane

/-- info: 'IxOS.Steward.runStewardActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Steward.runStewardActor

/-- info: 'IxOS.Steward.runRogueCapActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Steward.runRogueCapActor

/-- info: 'IxOS.Steward.runStewardClientActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Steward.runStewardClientActor

/-- info: 'IxOS.Blake3.blake3_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Blake3.blake3_empty

/-- info: 'IxOS.Blake3.blake3_2049B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Blake3.blake3_2049B

/-- info: 'IxOS.Blake3.blake3_3073B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Blake3.blake3_3073B

/-- info: 'IxOS.Blake3.rotr32_masks_upper32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Blake3.rotr32_masks_upper32

/-- info: 'IxOS.Blake3.blake3Bytes_lanes_lt_2p32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Blake3.blake3Bytes_lanes_lt_2p32

/-- info: 'IxOS.FsProof.u64LtFull_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.u64LtFull_iff

/-- info: 'IxOS.FsProof.u64LtFull_high_bit_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.u64LtFull_high_bit_witness

/-- info: 'IxOS.FsProof.isValidRelBytes_no_dotdot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.isValidRelBytes_no_dotdot

/-- info: 'IxOS.FsProof.isValidRelBytes_rejects_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.isValidRelBytes_rejects_dot

/-- info: 'IxOS.FsProof.resolveUnderPrefixBytes_prefix_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.resolveUnderPrefixBytes_prefix_confined

/-- info: 'IxOS.FsProof.resolveUnderPrefix_rejects_traversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.resolveUnderPrefix_rejects_traversal

/-- info: 'IxOS.FsProof.resolveChildUnderPrefixBytes_rejects_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.resolveChildUnderPrefixBytes_rejects_dot

/-- info: 'IxOS.FsProof.resolveChildUnderPrefixBytes_strict_descendant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.resolveChildUnderPrefixBytes_strict_descendant

/-- info: 'IxOS.FsProof.resolveChildUnderPrefix_rejects_traversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.resolveChildUnderPrefix_rejects_traversal

/-- info: 'IxOS.FsProof.mintAttenuatedCap_monotonic_ro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.mintAttenuatedCap_monotonic_ro

/-- info: 'IxOS.FsProof.mintAttenuatedCap_never_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.mintAttenuatedCap_never_root

/-- info: 'IxOS.FsProof.invalidatePath_clears_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.invalidatePath_clears_all

/-- info: 'IxOS.FsProof.insertCache_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.insertCache_bounded

/-- info: 'IxOS.FsProof.lookupCache_after_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.lookupCache_after_insert

/-- info: 'IxOS.FsProof.memFsDispatch_ro_preserves_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.memFsDispatch_ro_preserves_tree

/-- info: 'IxOS.FsProof.memFsDispatch_ro_rejects_mutations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.memFsDispatch_ro_rejects_mutations

/-- info: 'IxOS.FsProof.memFsDispatch_mutating_dot_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.memFsDispatch_mutating_dot_rejected

/-- info: 'IxOS.FsProof.memFs_write_sparse_offset_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.memFs_write_sparse_offset_rejected

/-- info: 'IxOS.FsProof.memFs_write_trunc_without_create_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.memFs_write_trunc_without_create_rejected

/-- info: 'IxOS.FsProof.memFs_write_atomic_read_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.memFs_write_atomic_read_roundtrip

/-- info: 'IxOS.FsProof.memFs_multichunk_write_read_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.memFs_multichunk_write_read_roundtrip

/-- info: 'IxOS.FsProof.formatDirEntries_len_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.formatDirEntries_len_le

/-- info: 'IxOS.FsProof.memRename_descendant_too_long_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.memRename_descendant_too_long_rejected

/-- info: 'IxOS.FsProof.linuxDispatchReq_mutating_dot_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.linuxDispatchReq_mutating_dot_rejected

/-- info: 'IxOS.FsProof.linuxDispatchReq_rename_invalidates_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.linuxDispatchReq_rename_invalidates_cache

/-- info: 'IxOS.FsProof.sortDirEntries_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsProof.sortDirEntries_sorted

/-- info: 'IxOS.FsServer.runLinuxFsActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsServer.runLinuxFsActor

/-- info: 'IxOS.FsServer.runMockFsActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsServer.runMockFsActor

/-- info: 'IxOS.FsServer.runMemFsActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.FsServer.runMemFsActor

/-- info: 'IxOS.ObjectStoreCodec.Hash256.isWellBounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreCodec.Hash256.isWellBounded_iff

/-- info: 'IxOS.ObjectStoreCodec.decodeEnvelopeBytes_encodeEnvelopeBytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreCodec.decodeEnvelopeBytes_encodeEnvelopeBytes

/-- info: 'IxOS.ObjectStoreCodec.encodeEnvelopeBytes_decodeEnvelopeBytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreCodec.encodeEnvelopeBytes_decodeEnvelopeBytes

/-- info: 'IxOS.ObjectStoreProof.verifyEnvelope_blake3_accepts_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.verifyEnvelope_blake3_accepts_honest

/-- info: 'IxOS.ObjectStoreProof.verifyEnvelope_blake3_rejects_bitflip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.verifyEnvelope_blake3_rejects_bitflip

/-- info: 'IxOS.ObjectStoreProof.verifyEnvelope_blake3_rejects_type_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.verifyEnvelope_blake3_rejects_type_mismatch

/-- info: 'IxOS.ObjectStoreProof.verifyEnvelope_blake3_ok_implies_authentic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.verifyEnvelope_blake3_ok_implies_authentic

/-- info: 'IxOS.ObjectStoreProof.blobFileNameBytes_isValidRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.blobFileNameBytes_isValidRel

/-- info: 'IxOS.ObjectStoreProof.handleObjStoreReq_putBlob_rejects_unbounded_typeAddr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.handleObjStoreReq_putBlob_rejects_unbounded_typeAddr

/-- info: 'IxOS.ObjectStoreProof.runObjectStoreActor_putBlob_rejects_unbounded_typeAddr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.runObjectStoreActor_putBlob_rejects_unbounded_typeAddr

/-- info: 'IxOS.ObjectStoreProof.getWaitFsResp_rejects_trailing_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.getWaitFsResp_rejects_trailing_bytes

/-- info: 'IxOS.ObjectStoreProof.putWaitFsResp_rejects_short_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.putWaitFsResp_rejects_short_write

/-- info: 'IxOS.ObjectStoreProof.putWaitFsResp_ro_err_preserves_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.putWaitFsResp_ro_err_preserves_cache

/-- info: 'IxOS.ObjectStoreProof.putWaitFreeze_err_returns_okPut_uncached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.putWaitFreeze_err_returns_okPut_uncached

/-- info: 'IxOS.ObjectStoreProof.insertStoreCache_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.insertStoreCache_nodup

/-- info: 'IxOS.ObjectStoreProof.insertStoreCache_dedup_same_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.insertStoreCache_dedup_same_hash

/-- info: 'IxOS.ObjectStoreProof.witness_bitflip_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.witness_bitflip_rejected

/-- info: 'IxOS.ObjectStoreProof.witness_putBlob_rejects_unbounded_typeAddr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.witness_putBlob_rejects_unbounded_typeAddr

/-- info: 'IxOS.ObjectStoreProof.witness_getWaitFsResp_rejects_trailing_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.witness_getWaitFsResp_rejects_trailing_bytes

/-- info: 'IxOS.ObjectStoreProof.witness_putWaitFsResp_rejects_short_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.witness_putWaitFsResp_rejects_short_write

/-- info: 'IxOS.ObjectStoreProof.witness_insertStoreCache_dedup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStoreProof.witness_insertStoreCache_dedup

/-- info: 'IxOS.ObjectStore.runObjectStoreActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStore.runObjectStoreActor

/-- info: 'IxOS.ObjectStore.runStoreDemoClientActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStore.runStoreDemoClientActor

/-- info: 'IxOS.ObjectStore.runMemFsDemoClientActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ObjectStore.runMemFsDemoClientActor

/-! ## 2. Concrete Non-Vacuity Witness -/

/-- Concrete upper-half Ring-0 pool: 4 slabs of 64 KiB starting at `0xFFFF888000000000`. -/
def demoPool : MemPool :=
  MemPool.mkUniform (UInt64.ofNat 0xFFFF888000000000) 65536 4 2

/-- Concrete initial living runtime on 2 worker cores. -/
def demoInit : MonitorState :=
  MonitorState.init 2 demoPool

theorem demoInit_wellFormed : demoInit.WellFormed :=
  init_mkUniform_wellFormed (by decide) (by
    have hb : (UInt64.ofNat 0xFFFF888000000000).toNat = 0xFFFF888000000000 := by decide
    rw [hb]; decide)

/-! ## 3. Multi-SIP Positive & Adversarial Scenario Runner -/

def typePacket : Digest := Digest.ofNats 0xA1 0xB2 0xC3 0xD4
def typeWrong  : Digest := Digest.ofNats 0xFF 0xEE 0xDD 0xCC

def modProducer : CodeModule :=
  { id := 0
    elfHash := Digest.ofNats 1 2 3 4
    envRoot := Digest.ofNats 10 20 30 40
    targetAddr := Digest.ofNats 100 200 300 400
    codeBase := UInt64.ofNat 0xFFFFFFFFC0000000
    textSize := 4096
    ring0Admitted := true
    boundaryTypes := [{ typeAddr := typePacket }] }

def modConsumer : CodeModule :=
  { id := 0
    elfHash := Digest.ofNats 5 6 7 8
    envRoot := Digest.ofNats 10 20 30 40
    targetAddr := Digest.ofNats 500 600 700 800
    codeBase := UInt64.ofNat 0xFFFFFFFFC0010000
    textSize := 4096
    ring0Admitted := true
    boundaryTypes := [{ typeAddr := typePacket }] }

def modUnadmitted : CodeModule :=
  { modProducer with elfHash := Digest.ofNats 9 9 9 9, ring0Admitted := false }

def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

def runCapTests : IO Unit := do
  -- 13. Zero-Ambient-Authority Control-Plane Capabilities (`SipCap`, `admitCodeBy`,
  --     `lookupEntryBy`, `spawnEntryWithCaps`, `killSipBy`, `dropCaps`, `queryMonitorStats`,
  --     and confined leaf SIP confinement across all 7 control-plane operations).
  let typeUnit   : Digest := Digest.ofNats 0x00 0x00 0x00 0x01
  let capAppAddr := Digest.ofNats 0xC0 0xC1 0xC2 0xC3
  let capExtraAddr := Digest.ofNats 0xC4 0xC5 0xC6 0xC7
  let capEntry : EntrySpec :=
    { targetAddr := capAppAddr
      textOffset := 0
      kind := .actor
      params := []
      retType := typeUnit }
  let capMod : CodeModule :=
    { id := 0, elfHash := Digest.ofNats 0xCA 0xFE 0x01 0x01,
      envRoot := Digest.ofNats 1 2 3 4, targetAddr := capAppAddr,
      codeBase := 0xFFFFFFFFC0001000, textSize := 4096,
      ring0Admitted := true, entries := [capEntry] }
  let capExtraMod : CodeModule :=
    { id := 0, elfHash := Digest.ofNats 0xCA 0xFE 0x02 0x02,
      envRoot := Digest.ofNats 1 2 3 4, targetAddr := capExtraAddr,
      codeBase := 0xFFFFFFFFC0002000, textSize := 4096,
      ring0Admitted := true,
      entries := [{ targetAddr := capExtraAddr, textOffset := 0, kind := .actor,
                    params := [], retType := typeUnit }] }
  let cSt0 := MonitorState.init 2 (MemPool.mkUniform 0xFFFF880000000000 65536 8 8)
  let (cSt1, _) := cSt0.step (.admitCode capMod)
  let (cSt2, _) := cSt1.step (.createAccount 10 (Digest.ofNats 1 1 1 1) none 8 1)
  -- Bootstrap root Steward SIP 0 (`caller? = none` -> `rootAccountCaps 0`, mask 31).
  let (cSt3, rBoot) := cSt2.step (.spawnEntry none 0 capAppAddr [] 1000 0xFFFF880000100000 4096)
  check "bootstrap root SIP 0 receives rootAccountCaps 0 (mask 31)"
    (rBoot == .sipSpawned 0 && SipCap.toMask 0 (cSt3.sipCaps 0) == 31)

  -- Authorized `admitCodeBy`, `lookupEntryBy`, and `queryMonitorStats` from root SIP 0.
  let (cSt4, rAdmOk) := cSt3.step (.admitCodeBy 0 capExtraMod)
  let (_, rLkOk) := cSt4.step (.lookupEntryBy 0 capExtraAddr)
  let (_, rStatsOk) := cSt4.step (.queryMonitorStats 0)
  check "root SIP 0 authorized for admitCodeBy, lookupEntryBy, and queryMonitorStats"
    (rAdmOk == .codeAdmitted 1 false &&
     (match rLkOk with | .entryFound 1 _ => true | _ => false) &&
     (match rStatsOk with
      | .monitorStats ms => ms.freeSlabs == 8 && ms.liveSipCount == 1 && ms.moduleCount == 2
      | _ => false))

  -- Valid subset delegation: SIP 0 spawns Catalog-like SIP 1 with ONLY `[.lookup]` (mask 1).
  let (cSt5, rCatSp) := cSt4.step
    (.spawnEntryWithCaps (some 0) 0 capAppAddr [] [.lookup] 1000 0xFFFF880000200000 4096)
  -- Default child spawn (`spawnEntry (some 0)`) spawns confined leaf SIP 2 with `caps = []`.
  let (cSt6, rLeafSp) := cSt5.step
    (.spawnEntry (some 0) 0 capAppAddr [] 1000 0xFFFF880000300000 4096)
  check "spawnEntryWithCaps delegates strict subset [.lookup] and spawnEntry yields []"
    (rCatSp == .sipSpawned 1 && cSt6.sipCaps 1 == [.lookup] &&
     rLeafSp == .sipSpawned 2 && cSt6.sipCaps 2 == [])

  -- SIP 1 (holds ONLY `.lookup`) succeeds on `lookupEntryBy`, refused on `admitCodeBy`,
  -- `spawnEntryWithCaps`, `killSipBy`, and `queryMonitorStats`.
  let (_, rCatLk) := cSt6.step (.lookupEntryBy 1 capExtraAddr)
  let (cSt6a, rCatAdm) := cSt6.step (.admitCodeBy 1 capMod)
  let (cSt6b, rCatKill) := cSt6.step (.killSipBy 1 2 .monitorKill)
  let (_, rCatStats) := cSt6.step (.queryMonitorStats 1)
  check "SIP 1 ([.lookup] only) can lookupEntryBy but is refused load, kill, and monitorView"
    ((match rCatLk with | .entryFound 1 _ => true | _ => false) &&
     rCatAdm == .rejected "missing load capability" && cSt6a == cSt6 &&
     rCatKill == .rejected "missing kill capability" && cSt6b == cSt6 && cSt6b.isLiveSip 2 &&
     rCatStats == .rejected "missing monitorView capability")

  -- Confined leaf SIP 2 (`caps = []`) is unconditionally refused on ALL 7 control-plane requests
  -- with zero Monitor state change.
  let (cStL1, rL1) := cSt6.step (.lookupEntryBy 2 capAppAddr)
  let (cStL2, rL2) := cSt6.step (.admitCodeBy 2 capMod)
  let (cStL3, rL3) := cSt6.step (.spawnEntry (some 2) 0 capAppAddr [] 1000 0xFFFF880000400000 4096)
  let (cStL4, rL4) := cSt6.step
    (.spawnEntryWithCaps (some 2) 0 capAppAddr [] [.lookup] 1000 0xFFFF880000400000 4096)
  let (cStL5, rL5) := cSt6.step (.killSipBy 2 0 .monitorKill)
  let (cStL6, rL6) := cSt6.step (.killAccountBy 2 0 .monitorKill)
  let (cStL7, rL7) := cSt6.step (.queryMonitorStats 2)
  check "confined SIP 2 (caps=[]) refused on all 7 control-plane ops with zero state change"
    (rL1 == .rejected "missing lookup capability" && cStL1 == cSt6 &&
     rL2 == .rejected "missing load capability" && cStL2 == cSt6 &&
     rL3 == .rejected "missing spawn capability" && cStL3 == cSt6 &&
     rL4 == .rejected "missing spawn capability" && cStL4 == cSt6 &&
     rL5 == .rejected "missing kill capability" && cStL5 == cSt6 &&
     rL6 == .rejected "missing kill capability" && cStL6 == cSt6 &&
     rL7 == .rejected "missing monitorView capability" && cStL7 == cSt6)

  -- Amplification refusal: spawn SIP 3 with `[.spawn 0, .lookup]`, then SIP 3 attempts to
  -- delegate `.monitorView` (which SIP 3 does NOT hold!) -> refused with zero state change!
  let (cSt7, rMidSp) := cSt6.step
    (.spawnEntryWithCaps (some 0) 0 capAppAddr [] [.spawn 0, .lookup] 1000 0xFFFF880000400000 4096)
  let (cSt7Amp, rAmp) := cSt7.step
    (.spawnEntryWithCaps (some 3) 0 capAppAddr [] [.lookup, .monitorView] 1000 0xFFFF880000500000 4096)
  let (cSt8, rSubOk) := cSt7.step
    (.spawnEntryWithCaps (some 3) 0 capAppAddr [] [.lookup] 1000 0xFFFF880000500000 4096)
  check "spawnEntryWithCaps refuses capability amplification while allowing strict subset delegation"
    (rMidSp == .sipSpawned 3 &&
     rAmp == .rejected "capability amplification refused" && cSt7Amp == cSt7 &&
     rSubOk == .sipSpawned 4 && cSt8.sipCaps 4 == [.lookup])

  -- Permanent self-attenuation (`dropCaps`): SIP 0 drops `.monitorView` and `.spawn 0` (mask 20),
  -- leaving mask 11 (`[.lookup, .load, .kill 0]`), without affecting SIP 1's `[.lookup]`.
  let (cSt9, rDrop) := cSt8.step (.dropCaps 0 (SipCap.ofMask 0 20))
  let (_, rPostStats) := cSt9.step (.queryMonitorStats 0)
  let (_, rPostSpawn) := cSt9.step
    (.spawnEntryWithCaps (some 0) 0 capAppAddr [] [] 1000 0xFFFF880000600000 4096)
  let (_, rPostLk) := cSt9.step (.lookupEntryBy 0 capExtraAddr)
  -- Authorized `killSipBy`: SIP 0 still holds `.kill 0` so it can kill confined SIP 2.
  let (cSt10, rKillOk) := cSt9.step (.killSipBy 0 2 .monitorKill)
  check "dropCaps permanently revokes monitorView/spawn (mask 31->11), preserves lookup/kill & peer caps"
    ((match rDrop with | .capsUpdated rem => SipCap.toMask 0 rem == 11 | _ => false) &&
     cSt9.sipCaps 1 == [.lookup] &&
     rPostStats == .rejected "missing monitorView capability" &&
     rPostSpawn == .rejected "missing spawn capability" &&
     (match rPostLk with | .entryFound 1 _ => true | _ => false) &&
     rKillOk == .ok && !cSt10.isLiveSip 2)

def runAll : IO Unit := do
  let mut st := demoInit
  let mut resp : MonitorResp := .ok

  -- 1. Adversarial: unadmitted code must be refused with zero state change.
  (st, resp) := st.step (.admitCode modUnadmitted)
  check "reject unadmitted code module" (resp == .rejected "ring0 admission failed" && st == demoInit)

  -- 2. Admit producer & consumer modules, plus deduplicate repeated elfHash.
  (st, resp) := st.step (.admitCode modProducer)
  check "admit producer module" (resp == .codeAdmitted 0 false)
  (st, resp) := st.step (.admitCode modProducer)
  check "deduplicate identical elfHash" (resp == .codeAdmitted 0 true && st.codeModules.length == 1)
  (st, resp) := st.step (.admitCode modConsumer)
  check "admit consumer module" (resp == .codeAdmitted 1 false)

  -- 3. Adversarial: spawning an unknown codeId must fail.
  (st, resp) := st.step (.spawnSip 99 1000 (UInt64.ofNat 0xFFFF888010000000) 65536)
  check "reject unknown codeId" (resp == .rejected "unknown or unadmitted codeId")

  -- 4. Spawn SIP 0 (producer) and SIP 1 (consumer).
  (st, resp) := st.step (.spawnSip 0 1000 (UInt64.ofNat 0xFFFF888010000000) 65536)
  check "spawn SIP 0" (resp == .sipSpawned 0)
  (st, resp) := st.step (.spawnSip 1 1000 (UInt64.ofNat 0xFFFF888010020000) 65536)
  check "spawn SIP 1" (resp == .sipSpawned 1)

  -- 5. Cooperative M:N round-robin scheduling on 2 cores + fuel yield.
  (st, resp) := st.step (.dispatch 0)
  check "dispatch SIP 0 onto core 0" (resp == .dispatched 0)
  (st, resp) := st.step (.dispatch 1)
  check "dispatch SIP 1 onto core 1" (resp == .dispatched 1)
  (st, resp) := st.step (.dispatch 0)
  check "reject double-dispatch on busy core 0" (resp == .rejected "core busy, out of range, or empty runQueue")
  (st, resp) := st.step (.yieldFuel 0 0)
  check "SIP 0 yields on fuel safepoint" (resp == .ok && st.sched.runQueue == [0])
  (st, resp) := st.step (.dispatch 0)
  check "re-dispatch SIP 0 onto core 0" (resp == .dispatched 0)

  -- 6. Cross-class & cross-SIP defragmentation: SIP 0 allocates slab 0 for class 4 (32B),
  --    releases it when empty, and SIP 1 immediately gets slab 0 for class 50 (4 KiB)!
  (st, resp) := st.step (.allocSlab 0 4)
  check "SIP 0 allocates slab 0 for class 4" (resp == .slabAllocated 0)
  (st, resp) := st.step (.setSlabUsed 0 0 12)
  check "SIP 0 updates usedCells=12" (resp == .ok)
  (st, resp) := st.step (.freeSlab 0 0)
  check "refuse freeing non-empty slab" (resp == .rejected "slab not empty or not owned by sip")
  (st, resp) := st.step (.setSlabUsed 0 0 0)
  check "SIP 0 empties slab 0" (resp == .ok)
  (st, resp) := st.step (.freeSlab 0 0)
  check "SIP 0 releases empty slab 0 back to global pool" (resp == .ok)
  (st, resp) := st.step (.allocSlab 1 50)
  check "SIP 1 reuses exact slab 0 for class 50 (zero stranding)" (resp == .slabAllocated 0)

  -- 7. Open content-addressed typed channel Chan(typePacket) from SIP 0 -> SIP 1.
  (st, resp) := st.step (.openChannel 0 1 typePacket 4)
  check "open typed channel 0 (typePacket)" (resp == .chanOpened 0)

  -- 8. Zero-copy frozen immutable arena (`rc < 0`, `PF_R`) sharing + type safety negative controls.
  (st, resp) := st.step (.allocSlab 0 8)
  check "SIP 0 allocates slab 1 for frozen payload" (resp == .slabAllocated 1)
  (st, resp) := st.step (.freezeSlab 0 1 typePacket)
  check "SIP 0 seals slab 1 into frozen arena 0" (resp == .arenaFrozen 0)
  (st, resp) := st.step (.sendFrozen 0 0 0 64 typeWrong)
  check "reject frozen send with mismatched typeAddr" (resp == .rejected "arena capability or typeAddr mismatch")
  (st, resp) := st.step (.sendFrozen 1 0 0 64 typePacket)
  check "reject frozen send by non-holder SIP 1" (resp == .rejected "arena capability or typeAddr mismatch")
  (st, resp) := st.step (.sendFrozen 0 0 0 64 typePacket)
  check "SIP 0 zero-copy sends frozen arena 0 over channel 0" (resp == .ok)
  -- SIP 0 drops its own handle BEFORE SIP 1 receives; channel ref keeps arena 0 alive!
  (st, resp) := st.step (.dropArena 0 0)
  check "SIP 0 drops arena 0 while in-channel ref keeps it alive" (resp == .ok && (st.mem.findArena? 0).isSome)
  (st, resp) := st.step (.recvMsg 1 0 8)
  check "SIP 1 receives zero-copy frozen pointer" (resp == .msgReceived (.frozen 0 64 typePacket))
  -- Now SIP 1 drops the final handle -> slab 1 automatically returns to `.free`!
  (st, resp) := st.step (.dropArena 1 0)
  check "final drop reclaims frozen arena 0 and frees slab 1"
    (resp == .ok && (st.mem.findArena? 0).isNone &&
      (st.mem.findSlab? 1).map (·.owner) == some .free)

  -- 9. Zero-copy unique (`!`) exchange-slab ownership transfer.
  (st, resp) := st.step (.allocSlab 0 12)
  check "SIP 0 allocates slab 1 for unique transfer" (resp == .slabAllocated 1)
  (st, resp) := st.step (.sendOwned 0 0 1 0 typeWrong)
  check "reject owned send with wrong typeAddr"
    (resp == .rejected "channel closed, full, wrong sender, or typeAddr mismatch")
  (st, resp) := st.step (.sendOwned 0 0 1 0 typePacket)
  check "SIP 0 detaches slab 1 into channel 0 (.inTransit 0)"
    (resp == .ok && (st.mem.findSlab? 1).map (·.owner) == some (.inTransit 0))
  (st, resp) := st.step (.freeSlab 0 1)
  check "sender immediately cannot free in-transit slab 1"
    (resp == .rejected "slab not empty or not owned by sip")
  (st, resp) := st.step (.recvMsg 1 0 12)
  check "SIP 1 attaches slab 1 exclusively with zero copy"
    (resp == .msgReceived (.owned 1 0 typePacket) &&
      (st.mem.findSlab? 1).map (·.owner) == some (.sipPrivate 1 12))

  -- 10. Crash/kill isolation & complete reclamation (including in-transit slabs!).
  (st, resp) := st.step (.allocSlab 0 6)
  check "SIP 0 allocates slab 2" (resp == .slabAllocated 2)
  (st, resp) := st.step (.sendOwned 0 0 2 0 typePacket)
  check "SIP 0 puts slab 2 in transit on channel 0" (resp == .ok)
  (st, resp) := st.step (.killSip 0 .fuelPolicy)
  check "kill SIP 0 reclaims slab 2 (in-transit) and keeps SIP 1's slabs 0 & 1 intact"
    (resp == .ok &&
      (st.mem.findSlab? 2).map (·.owner) == some .free &&
      (st.mem.findSlab? 0).map (·.owner) == some (.sipPrivate 1 50) &&
      (st.mem.findSlab? 1).map (·.owner) == some (.sipPrivate 1 12))
  (st, resp) := st.step (.exitSip 1 0)
  check "exit SIP 1 returns all 4 slabs to global .free pool (0 leaks)"
    (resp == .ok && st.mem.freeSlabCount == 4 && st.mem.slabs.length == 4 && st.mem.arenas.isEmpty)

  -- 11. Multi-entrypoint `.ixsip` codec roundtrip, pure-stub confinement, `rel32` patch, and cache.
  let vkPinned : Digest := Digest.ofNats 0x51 0x52 0x53 0x54
  let vkWrong  : Digest := Digest.ofNats 0x99 0x98 0x97 0x96
  let imgCodeHash : Digest := Digest.ofNats 0x71 0x72 0x73 0x74
  let workerAddr  : Digest := Digest.ofNats 0x50 0x60 0x70 0x80
  let parserAddr  : Digest := Digest.ofNats 0x50 0x60 0x70 0x81
  let typeUnit    : Digest := Digest.ofNats 0x00 0x00 0x00 0x01
  let workerEntry : EntrySpec :=
    { targetAddr := workerAddr
      textOffset := 0
      kind := .monadic
      params := [.frozen typePacket, .inlineWord typeUnit]
      retType := typeUnit }
  let parserEntry : EntrySpec :=
    { targetAddr := parserAddr
      textOffset := 6
      kind := .pure
      params := [.frozen typePacket]
      retType := typePacket }
  -- Synthetic `.text`: `nop` (0x90), `call rel32` placeholder at off 1, `nop`, `call rel32` at off 7, `ret` (0xC3)
  let sampleText : List UInt8 :=
    [0x90, 0xE8, 0, 0, 0, 0, 0x90, 0xE8, 0, 0, 0, 0, 0xC3]
  let sampleImg : Format.IxSipImage :=
    { version := Format.currentVersion
      isa := .x86_64_base
      policy := .plainRc
      initOffset := 0
      minStackBytes := 4096
      envRoot := Digest.ofNats 10 20 30 40
      entries := [workerEntry, parserEntry]
      text := sampleText
      rodata := [0xDE, 0xAD, 0xBE, 0xEF]
      relocs :=
        [ { textOffset := 1, stub := .slabAlloc }
        , { textOffset := 7, stub := .ipcSend } ]
      boundaryTypes := [{ typeAddr := typePacket, firstOrder := true, abiVersion := 1 }]
      proof := .starkProof [1, 2, 3] vkPinned [9, 8, 7, 6] }
  let encoded := Format.encodeImage sampleImg
  check ".ixsip multi-entrypoint encode/decode exact roundtrip" (Format.decodeImage encoded == some sampleImg)
  let actorEntry : EntrySpec :=
    { targetAddr := Digest.ofNats 0x50 0x60 0x70 0x82
      textOffset := 0
      kind := .actor
      params := []
      retType := typePacket }
  let actorImg := { sampleImg with entries := [actorEntry] }
  check ".ixsip EntryKind.actor encode/decode exact roundtrip"
    (Format.decodeImage (Format.encodeImage actorImg) == some actorImg &&
     Format.validateImage actorImg == true)
  check ".ixsip rejects trailing bytes" (Format.decodeImage (encoded ++ [0]) == none)
  check ".ixsip rejects corrupted magic" (Format.decodeImage (0x00 :: encoded.tail) == none)
  check ".ixsip structural validation succeeds" (Format.validateImage sampleImg == true)
  -- Adversarial: pure-only module containing `.ipcSend` reloc must fail validation
  let badPureImg := { sampleImg with entries := [parserEntry] }
  check ".ixsip pure-only module rejects ipcSend relocation" (Format.validateImage badPureImg == false)
  let goodPureImg := { badPureImg with relocs := [{ textOffset := 1, stub := .slabAlloc }] }
  check ".ixsip pure-only module accepts slabAlloc-only relocation" (Format.validateImage goodPureImg == true)

  -- Load-time `call rel32` patching into a 2 GiB code window (stubs BEFORE loadBase -> negative rel32!)
  let windowBase : UInt64 := UInt64.ofNat 0xFFFFFFFFC0000000
  let loadBase : UInt64 := windowBase + UInt64.ofNat 0x1000
  let stubTable : Format.StubId → UInt64 := fun s =>
    windowBase + UInt64.ofNat (16 * s.toUInt8.toNat)
  let patched? := Format.patchImageText loadBase stubTable sampleImg
  check ".ixsip load-time rel32 patch succeeds inside 2 GiB window" patched?.isSome
  match patched? with
  | none => throw <| IO.userError "unreachable"
  | some patched =>
    check ".ixsip patch preserves length and non-disp bytes (nop, 0xE8, ret)"
      (patched.length == sampleText.length &&
       patched[0]? == some 0x90 && patched[1]? == some 0xE8 &&
       patched[6]? == some 0x90 && patched[7]? == some 0xE8 &&
       patched[12]? == some 0xC3)
    -- Off 1 (`slabAlloc` = stub 1 -> windowBase + 16), nextRip = windowBase + 0x1006 -> delta = -0xFF6 = 0xFFFFF00A
    check ".ixsip patch writes exact negative two's-complement rel32 for slabAlloc"
      (patched[2]? == some 0x0A && patched[3]? == some 0xF0 &&
       patched[4]? == some 0xFF && patched[5]? == some 0xFF)
  -- Adversarial: stub > 2 GiB away must fail closed
  let farStubTable : Format.StubId → UInt64 := fun _ => UInt64.ofNat 0x1000
  check ".ixsip patch rejects out-of-range (>2 GiB) stub displacement"
    (Format.patchImageText loadBase farStubTable sampleImg == none)
  -- Adversarial: non-zero pre-relocation displacement must fail validation
  let dirtyImg := { sampleImg with text := sampleText.set 2 0x01 }
  check ".ixsip rejects non-zero pre-relocation displacement bytes"
    (Format.validateImage dirtyImg == false)

  -- Content-addressed admission cache + fail-closed prod vs dev policy
  let prodPol : Format.AdmissionPolicy :=
    { allowDevUnsigned := false, pinnedVkHash := vkPinned, hostIsa := .x86_64_avx2 }
  let devPol : Format.AdmissionPolicy :=
    { allowDevUnsigned := true, pinnedVkHash := vkPinned, hostIsa := .x86_64_avx2 }
  let acceptStark : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => false
      verifyStark := fun h _ vk _ => h == imgCodeHash && vk == vkPinned }
  let rejectAll : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => false
      verifyStark := fun _ _ _ _ => false }
  let devImg := { sampleImg with proof := .devUnsigned }
  let wrongVkImg := { sampleImg with proof := .starkProof [1, 2, 3] vkWrong [9, 8, 7, 6] }
  let cache0 := Format.AdmissionCache.empty

  match Format.admitImage prodPol acceptStark cache0 imgCodeHash loadBase devImg with
  | .rejected _ => check "prod policy rejects .devUnsigned .ixsip" true
  | _ => check "prod policy rejects .devUnsigned .ixsip" false
  match Format.admitImage devPol rejectAll cache0 imgCodeHash loadBase devImg with
  | .admittedVerified _ cacheDev =>
    check "dev policy accepts .devUnsigned without polluting verified cache"
      (cacheDev == cache0)
  | _ => check "dev policy accepts .devUnsigned without polluting verified cache" false
  match Format.admitImage prodPol acceptStark cache0 imgCodeHash loadBase wrongVkImg with
  | .rejected _ => check "prod policy rejects mismatched STARK vkHash" true
  | _ => check "prod policy rejects mismatched STARK vkHash" false
  match Format.admitImage prodPol acceptStark cache0 imgCodeHash loadBase sampleImg with
  | .admittedVerified mod1 cache1 =>
    check "first STARK admission succeeds and populates cache"
      (mod1.ring0Admitted && mod1.elfHash == imgCodeHash)
    -- Second admission with REJECT-ALL verifiers hits cache without re-checking STARK!
    match Format.admitImage prodPol rejectAll cache1 imgCodeHash (loadBase + 0x2000) sampleImg with
    | .admittedFromCache mod2 _ =>
      check "repeat admission hits cache and skips STARK verifier"
        (mod2.elfHash == imgCodeHash && mod2.codeBase == loadBase + 0x2000)
    | _ => check "repeat admission hits cache and skips STARK verifier" false
  | _ => check "first STARK admission succeeds and populates cache" false

  -- 12. Primitive `RtM` interaction monad + Shell SIP `load` -> Function Registry -> typed `spawn`
  --     + Principal/Account subtree teardown (`killAccount`).
  let mut rtSt := demoInit
  let (s1, r1) := rtSt.step (.createAccount 1 (Digest.ofNats 0xAA 0xBB 0xCC 0xDD) none 4 10)
  rtSt := s1
  check "create Alice principal account 0" (r1 == .accountCreated 0)
  let shellAddr := Digest.ofNats 0x11 0x12 0x13 0x14
  let shellMod : CodeModule :=
    { id := 0, elfHash := Digest.ofNats 0x21 0x22 0x23 0x24,
      envRoot := Digest.ofNats 1 2 3 4, targetAddr := shellAddr,
      codeBase := 0xFFFFFFFFC0001000, textSize := 256, ring0Admitted := true,
      entries := [{ targetAddr := shellAddr, textOffset := 0, kind := .monadic,
                    params := [], retType := typeUnit }] }
  let (s2, _) := rtSt.step (.admitCode shellMod)
  let (s3, r3) := s2.step (.spawnEntry none 0 shellAddr [] 1000 0xFFFF880000100000 4096)
  rtSt := s3
  check "bootstrap Alice's Shell SIP (sip 0) in account 0" (r3 == .sipSpawned 0)
  let (s4, _) := rtSt.step (.allocSlab 0 8)
  rtSt := s4

  -- Write a real `do`-notation `RtM` Shell program that:
  --   1. checks `lookupEntry` for `workerAddr` (not loaded yet -> `none`),
  --   2. loads `workerMod` via `loadCode` (populating Function Registry),
  --   3. checks `lookupEntry` again (now `some`),
  --   4. freezes its config slab into a zero-copy `FrozenPtr`,
  --   5. spawns `workerAddr` with typed `[.frozen, .inlineWord]` args into Alice's account!
  let workerMod := Format.toAdmittedCodeModule imgCodeHash loadBase sampleImg
  let lookupCap : LookupCap := { holder := 0 }
  let loadCap   : LoadCap   := { holder := 0 }
  let spawnCap  : SpawnCap  := { holder := 0, account := 0 }
  let shellProg : RtM (Bool × Bool × Except RtErr SipId) := do
    let beforeLoad ← RtM.lookupEntry lookupCap workerAddr
    let _ ← RtM.loadCode loadCap workerMod
    let afterLoad ← RtM.lookupEntry lookupCap workerAddr
    match ← RtM.freeze (ta := typePacket) ({ slab := 0, offset := 64 } : OwnedPtr typePacket) with
    | .error e => pure (beforeLoad.isNone, afterLoad.isSome, .error e)
    | .ok frozenCfg =>
      let child? ← RtM.spawn spawnCap workerAddr
        [.frozen frozenCfg.arena frozenCfg.offset typePacket, .inlineWord 42 typeUnit]
      pure (beforeLoad.isNone, afterLoad.isSome, child?)

  -- Step `shellProg` directly on `MonitorState.step` via `RtM.stepRtM`!
  let rec runRtM {α : Type} : Nat → MonitorState → SipId → CoreId → RtM α → MonitorState × Option α
    | 0, st, _, _, _ => (st, none)
    | n + 1, st, sid, core, prog =>
      match RtM.stepRtM st sid core prog with
      | .finished st' val => (st', some val)
      | .exited st' _     => (st', none)
      | .stepped st' next => runRtM n st' sid core next
  let (rtSt', shellResult?) := runRtM 16 rtSt 0 0 shellProg
  rtSt := rtSt'

  check "RtM Shell SIP executed lookup -> load -> freeze -> typed zero-copy spawn"
    (match shellResult? with | some (true, true, .ok 1) => true | _ => false)
  -- Verify child SIP 1 received a live `.sip 1` ref on frozen arena 0!
  check "spawnEntry atomically added .sip 1 ref to frozen arena 0"
    (match rtSt.mem.findArena? 0 with
     | some a => a.refs.contains (.sip 0) && a.refs.contains (.sip 1)
     | none => false)
  -- Adversarial: spawning with wrong typeAddr fails closed
  let (_, rBadArg) := rtSt.step (.spawnEntry (some 0) 0 workerAddr
    [.frozen 0 64 typeWrong, .inlineWord 42 typeUnit] 1000 0xFFFF880000200000 4096)
  check "spawnEntry rejects mismatched SpawnArg typeAddr"
    (rBadArg == .rejected "spawn argument type or capability mismatch")
  -- Account subtree teardown: `killAccount 0` tears down BOTH Shell SIP 0 and Worker SIP 1
  -- and reclaims frozen arena 0 + all 4 slabs!
  let (sKillAcc, rKillAcc) := rtSt.step (.killAccount 0 .monitorKill)
  check "killAccount 0 tears down entire Alice subtree and reclaims all 4 slabs"
    (rKillAcc == .ok && sKillAcc.mem.freeSlabCount == 4 && sKillAcc.mem.arenas.isEmpty)

  -- Universe-0 `RtPureStep` -> `RtStepMachine` matches `RtM.next` identically on concrete traces
  let yieldTwice : RtM.RtPureStep Nat :=
    { init := 2
      isDone := fun n => n == 0
      nextOp := fun _ => .yield
      advance := fun n _ => n - 1 }
  check "RtPureStep yields twice then completes identically to RtM.next"
    (yieldTwice.toStepMachine.run 2 [] == .request .yield &&
     yieldTwice.toStepMachine.run 2 [.unit] == .request .yield &&
     yieldTwice.toStepMachine.run 2 [.unit, .unit] == .done &&
     yieldTwice.toStepMachine.run 2 [.unit, .unit] == RtM.next yieldTwice.toRtM [.unit, .unit])

  -- Numeric `StepReq` ABI codec (IxCC.Exe.Machine kinds 0..3 + IxOS kinds 4..7)
  check "StepReq encode/decode roundtrips arg, write, exit, read, yield, rtOp, bufPut"
    (RtM.StepReq.decode (RtM.StepReq.arg.encode) == some .arg &&
     RtM.StepReq.decode ((RtM.StepReq.write 1 65).encode) == some (.write 1 65) &&
     RtM.StepReq.decode ((RtM.StepReq.write 2 10).encode) == some (.write 2 10) &&
     RtM.StepReq.decode ((RtM.StepReq.exit 0).encode) == some (.exit 0) &&
     RtM.StepReq.decode (RtM.StepReq.read.encode) == some .read &&
     RtM.StepReq.decode (RtM.StepReq.yield.encode) == some .yield &&
     RtM.StepReq.decode ((RtM.StepReq.rtOp 6).encode) == some (.rtOp 6) &&
     RtM.StepReq.decode ((RtM.StepReq.bufPut 72).encode) == some (.bufPut 72))

  -- `HeapAbi`: synthetic 2-node IxCC `Expr` slab validation, immortal sealing, and escape refusal
  let writeU64 (bs : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
    (List.range 8).foldl (fun acc i =>
      acc.set! (off + i) (UInt8.ofNat ((v >>> UInt64.ofNat (8 * i)) &&& 0xFF).toNat)) bs
  let testBase : UInt64 := 0x00007fff00000000
  let zeroSlab : ByteArray := ByteArray.mk (Array.replicate 1024 0)
  -- Leaf cell at +640 (`scan=1, cls=2, tag=0, rc=0`, field0 = Nat immediate 7 = 15)
  let leafHdr : UInt64 := (1 : UInt64) ||| ((2 : UInt64) <<< 8) ||| ((0 : UInt64) <<< 16)
  -- Parent cell at +656 (`scan=2, cls=3, tag=1, rc=0`, field0 = leaf ptr, field1 = Nat immediate 9 = 19)
  let parHdr : UInt64 := (2 : UInt64) ||| ((3 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 16)
  let goodSlab :=
    writeU64 (writeU64 (writeU64 (writeU64 (writeU64 zeroSlab
      640 leafHdr) 648 (HeapAbi.encodeNatWord 7))
      656 parHdr) 664 (testBase + 640)) 672 (HeapAbi.encodeNatWord 9)
  let sealedOpt := HeapAbi.sealSlabGraph testBase goodSlab (testBase + 656)
  check "HeapAbi.sealSlabGraph validates & stamps INT32_MIN preserving scan/cls/tag"
    (match sealedOpt with
     | none => false
     | some sealed =>
       match HeapAbi.readU64LE? sealed 640, HeapAbi.readU64LE? sealed 656 with
       | some lh, some ph =>
         HeapAbi.hdrIsImmortal lh && HeapAbi.hdrScan lh == 1 && HeapAbi.hdrCls lh == 2 && HeapAbi.hdrTag lh == 0 &&
         HeapAbi.hdrIsImmortal ph && HeapAbi.hdrScan ph == 2 && HeapAbi.hdrCls ph == 3 && HeapAbi.hdrTag ph == 1
       | _, _ => false)
  -- Adversarial: pointer escaping slab (`testBase + 64`, inside ctx header < 640) MUST be rejected!
  let badSlab := writeU64 goodSlab 664 (testBase + 64)
  check "HeapAbi.sealSlabGraph rejects pointer escaping into ctx header (< 640)"
    ((HeapAbi.sealSlabGraph testBase badSlab (testBase + 656)).isNone)

  -- Channel transfer (`transferSender`) + clean `exitSip` half-close draining an OWNED reply
  let hcSt := MonitorState.init 2 (MemPool.mkUniform 0xFFFF880000000000 65536 4 4)
  let pureEntry : EntrySpec :=
    { targetAddr := workerAddr
      textOffset := 0
      kind := .pure
      params := [.chanSend typePacket]
      retType := typePacket }
  let pureMod : CodeModule :=
    { id := 0, elfHash := Digest.ofNats 0xAA 0xBB 0xCC 0xDD,
      envRoot := Digest.ofNats 1 2 3 4, targetAddr := workerAddr,
      codeBase := 0xFFFFFFFFC0001000, textSize := 4096,
      ring0Admitted := true, entries := [pureEntry] }
  let (hcSt1, _) := hcSt.step (.admitCode pureMod)
  let (hcSt2, _) := hcSt1.step (.createAccount 42 (Digest.ofNats 9 9 9 9) none 4 1)
  let (hcSt3, _) := hcSt2.step (.spawnSip 0 1000 0xFFFF880000100000 4096) -- parent sip 0
  let (hcSt4, rCh) := hcSt3.step (.openChannel 0 0 typePacket 1) -- self-channel 0
  let (hcSt5, rSp) := hcSt4.step (.spawnEntry (some 0) 0 workerAddr [.chanSend 0] 1000 0xFFFF880000200000 4096)
  let (hcSt6, rAl) := hcSt5.step (.allocSlab 1 4)
  let (hcSt7, rSd) := hcSt6.step (.sendOwned 1 0 0 704 typePacket)
  let (hcSt8, rEx) := hcSt7.step (.exitSip 1 0) -- child exits BEFORE parent receives!
  let (hcSt9, rRv) := hcSt8.step (.recvMsg 0 0 4) -- parent STILL drains the OWNED reply!
  let (hcSt10, _)  := hcSt9.step (.exitSip 0 0)
  check "transferSender + exitSip half-close lets parent drain OWNED reply after child exits (0 leaks)"
    (rCh == .chanOpened 0 && rSp == .sipSpawned 1 && rAl == .slabAllocated 0 &&
     rSd == .ok && rEx == .ok && rRv == .msgReceived (.owned 0 704 typePacket) &&
     hcSt10.mem.freeSlabCount == 4)

  -- Account-level slab quota enforcement (`account_slab_quota_enforced`)
  let qSt0 := MonitorState.init 2 (MemPool.mkUniform 0xFFFF880000000000 65536 8 8)
  let (qSt1, _) := qSt0.step (.admitCode pureMod)
  let (qSt2, _) := qSt1.step (.createAccount 77 (Digest.ofNats 7 7 7 7) none 2 1)
  let (qSt3, _) := qSt2.step (.spawnSip 0 1000 0xFFFF880000100000 4096) -- sip 0 in account 0 (quota=2)
  let (qSt4, qa1) := qSt3.step (.allocSlab 0 4)
  let (qSt5, qa2) := qSt4.step (.allocSlab 0 4)
  let (qSt6, qa3) := qSt5.step (.allocSlab 0 4) -- 3rd slab MUST be rejected by account quota=2!
  let (qSt7, _)   := qSt6.step (.freeSlab 0 0) -- freeing 1 slab restores headroom!
  let (qSt8, qa4) := qSt7.step (.allocSlab 0 4)
  check "Account.slabQuota enforces per-account cap and restores headroom on freeSlab"
    (qa1 == .slabAllocated 0 && qa2 == .slabAllocated 1 &&
     qa3 == .rejected "account slab quota exceeded" &&
     qa4 == .slabAllocated 0 && qSt8.accountPrivateSlabCount 0 == 2)

  runCapTests

  IO.println "ALL IXOS LIVING-RUNTIME TESTS PASSED!"

def runFsTests : IO Unit := do
  -- Unique `grantFsMount`, `openChanToPeer` (zero SipId leak), and `recvAny` multiplexing
  let fsAddr := Digest.ofNats 0xF5 1 2 3
  let pureEntry : EntrySpec :=
    { targetAddr := fsAddr
      textOffset := 0
      kind := .pure
      params := [.chanSend typePacket]
      retType := typePacket }
  let pureMod : CodeModule :=
    { id := 0, elfHash := Digest.ofNats 0xAA 0xBB 0xCC 0xDD,
      envRoot := Digest.ofNats 1 2 3 4, targetAddr := fsAddr,
      codeBase := 0xFFFFFFFFC0001000, textSize := 4096,
      ring0Admitted := true, entries := [pureEntry] }
  let fSt0 := MonitorState.init 2 (MemPool.mkUniform 0xFFFF880000000000 65536 8 8)
  let (fSt1, _) := fSt0.step (.admitCode pureMod)
  let (fSt2, _) := fSt1.step (.spawnSip 0 1000 0xFFFF880000100000 4096) -- fs sip 0
  let (fSt3, _) := fSt2.step (.spawnSip 0 1000 0xFFFF880000200000 4096) -- client sip 1
  let (fSt4, fg1) := fSt3.step (.grantFsMount 0)
  let (fSt5, fg2) := fSt4.step (.grantFsMount 1) -- second FS mount holder MUST be rejected!
  let (fSt6, fc0) := fSt5.step (.openChannel 1 0 typePacket 4) -- client 1 -> fs 0 (cid 0)
  let (fSt7, fc1) := fSt6.step (.openChanToPeer 0 0 false typePacket 4) -- subReq 1 -> 0 (cid 1)
  let (fSt8, fc2) := fSt7.step (.openChanToPeer 0 0 true typePacket 4)  -- subResp 0 -> 1 (cid 2)
  let (fSt9, _)   := fSt8.step (.dispatch 0) -- run fs sip 0 on core 0
  let (fSt10, fr1) := fSt9.step (.recvAny 0 [0, 1] 4) -- parks in blockedRecvAny [0, 1]!
  let (fSt11, _)  := fSt10.step (.sendWord 1 1 777 typePacket) -- wakes fs sip 0 via cid 1!
  let (fSt12, fr2) := fSt11.step (.recvAny 0 [0, 1] 4) -- receives from cid 1!
  let (fSt13, _)  := fSt12.step (.exitSip 0 0) -- revokes fsMountHolder!
  check "grantFsMount unique + openChanToPeer + recvAny wake/multiplex + revocation on exit"
    (fg1 == .ok && fg2 == .rejected "fs mount capability already held or sip not live" &&
     fc0 == .chanOpened 0 && fc1 == .chanOpened 1 && fc2 == .chanOpened 2 &&
     fr1 == .blockedAny && fr2 == .msgReceivedFrom 1 (.inlineWord 777 typePacket) &&
     fSt13.fsMountHolder == none)

  -- Reusable `IxOS.Fs` client library: `repeatBytes`, `splitChunks`, streaming `TextStats`,
  -- `pack`/`unpack` roundtrip, and `u64Lt`
  let pat : List UInt8 := "IxOS PF_R chunk 42!\n".toByteArray.data.toList
  let fullBytes := Fs.repeatBytes 500 pat
  let chunks := Fs.splitChunks fullBytes
  let streamed := chunks.foldl Fs.TextStats.updateBytes Fs.TextStats.empty
  let direct   := Fs.TextStats.updateList Fs.TextStats.empty fullBytes
  let packed   := Fs.TextStats.pack streamed
  check "IxOS.Fs splitChunks (10000B -> 3 chunks) + streaming TextStats == direct + pack roundtrip"
    (chunks.length == 3 &&
     chunks[0]?.map (·.size) == some 4093 &&
     chunks[1]?.map (·.size) == some 4093 &&
     chunks[2]?.map (·.size) == some 1814 &&
     streamed.bytes == 10000 && streamed.words == 2000 &&
     streamed.lines == 500 && streamed.bsum == 730000 &&
     streamed.bytes == direct.bytes && streamed.words == direct.words &&
     streamed.lines == direct.lines && streamed.bsum == direct.bsum &&
     Fs.TextStats.unpackBytes packed == 10000 &&
     Fs.TextStats.unpackWords packed == 2000 &&
     Fs.TextStats.unpackLines packed == 500 &&
     Fs.TextStats.unpackSum packed == 730000 &&
     Fs.u64Lt 4093 10000 == true && Fs.u64Lt 10000 10000 == false &&
     Fs.u64Lt 10000 4093 == false)

  -- Reusable `IxOS.Stream` library: tail-recursive `asciiUpperBytes` chunk invariance + idempotence
  let rawStr := "Hello from IxOS Capability Shell!"
  let upStr := String.fromUTF8! (Stream.asciiUpperBytes rawStr.toByteArray)
  let bigUpperChunks := chunks.map Stream.asciiUpperBytes
  let bigUpperStats := bigUpperChunks.foldl Fs.TextStats.updateBytes Fs.TextStats.empty
  let bigDirectUpper := Fs.TextStats.updateList Fs.TextStats.empty (Stream.asciiUpperList fullBytes)
  check "IxOS.Stream asciiUpperBytes matches exact uppercase, preserves chunk invariance & stats"
    (upStr == "HELLO FROM IXOS CAPABILITY SHELL!" &&
     String.fromUTF8! (Stream.asciiUpperBytes upStr.toByteArray) == upStr &&
     bigUpperStats.bytes == 10000 && bigUpperStats.words == 2000 &&
     bigUpperStats.lines == 500 && bigUpperStats.bsum == bigDirectUpper.bsum &&
     bigUpperStats.bsum == 634000)

  -- Streaming chunk-boundary-invariant `grepStepChunk` / `grepAll` across mid-token splits
  let needle := "chunk".toByteArray.data.toList
  let mixed := "alpha line\nIxOS chunk one\nbeta line\nfinal chunk".toByteArray.data.toList
  let c1 := mixed.take 17 -- splits right inside "chunk"!
  let c2 := mixed.drop 17
  let (gOut1, gCarry1) := Stream.grepStepChunk needle [] c1
  let (gOut2, gCarry2) := Stream.grepStepChunk needle gCarry1 c2
  let gStreamed := gOut1 ++ gOut2 ++ Stream.grepFlushCarry needle gCarry2
  let gDirect   := Stream.grepAll needle mixed
  let gExpected := "IxOS chunk one\nfinal chunk".toByteArray.data.toList
  check "IxOS.Stream grepStepChunk/grepAll matches across mid-token chunk boundary + EOF carry"
    (gStreamed == gDirect && gDirect == gExpected &&
     Stream.grepAll "NO_MATCH".toByteArray.data.toList mixed == [])

  -- Pure-Ix BLAKE3-256 + FsCore (confinement, attenuation, page cache, MemFsTree) + ObjectStore
  let b3Empty := FsAbi.hash256ToHexStr (Blake3.blake3Bytes [])
  let b3Abc   := FsAbi.hash256ToHexStr (Blake3.blake3Bytes (FsAbi.bytesOfStr "abc"))
  check "IxOS.Blake3 matches official BLAKE3-256 vectors for '' and 'abc'"
    (b3Empty == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" &&
     b3Abc == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85")

  -- FsCore path confinement, monotonic DirCap attenuation, and MemFsTree CRUD
  let rootCap := FsCore.rootMountCap 0 1 true
  let roChild? := FsCore.mintAttenuatedCap [rootCap] rootCap "alice/src" false 2 3
  let roOk := match roChild? with
    | .ok c =>
      c.prefix == "alice/src" && !c.writable && !c.isRoot &&
      (match FsCore.mintAttenuatedCap [rootCap, c] c "." true 4 5 with
       | .error e => e == Fs.errAcces
       | .ok _ => false)
    | .error _ => false
  let (t1, _) := FsCore.memMkdir FsCore.emptyMemTree "alice"
  let (t2, _) := FsCore.memMkdir t1 "alice/src"
  let (t3, _) := FsCore.memWrite t2 "alice/src/b.txt" 0 Fs.openAtomic "two".toByteArray
  let (t4, _) := FsCore.memWrite t3 "alice/src/a.txt" 0 Fs.openAtomic "one".toByteArray
  let readdirOk := match FsCore.memReaddir t4 "alice/src" with
    | Fs.FsResp.okBytes _ _ bs => String.fromUTF8! bs == "F 3 a.txt\nF 3 b.txt\n"
    | _ => false
  check "IxOS.FsCore path confinement, monotonic attenuation, and sorted MemFsTree CRUD"
    (roOk && readdirOk &&
     FsCore.resolveUnderPrefix "alice/src" "../secret.txt" == none &&
     FsCore.resolveUnderPrefix "alice/src" "/etc/passwd" == none)

  -- §2.7 BLAKE3 ObjectStore envelope roundtrip, schema-mismatch refusal & 1-bit disk flip refusal
  let envRaw := ObjectStoreCodec.encodeEnvelopeBytes ObjectStore.demoTypeA
    (FsAbi.bytesOfStr ObjectStore.demoPayloadStr)
  let envHash := Blake3.blake3Bytes envRaw
  let envGood := match ObjectStore.verifyEnvelope envHash ObjectStore.demoTypeA envRaw with
    | .ok ps => FsAbi.bytesEq ps (FsAbi.bytesOfStr ObjectStore.demoPayloadStr)
    | .error _ => false
  let envBadType := match ObjectStore.verifyEnvelope envHash ObjectStore.demoTypeB envRaw with
    | .error e => e == Abi.errTypeMismatch
    | .ok _ => false
  let envCorrupt := match ObjectStore.verifyEnvelope envHash ObjectStore.demoTypeA
      (ObjectStore.flipLastByte envRaw) with
    | .error e => e == Abi.errCorrupt
    | .ok _ => false
  check "IxOS.ObjectStore verifyEnvelope accepts honest, rejects schema mismatch (71) & bitflip (74)"
    (envGood && envBadType && envCorrupt &&
     FsCore.isValidRelBytes (ObjectStoreCodec.blobFileNameBytes envHash))

  -- Hardening regression suite (Blockers #1-#5 + 4-chunk BLAKE3 + cache dedup):
  -- 1. Subdir RW DirCap rejects mutating "." in BOTH MemFS and LinuxFS, while allowing stat/readdir "."
  let rwSubCap? := FsCore.mintAttenuatedCap [rootCap] rootCap "alice" true 6 7
  let subDotHardened := match rwSubCap? with
    | .error _ => false
    | .ok subCap =>
      let (tUnl, rUnl) := FsCore.memFsDispatch t4 subCap (Fs.FsReq.unlink "." 1)
      let (tWr, rWr) := FsCore.memFsDispatch t4 subCap (Fs.FsReq.write "." 0 Fs.openAtomic "x".toByteArray)
      let (tMk, rMk) := FsCore.memFsDispatch t4 subCap (Fs.FsReq.mkdir ".")
      let (tRn1, rRn1) := FsCore.memFsDispatch t4 subCap (Fs.FsReq.rename "." "bob")
      let (tRn2, rRn2) := FsCore.memFsDispatch t4 subCap (Fs.FsReq.rename "src" ".")
      let (_, rStDot) := FsCore.memFsDispatch t4 subCap (Fs.FsReq.stat ".")
      let (_, rRdDot) := FsCore.memFsDispatch t4 subCap (Fs.FsReq.readdir ".")
      let linuxUnlDot := match FsServer.linuxDispatchReq [rootCap, subCap] [] subCap (Fs.FsReq.unlink "." 1) with
        | FsAbi.FsServerStep.sendChan _ _ (Fs.FsResp.err e) _ => e == Fs.errAcces
        | _ => false
      let linuxWrDot := match FsServer.linuxDispatchReq [rootCap, subCap] [] subCap
          (Fs.FsReq.write "." 0 Fs.openAtomic "x".toByteArray) with
        | FsAbi.FsServerStep.sendChan _ _ (Fs.FsResp.err e) _ => e == Fs.errAcces
        | _ => false
      let errIsAcces (r : Fs.FsResp) : Bool := match r with | Fs.FsResp.err e => e == Fs.errAcces | _ => false
      let okStatDir (r : Fs.FsResp) : Bool := match r with | Fs.FsResp.okStat k _ _ => k == 2 | _ => false
      let okReaddir (r : Fs.FsResp) : Bool := match r with | Fs.FsResp.okBytes _ _ _ => true | _ => false
      errIsAcces rUnl && errIsAcces rWr && errIsAcces rMk && errIsAcces rRn1 && errIsAcces rRn2 &&
      tUnl.entries.length == t4.entries.length && tWr.entries.length == t4.entries.length &&
      tMk.entries.length == t4.entries.length &&
      tRn1.entries.length == t4.entries.length && tRn2.entries.length == t4.entries.length &&
      okStatDir rStDot && okReaddir rRdDot && linuxUnlDot && linuxWrDot
  check "Subdir RW DirCap rejects mutating '.' in MemFS & LinuxFS while permitting stat/readdir '.'"
    subDotHardened

  -- 2. LinuxFS rename invalidates entire PF_R cache (including descendants of renamed dirs)
  let dummyCache : List FsCore.PageCacheEntry :=
    [{ hostPath := "alice/src/a.txt", offset := 0, reqLen := 4093, fileSize := 3,
       mtime := 1, resp := Fs.FsResp.okUnit 0 }]
  let renameClearsCache := match FsServer.linuxDispatchReq [rootCap] dummyCache rootCap
      (Fs.FsReq.rename "alice/src" "alice/dst") with
    | FsAbi.FsServerStep.hostFsRename _ _ (FsServer.LinuxFsState.afterUnit _ c' _) => c'.isEmpty
    | _ => false
  check "LinuxFS rename clears full PF_R page cache (no stale descendant entries)" renameClearsCache

  -- 3. Chunked MemFS (>4,093B multi-chunk write/read, sparse offset DoS cap, O_TRUNC without O_CREAT, capped readdir)
  let (tm1, rw1) := FsCore.memWrite FsCore.emptyMemTree "big.bin" 0 Fs.openAtomic (chunks[0]!)
  let (tm2, rw2) := FsCore.memWrite tm1 "big.bin" 4093 Fs.openCreate (chunks[1]!)
  let (tm3, rw3) := FsCore.memWrite tm2 "big.bin" 8186 Fs.openCreate (chunks[2]!)
  let rBig1 := FsCore.memRead tm3 "big.bin" 0 4093
  let rBig2 := FsCore.memRead tm3 "big.bin" 4093 4093
  let rBig3 := FsCore.memRead tm3 "big.bin" 8186 4093
  let rBigCross := FsCore.memRead tm3 "big.bin" 4090 10
  let multiChunkOk :=
    (match rw1, rw2, rw3 with
     | Fs.FsResp.okWrite 4093, Fs.FsResp.okWrite 4093, Fs.FsResp.okWrite 1814 => true
     | _, _, _ => false) &&
    (match rBig1, rBig2, rBig3, rBigCross with
     | Fs.FsResp.okBytes 10000 _ b1, Fs.FsResp.okBytes 10000 _ b2,
       Fs.FsResp.okBytes 10000 _ b3, Fs.FsResp.okBytes 10000 _ bc =>
       b1 == chunks[0]! && b2 == chunks[1]! && b3 == chunks[2]! &&
       bc.data.toList == (fullBytes.drop 4090).take 10
     | _, _, _, _ => false)
  let (_, rSparse) := FsCore.memWrite FsCore.emptyMemTree "dos.bin" 1000000 Fs.openCreate "x".toByteArray
  let (_, rHighBit) := FsCore.memWrite FsCore.emptyMemTree "dos2.bin" 0x8000000000000000 Fs.openCreate "x".toByteArray
  let (_, rTruncNoCreate) := FsCore.memWrite FsCore.emptyMemTree "missing.bin" 0 Fs.openTrunc "x".toByteArray
  let sparseOk :=
    (match rSparse with | Fs.FsResp.err e => e == Fs.errNoMem | _ => false) &&
    (match rHighBit with | Fs.FsResp.err e => e == Fs.errNoMem | _ => false) &&
    (match rTruncNoCreate with | Fs.FsResp.err e => e == Fs.errNoEnt | _ => false)
  check "Chunked MemFS supports >4,093B multi-chunk I/O, blocks sparse/high-bit DoS, and enforces O_TRUNC"
    (multiChunkOk && sparseOk)

  -- 4. ObjectStore rejects unbounded typeAddr, trailing bytes on GET, short write on PUT, and deduplicates cache
  let badTypeAddr : Abi.Hash256 :=
    { ObjectStore.demoTypeA with h0 := 0x100000000 }
  let dummyStoreCtx : ObjectStore.ObjStoreCtx :=
    { storeReqCid := 0, storeRespCid := 1, fsReqCid := 2, fsRespCid := 3, cache := [] }
  let rejectsUnboundedType :=
    !ObjectStoreCodec.Hash256.isWellBounded badTypeAddr &&
    ObjectStoreCodec.Hash256.isWellBounded ObjectStore.demoTypeA &&
    match ObjectStore.handleObjStoreReq dummyStoreCtx
        (Abi.StoreReq.putBlob badTypeAddr "hi".toByteArray) with
    | FsAbi.FsServerStep.sendChan _ _ (Abi.StoreResp.err e) _ => e == Fs.errInval
    | _ => false
  let rejectsTrailingBytes :=
    match ObjectStore.runObjectStoreActor
        (ObjectStore.ObjStoreState.getWaitFsResp dummyStoreCtx envHash ObjectStore.demoTypeA)
        (FsAbi.FsServerEvent.okAux
          (Fs.FsResp.okBytes (UInt64.ofNat (envRaw.length + 1)) 0 (FsAbi.byteArrayOfList envRaw)) 0) with
    | FsAbi.FsServerStep.sendChan _ _ (Abi.StoreResp.err e) _ => e == Abi.errCorrupt
    | _ => false
  let rejectsShortWrite :=
    match ObjectStore.runObjectStoreActor
        (ObjectStore.ObjStoreState.putWaitFsResp dummyStoreCtx envHash ObjectStore.demoTypeA
          (FsAbi.byteArrayOfList (FsAbi.bytesOfStr ObjectStore.demoPayloadStr))
          (UInt64.ofNat (FsAbi.bytesOfStr ObjectStore.demoPayloadStr).length))
        (FsAbi.FsServerEvent.okAux (Fs.FsResp.okWrite 10) 0) with
    | FsAbi.FsServerStep.sendChan _ _ (Abi.StoreResp.err e) _ => e == Fs.errInval
    | _ => false
  let e1 : ObjectStoreCodec.StoreCacheEntry :=
    { blobHash := envHash, typeAddr := ObjectStore.demoTypeA, size := 1, resp := Abi.StoreResp.okUnit 0 }
  let e2 : ObjectStoreCodec.StoreCacheEntry :=
    { blobHash := envHash, typeAddr := ObjectStore.demoTypeA, size := 2, resp := Abi.StoreResp.okUnit 1 }
  let dedupCache := ObjectStoreCodec.insertStoreCache 8
    (ObjectStoreCodec.insertStoreCache 8 [] e1) e2
  let b3_3073 := FsAbi.hash256ToHexStr
    (Blake3.blake3Bytes ((List.range 3073).map (fun i => UInt8.ofNat (i % 251))))
  check "ObjectStore rejects unbounded typeAddr, trailing GET bytes, short PUT write, dedups cache & BLAKE3 3073B"
    (rejectsUnboundedType && rejectsTrailingBytes && rejectsShortWrite &&
     dedupCache.length == 1 && dedupCache.head?.map (·.size) == some 2 &&
     b3_3073 == "7124b49501012f81cc7f11ca069ec9226cecb8a2c850cfe644e327d22d3e1cd3")

  -- `IxOS.Util.Common` zero-NatLib helpers
  check "IxOS.Util.Common parseU64/u64ToDec/hex/strOfBytes/bytesEq/splitBytesSlice/unescape/parseU64Bound63"
    (Util.parseU64Str "0" == some 0 &&
     Util.parseU64Str "42" == some 42 &&
     Util.parseU64Str "" == none &&
     Util.parseU64Str "12a" == none &&
     Util.parseU64StrBound63 "9223372036854775807" == some 9223372036854775807 &&
     Util.parseU64StrBound63 "9223372036854775808" == none &&
     Util.parseU64StrBound63 "18446744073709551616" == none &&
     Util.parseU64StrBound63 "" == none &&
     Util.splitBytesSlice 3 [1, 2, 3, 4, 5] == ([1, 2, 3], [4, 5]) &&
     Util.splitBytesSlice 0 [1, 2] == ([], [1, 2]) &&
     Util.unescapeBytes "a\\nb\\tc\\rd\\se\\0\\\\".toByteArray.data.toList ==
       some [97, 10, 98, 9, 99, 13, 100, 32, 101, 0, 92] &&
     Util.unescapeBytes "abc\\".toByteArray.data.toList == none &&
     Util.unescapeBytes "abc\\z".toByteArray.data.toList == none &&
     Util.bytesLexLt [65, 66] [65, 67] == true &&
     Util.bytesLexLt [65, 66] [65, 66] == false &&
     Util.strOfBytes (Util.u64ToDecBytes 0) == "0" &&
     Util.strOfBytes (Util.u64ToDecBytes 123456) == "123456" &&
     Util.strOfBytes (Util.u64ToHex16Bytes 0x0123456789abcdef) == "0123456789abcdef" &&
     Util.strOfBytes (Util.u32ToHex8Bytes 0xdeadbeef) == "deadbeef" &&
     Util.strOfBytes [65, 200, 66] == "A?B" &&
     Util.bytesEq [1, 2, 3] [1, 2, 3] == true &&
     Util.bytesEq [1, 2, 3] [1, 2, 4] == false &&
     Util.u64AddChecked63 5000000000000000000 4223372036854775807 == some 9223372036854775807 &&
     Util.u64AddChecked63 5000000000000000000 5000000000000000000 == none &&
     Util.validChildNameAscii "ok.txt".toByteArray.data.toList == true &&
     Util.validChildNameAscii ".".toByteArray.data.toList == false &&
     Util.validChildNameAscii "..".toByteArray.data.toList == false &&
     Util.validChildNameAscii "secret\r".toByteArray.data.toList == false &&
     Util.validChildNameAscii "café".toByteArray.data.toList == false &&
     Util.validRelPathBytes Util.maxSafeFsPathBytes "a/b/c.txt".toByteArray.data.toList == true &&
     Util.validRelPathBytes Util.maxSafeFsPathBytes "../escape".toByteArray.data.toList == false &&
     Util.validRelPathBytes Util.maxSafeFsPathBytes "/abs".toByteArray.data.toList == false &&
     Util.validRelPathBytes Util.maxSafeFsPathBytes "a//b".toByteArray.data.toList == false)

  -- `IxOS.Shell` hardening regressions (pipe punctuation, extra args, addAlias cap, <2^63)
  let shCtx : Shell.ShellCtx :=
    { fsReqCid := 0, fsRespCid := 1, catReqCid := 2, catRespCid := 3,
      account := 0, sessionRw := true, scope := "" }
  let findCat (nm : String) : Abi.CatalogEntry :=
    (Shell.seedCatalog.find? (fun e => Shell.strEq e.name nm)).getD
      { name := "", tags := "", summary := "", storeFile := "",
        target := Abi.ixReadAddr, capKind := 0, codeId := Abi.codeNotLoaded }
  let pipeReqs (cmd : String) : Option (Bool × Bool × List (String × String × String)) :=
    match Shell.parsePipeCmd shCtx ((Shell.splitTokens cmd.toByteArray.data.toList).drop 1) with
    | .inl (cfg, reqs) => some (cfg.wantRw, cfg.isTee, reqs.map fun (_, r) => (r.name, r.arg, r.arg2))
    | .inr _ => none
  check "Shell.parsePipeCmd preserves parens/commas in linear stages & keeps tee (...)"
    (pipeReqs "pipe ix-echo hello(world) -> ix-print" ==
       some (false, false, [("ix-echo", "hello(world)", ""), ("ix-print", "", "")]) &&
     pipeReqs "pipe ix-cat f -> ix-grepn target() -> ix-print" ==
       some (false, false, [("ix-cat", "f", ""), ("ix-grepn", "target()", ""), ("ix-print", "", "")]) &&
     pipeReqs "pipe ix-echo (abc) -> ix-tr ( [ -> ix-print" ==
       some (false, false, [("ix-echo", "(abc)", ""), ("ix-tr", "(", "["), ("ix-print", "", "")]) &&
     pipeReqs "pipe ix-echo a,b,c -> ix-cut , 2 -> ix-print" ==
       some (false, false, [("ix-echo", "a,b,c", ""), ("ix-cut", ",", "2"), ("ix-print", "", "")]) &&
     pipeReqs "pipe ix-cat f -> tee (ix-cksum, ix-save-to out.txt) --rw" ==
       some (true, true, [("ix-cat", "f", ""), ("ix-tee", "", ""),
                          ("ix-cksum", "", ""), ("ix-save-to", "out.txt", "")]))
  let stage (r : Shell.PipeRole) (nm a1 a2 : String) : Shell.PipeStage :=
    { role := r, arg := a1, arg2 := a2, entry := findCat nm }
  check "Shell.validatePipeStages & parsePipeCmd reject unexpected extra positional args"
    (Shell.validatePipeStages [stage .src "ix-echo" "hello" "world", stage .sinkLinear "ix-print" "" ""] ==
       some (Shell.mStageExtraArg, "ix-echo") &&
     Shell.validatePipeStages [stage .src "ix-cat" "f" "extra", stage .sinkLinear "ix-print" "" ""] ==
       some (Shell.mStageExtraArg, "ix-cat") &&
     Shell.validatePipeStages [stage .src "ix-cat" "f" "", stage .xform "ix-nl" "foo" "", stage .sinkLinear "ix-print" "" ""] ==
       some (Shell.mStageExtraArg, "ix-nl") &&
     (match Shell.parsePipeCmd shCtx ["ix-replace", "a", "b", "c", "->", "ix-print"] with
      | .inr e => e == Shell.mStageTooManyArgs
      | _ => false))
  let name64 := String.ofList (List.replicate 64 'a')
  let name65 := String.ofList (List.replicate 65 'a')
  let full64 := Shell.seedCatalog ++ List.replicate (64 - Shell.seedCatalog.length) (findCat "ix-read")
  let isCatErr (st : Shell.CatalogStep Shell.CatalogState) (want : UInt64) : Bool :=
    match st with | .sendFrozen 1 (.entries code _ []) _ => code == want | _ => false
  check "Shell.catHandleReq addAlias enforces empty, 64B name, and 64-entry table caps"
    (isCatErr (Shell.catHandleReq Shell.seedCatalog (.addAlias "" "ix-read")) Fs.errInval &&
     (match Shell.catHandleReq Shell.seedCatalog (.addAlias name64 "ix-read") with
      | .lookupEntry _ _ => true | _ => false) &&
     isCatErr (Shell.catHandleReq Shell.seedCatalog (.addAlias name65 "ix-read")) Fs.errInval &&
     isCatErr (Shell.catHandleReq full64 (.addAlias "a65" "ix-read")) Fs.errNoMem)
  check "Shell ix-cut summary, overflow-checked parseU64Bytes/parseComputeArgs & parseRunFlagsFor"
    ((findCat "ix-cut").summary == "100% Ix filter: extracts 1-indexed field by 1-byte delim <delim> <N>" &&
     Shell.parseU64Bytes (Shell.bytesOfStr "9223372036854775807") == some 9223372036854775807 &&
     Shell.parseU64Bytes (Shell.bytesOfStr "9223372036854775808") == none &&
     Shell.parseU64Bytes (Shell.bytesOfStr "18446744073709551616") == none &&
     Shell.parseComputeArgs ["9223372036854775808"] == none &&
     Shell.parseComputeArgs ["20"] == some (20, 0, 0) &&
     Shell.parseRunFlagsFor false 0 ["--rw", "10"] == (false, true, ".", ["10"]) &&
     Shell.parseRunFlagsFor true 0 ["--rw", "docs"] == (false, true, "docs", []) &&
     Shell.parseRunFlagsFor true 1 ["--rw", "docs", "f.txt"] == (false, true, "docs", ["f.txt"]) &&
     Shell.parseRunFlagsFor true 1 ["--rw", "f.txt"] == (false, true, ".", ["f.txt"]))

end IxOSTests

def main : IO Unit := do
  IxOSTests.runAll
  IxOSTests.runFsTests
  IxOSTests.Util.PrintTest.runTests
  IxOSTests.Util.NlTest.runTests
  IxOSTests.Util.HeadTest.runTests
  IxOSTests.Util.TailTest.runTests
  IxOSTests.Util.LinesTest.runTests
  IxOSTests.Util.GrepnTest.runTests
  IxOSTests.Util.GrepvTest.runTests
  IxOSTests.Util.LowerTest.runTests
  IxOSTests.Util.ReplaceTest.runTests
  IxOSTests.Util.CutTest.runTests
  IxOSTests.Util.UniqTest.runTests
  IxOSTests.Util.CksumTest.runTests
  IxOSTests.Util.TreeTest.runTests
  IxOSTests.Util.AppendTest.runTests
  IxOSTests.Util.ConcatTest.runTests
  IxOSTests.Util.EchoTest.runTests
  IxOSTests.Util.TouchTest.runTests
  IxOSTests.Util.CpTest.runTests
  IxOSTests.Util.HexdumpTest.runTests
  IxOSTests.Util.MkdirpTest.runTests
  IxOSTests.Util.DuTest.runTests
  IxOSTests.Util.CountTest.runTests
  IxOSTests.Util.RmrTest.runTests
  IxOSTests.Util.CmpTest.runTests
  IxOSTests.Util.DiffTest.runTests
  IxOSTests.Util.FindTest.runTests
  IxOSTests.Util.RgTest.runTests
  IxOSTests.Util.DellinesTest.runTests
  IxOSTests.Util.TrTest.runTests
  IxOSTests.Util.SortTest.runTests
  IxOSTests.Util.BytesTest.runTests

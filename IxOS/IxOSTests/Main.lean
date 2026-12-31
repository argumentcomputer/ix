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
import IxOSTests.AgentTest
import IxOSTests.ResourceCapTest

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
     frozen-arena references without disturbing peer SIPs;
   - Unique network driver (`netHolder`), zero-race NIC DMA slab pinning (`pinSlabForNet` /
     `unpinSlabFromNet`), wire packet codecs & RFC 1071 checksums (`IxOS.NetPacket`),
     capability policy attenuation (`NetPolicy`), RFC 9293 TCP FSM, HTTP/1.1 framing
     (`IxOS.Net`), RFC 1035 DNS wire codec & compression-loop safety (`IxOS.NetDns`),
     IPv6/CIDR6 & UDP-over-IPv6 (`IxOS.NetPacket`), DNS AAAA & RFC 6891 EDNS0 (`IxOS.NetDns`),
     dual-stack capability quotas, idle timeouts & bounded TTL cache (`IxOS.NetResolver`),
     RFC 8439 ChaCha20-Poly1305 AEAD, replay-proof secure channels & authenticated remote
     `.ixsip` admission (`IxOS.NetCrypto`), pure-Ix HTTP/1.1 byte helpers & Net↔Stream bridges
     (`IxOS.Net`, `IxOS.Stream`), Stage-3 virtual NIC, ARP, CIDR router, wire TCP
     handshake & L2 switch isolation (`IxOS.NetStack`), Stage-2C pure-Ix service SIPs
     (`IxOS.NetDnsActor`, `IxOS.NetCryptoActor`, `IxOS.NetVirtActor`) & Shell networking
     (`IxOS.Shell`), and Stage-2D verified BLAKE3, RFC 7748 X25519, FIPS 180-4 SHA-512,
     RFC 8032 Ed25519, Noise_IK/Noise_XX + rekeying, and production Ed25519/STARK admission
     (`IxOS.NetBlake3`, `IxOS.NetAsymCrypto`, `IxOS.NetHandshake`, `IxOS.AdmissionVerify`);
   - Unique GPU driver (`gpuHolder`), zero-DMA-UAF slab pinning (`pinSlabForGpu` /
     `unpinSlabFromGpu`), portable `"IXGP"` v1/v2 compute IR, BabyBear Montgomery & NTT/INTT,
     LDS reduction, 4×4 MatMul & width-8 BabyBear Poseidon2 Merkle kernels (`IxOS.GpuIR`,
     `IxOS.GpuPoseidon2`), multi-vendor SPIR-V/PTX/AMDGCN lowering (`IxOS.GpuSpirv`,
     `IxOS.GpuPtx`, `IxOS.GpuAmd`), hardware command packet codecs (`IxOS.GpuHw`),
     GPU command-queue lifecycle, sub-context attenuation & VRAM quota conservation
     (`IxOS.GpuQueue`, `IxOS.GpuQueueProof`), and pure-Ix GPU client actors (`IxOS.Gpu`).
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

/-- info: 'IxOS.MemPool.Slab.netDma_not_writable' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.MemPool.Slab.netDma_not_writable

/-- info: 'IxOS.pinSlabForNet_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.pinSlabForNet_wellFormed

/-- info: 'IxOS.unpinSlabFromNet_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromNet_wellFormed

/-- info: 'IxOS.reclaimNetDma_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.reclaimNetDma_wellFormed

/-- info: 'IxOS.grantNetDriver_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.grantNetDriver_unique

/-- info: 'IxOS.netDriver_revoked_on_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.netDriver_revoked_on_exit

/-- info: 'IxOS.netDriver_revoked_on_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.netDriver_revoked_on_kill

/-- info: 'IxOS.pinSlabForNet_non_holder_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.pinSlabForNet_non_holder_refused

/-- info: 'IxOS.unpinSlabFromNet_non_holder_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromNet_non_holder_refused

/-- info: 'IxOS.pinSlabForNet_revokes_cpu_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.pinSlabForNet_revokes_cpu_write

/-- info: 'IxOS.unpinSlabFromNet_restores_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromNet_restores_owner

/-- info: 'IxOS.non_holder_no_net_dma_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.non_holder_no_net_dma_ops

/-- info: 'IxOS.NetPacket.Ipv4Addr.ofUInt32_toUInt32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv4Addr.ofUInt32_toUInt32

/-- info: 'IxOS.NetPacket.Ipv4Addr.ofBeBytes_toBeBytes' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv4Addr.ofBeBytes_toBeBytes

/-- info: 'IxOS.NetPacket.Ipv4Addr.isLoopback_iff_u32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv4Addr.isLoopback_iff_u32

/-- info: 'IxOS.NetPacket.Cidr4.contains_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Cidr4.contains_self

/-- info: 'IxOS.NetPacket.Cidr4.loopback_contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Cidr4.loopback_contains_iff

/-- info: 'IxOS.NetPacket.decodeEthHeader_encodeEthHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeEthHeader_encodeEthHeader

/-- info: 'IxOS.NetPacket.onesCompAdd_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.onesCompAdd_comm

/-- info: 'IxOS.NetPacket.onesCompAdd_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.onesCompAdd_assoc

/-- info: 'IxOS.NetPacket.inetChecksum_insert_zero_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.inetChecksum_insert_zero_slot

/-- info: 'IxOS.NetPacket.inetChecksum_append_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.inetChecksum_append_self

/-- info: 'IxOS.NetPacket.inetChecksum_rfc1071_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.inetChecksum_rfc1071_vector

/-- info: 'IxOS.NetPacket.encodeIpv4Header_checksum_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.encodeIpv4Header_checksum_valid

/-- info: 'IxOS.NetPacket.decodeIpv4Header_encodeIpv4Header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeIpv4Header_encodeIpv4Header

/-- info: 'IxOS.NetPacket.decodeIpv4Header_rejects_bad_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeIpv4Header_rejects_bad_version

/-- info: 'IxOS.NetPacket.decodeIpv4Header_rejects_bad_checksum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeIpv4Header_rejects_bad_checksum

/-- info: 'IxOS.NetPacket.decodeUdpHeader_encodeUdpHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeUdpHeader_encodeUdpHeader

/-- info: 'IxOS.NetPacket.decodeUdpPacket_encodeUdpPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeUdpPacket_encodeUdpPacket

/-- info: 'IxOS.NetPacket.udpTransmitChecksum_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.udpTransmitChecksum_valid

/-- info: 'IxOS.NetPacket.TcpFlags.ofUInt8_toUInt8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.TcpFlags.ofUInt8_toUInt8

/-- info: 'IxOS.NetPacket.decodeTcpHeader_encodeTcpHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeTcpHeader_encodeTcpHeader

/-- info: 'IxOS.NetPacket.decodeArp_encodeArp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeArp_encodeArp

/-- info: 'IxOS.NetPacket.decapsulateUdpIpv4_encapsulateUdpIpv4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decapsulateUdpIpv4_encapsulateUdpIpv4

/-- info: 'IxOS.NetPacket.decapsulateUdpIpv4_rejects_non_udp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decapsulateUdpIpv4_rejects_non_udp

/-- info: 'IxOS.Net.NetPolicy.toMask_ofMask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.toMask_ofMask

/-- info: 'IxOS.Net.NetPolicy.canMint_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.canMint_refl

/-- info: 'IxOS.Net.NetPolicy.canMint_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.canMint_trans

/-- info: 'IxOS.Net.NetPolicy.canMint_non_amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.canMint_non_amplification

/-- info: 'IxOS.Net.NetPolicy.loopbackOnly_confines_connect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.loopbackOnly_confines_connect

/-- info: 'IxOS.Net.NetPolicy.loopbackOnly_confines_udpSend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.loopbackOnly_confines_udpSend

/-- info: 'IxOS.Net.NetPolicy.portRange_confines_connect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.portRange_confines_connect

/-- info: 'IxOS.Net.NetPolicy.empty_denies_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.empty_denies_all

/-- info: 'IxOS.Net.NetPolicy.socketQuota_enforced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.socketQuota_enforced

/-- info: 'IxOS.Net.tcpStep_closed_rejects_data' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.tcpStep_closed_rejects_data

/-- info: 'IxOS.Net.tcpStep_send_requires_canSend' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.tcpStep_send_requires_canSend

/-- info: 'IxOS.Net.tcpStep_recv_requires_canRecv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.tcpStep_recv_requires_canRecv

/-- info: 'IxOS.Net.tcpStep_rst_always_closes' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.tcpStep_rst_always_closes

/-- info: 'IxOS.Net.tcp_client_handshake_established' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.tcp_client_handshake_established

/-- info: 'IxOS.Net.tcp_server_handshake_established' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.tcp_server_handshake_established

/-- info: 'IxOS.Net.tcp_active_close_reaches_closed' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.tcp_active_close_reaches_closed

/-- info: 'IxOS.Net.tcp_passive_close_reaches_closed' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.tcp_passive_close_reaches_closed

/-- info: 'IxOS.Net.HttpMethod.ofString_toString' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Net.HttpMethod.ofString_toString

/-- info: 'IxOS.Net.parseHttpRequest_formatHttpRequest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.parseHttpRequest_formatHttpRequest

/-- info: 'IxOS.Net.parseHttpResponse_formatHttpResponse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.parseHttpResponse_formatHttpResponse

/-- info: 'IxOS.Net.parseHttpRequest_rejects_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.parseHttpRequest_rejects_empty

/-- info: 'IxOS.Net.parseHttpRequest_rejects_bad_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.parseHttpRequest_rejects_bad_method

/-- info: 'IxOS.Net.parseHttpRequest_rejects_bare_lf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.parseHttpRequest_rejects_bare_lf

/-- info: 'IxOS.Net.parseHttpRequest_rejects_crlf_in_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.parseHttpRequest_rejects_crlf_in_path

/-- info: 'IxOS.Net.sampleHttpRequest_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.sampleHttpRequest_wellFormed

/-- info: 'IxOS.Net.sampleHttpResponse_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.sampleHttpResponse_wellFormed

/-- info: 'IxOS.Net.runNetActor' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.runNetActor

/-- info: 'IxOS.NetDns.DnsFlags.ofUInt16_toUInt16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.DnsFlags.ofUInt16_toUInt16

/-- info: 'IxOS.NetDns.encodeDnsHeader_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetDns.encodeDnsHeader_length

/-- info: 'IxOS.NetDns.decodeDnsHeader_encodeDnsHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsHeader_encodeDnsHeader

/-- info: 'IxOS.NetDns.decodeDnsHeader_rejects_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsHeader_rejects_short

/-- info: 'IxOS.NetDns.decodeDnsNameAt_encodeDnsName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_encodeDnsName

/-- info: 'IxOS.NetDns.decodeDnsNameAt_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_valid

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_overlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_overlong

/--
info: 'IxOS.NetDns.decodeDnsNameAt_rejects_nonbackward_or_oob_pointer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_nonbackward_or_oob_pointer

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_any_two_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_any_two_cycle

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_self_pointer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_self_pointer

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_mutual_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_mutual_loop

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_label_self_cycle' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_label_self_cycle

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_oob_pointer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_oob_pointer

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_reserved_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_reserved_tag

/-- info: 'IxOS.NetDns.DnsQType.ofUInt16_toUInt16' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.NetDns.DnsQType.ofUInt16_toUInt16

/-- info: 'IxOS.NetDns.decodeDnsMessage_encodeDnsMessage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_encodeDnsMessage

/-- info: 'IxOS.NetDns.decodeDnsMessage_mkStandardQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_mkStandardQuery

/-- info: 'IxOS.NetDns.decodeDnsMessage_mkAResponse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_mkAResponse

/-- info: 'IxOS.NetDns.decodeDnsMessage_rejects_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_rejects_short

/-- info: 'IxOS.NetDns.decodeDnsMessage_rejects_compression_loop' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_rejects_compression_loop

/-- info: 'IxOS.NetDns.decodeDnsMessage_rejects_bad_a_rdlen' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_rejects_bad_a_rdlen

/-- info: 'IxOS.NetDns.decodeDnsMessage_compressed_response_example' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_compressed_response_example

/-- info: 'IxOS.NetDns.decodeDnsMessage_compressed_cname_example' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_compressed_cname_example

/-- info: 'IxOS.NetStack.ArpTable.lookup_upsert_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.ArpTable.lookup_upsert_same

/-- info: 'IxOS.NetStack.ArpTable.lookup_upsert_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.ArpTable.lookup_upsert_other

/-- info: 'IxOS.NetStack.handleArp_request_produces_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.handleArp_request_produces_reply

/-- info: 'IxOS.NetStack.handleArp_reply_resolves_requester' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.handleArp_reply_resolves_requester

/-- info: 'IxOS.NetStack.RouteTable.lookup_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.RouteTable.lookup_mem

/-- info: 'IxOS.NetStack.RouteTable.lookup_longest_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.RouteTable.lookup_longest_prefix

/-- info: 'IxOS.NetStack.RouteTable.lookup_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.RouteTable.lookup_none_iff

/-- info: 'IxOS.NetStack.tcpPseudoChecksum_signTcpHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.tcpPseudoChecksum_signTcpHeader

/-- info: 'IxOS.NetStack.NetNode.txUdp_policy_enforced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.txUdp_policy_enforced

/-- info: 'IxOS.NetStack.NetNode.tcpActiveOpen_policy_enforced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.tcpActiveOpen_policy_enforced

/-- info: 'IxOS.NetStack.NetNode.rxEthFrame_drops_wrong_mac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.rxEthFrame_drops_wrong_mac

/-- info: 'IxOS.NetStack.NetNode.rxEthFrame_drops_bad_ipv4_checksum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.rxEthFrame_drops_bad_ipv4_checksum

/-- info: 'IxOS.NetStack.NetNode.udp_end_to_end_delivery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.udp_end_to_end_delivery

/-- info: 'IxOS.NetStack.NetNode.rxEthFrame_drops_unbound_udp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.rxEthFrame_drops_unbound_udp

/-- info: 'IxOS.NetStack.NetNode.arp_eth_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.arp_eth_roundtrip

/-- info: 'IxOS.NetStack.NetNode.rxEthFrame_drops_bad_tcp_checksum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.rxEthFrame_drops_bad_tcp_checksum

/-- info: 'IxOS.NetStack.NetNode.tcp_rst_closes_connection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.tcp_rst_closes_connection

/-- info: 'IxOS.NetStack.NetNode.tcp_wire_handshake_parametric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.tcp_wire_handshake_parametric

/-- info: 'IxOS.NetStack.NetNode.tcp_wire_handshake_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.tcp_wire_handshake_end_to_end

/-- info: 'IxOS.NetStack.VirtualSwitch.unicast_isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.VirtualSwitch.unicast_isolation

/-- info: 'IxOS.NetStack.VirtualSwitch.unicast_replies_only_from_dst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.VirtualSwitch.unicast_replies_only_from_dst

/-- info: 'IxOS.NetStack.VirtualSwitch.broadcast_excludes_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.VirtualSwitch.broadcast_excludes_source

/-- info: 'IxOS.NetPacket.Ipv6Addr.toBeBytes_length' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv6Addr.toBeBytes_length

/-- info: 'IxOS.NetPacket.Ipv6Addr.ofBeBytes_toBeBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv6Addr.ofBeBytes_toBeBytes

/-- info: 'IxOS.NetPacket.Ipv6Addr.localhost_isLoopback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv6Addr.localhost_isLoopback

/-- info: 'IxOS.NetPacket.Ipv6Addr.localhost_not_ipv4Mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv6Addr.localhost_not_ipv4Mapped

/-- info: 'IxOS.NetPacket.Cidr6.contains_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Cidr6.contains_self

/-- info: 'IxOS.NetPacket.Cidr6.contains_invalid_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Cidr6.contains_invalid_prefix

/-- info: 'IxOS.NetPacket.Cidr6.loopback_contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Cidr6.loopback_contains_iff

/-- info: 'IxOS.NetPacket.Cidr6.ipv4Mapped_contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Cidr6.ipv4Mapped_contains_iff

/-- info: 'IxOS.NetPacket.encodeIpv6Header_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetPacket.encodeIpv6Header_length

/-- info: 'IxOS.NetPacket.decodeIpv6Header_encodeIpv6Header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeIpv6Header_encodeIpv6Header

/-- info: 'IxOS.NetPacket.decodeIpv6Header_rejects_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeIpv6Header_rejects_short

/-- info: 'IxOS.NetPacket.decodeIpv6Header_rejects_bad_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeIpv6Header_rejects_bad_version

/-- info: 'IxOS.NetPacket.udpIpv6TransmitChecksum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.udpIpv6TransmitChecksum_ne_zero

/-- info: 'IxOS.NetPacket.udpIpv6TransmitChecksum_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.udpIpv6TransmitChecksum_valid

/-- info: 'IxOS.NetPacket.decapsulateUdpIpv6_encapsulateUdpIpv6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decapsulateUdpIpv6_encapsulateUdpIpv6

/-- info: 'IxOS.NetPacket.decapsulateUdpIpv6_rejects_zero_checksum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decapsulateUdpIpv6_rejects_zero_checksum

/-- info: 'IxOS.NetDns.decodeDnsMessage_mkAaaaResponse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_mkAaaaResponse

/-- info: 'IxOS.NetDns.decodeDnsMessage_rejects_bad_aaaa_rdlen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_rejects_bad_aaaa_rdlen

/-- info: 'IxOS.NetDns.Edns0Opt.ofRR_toRR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.Edns0Opt.ofRR_toRR

/--
info: 'IxOS.NetDns.decodeDnsMessageWithEdns0_encodeDnsMessageWithEdns0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessageWithEdns0_encodeDnsMessageWithEdns0

/-- info: 'IxOS.NetResolver.DualStackPolicy.toMask_ofMask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DualStackPolicy.toMask_ofMask

/-- info: 'IxOS.NetResolver.DualStackPolicy.canMint_refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetResolver.DualStackPolicy.canMint_refl

/-- info: 'IxOS.NetResolver.DualStackPolicy.canMint_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DualStackPolicy.canMint_trans

/-- info: 'IxOS.NetResolver.DualStackPolicy.canMint_non_amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DualStackPolicy.canMint_non_amplification

/--
info: 'IxOS.NetResolver.DualStackPolicy.canMint_quota_non_amplification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetResolver.DualStackPolicy.canMint_quota_non_amplification

/--
info: 'IxOS.NetResolver.DualStackPolicy.ipv6Loopback_confines_connect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetResolver.DualStackPolicy.ipv6Loopback_confines_connect

/-- info: 'IxOS.NetResolver.DualStackPolicy.ipv6Disabled_denies_all_v6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DualStackPolicy.ipv6Disabled_denies_all_v6

/--
info: 'IxOS.NetResolver.DualStackPolicy.ipv4Mapped_blocked_when_loopbackOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetResolver.DualStackPolicy.ipv4Mapped_blocked_when_loopbackOnly

/-- info: 'IxOS.NetResolver.tryConsumeQuota_respects_budget' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetResolver.tryConsumeQuota_respects_budget

/-- info: 'IxOS.NetResolver.isSocketIdleExpired_monotonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.isSocketIdleExpired_monotonic

/-- info: 'IxOS.NetResolver.DnsCache.lookupAt_returns_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DnsCache.lookupAt_returns_fresh

/-- info: 'IxOS.NetResolver.DnsCache.lookupAt_never_returns_expired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DnsCache.lookupAt_never_returns_expired

/-- info: 'IxOS.NetResolver.DnsCache.insertAt_hits_when_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DnsCache.insertAt_hits_when_fresh

/-- info: 'IxOS.NetResolver.DnsCache.insertAt_misses_after_ttl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DnsCache.insertAt_misses_after_ttl

/-- info: 'IxOS.NetResolver.DnsCache.insertAt_size_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DnsCache.insertAt_size_bounded

/-- info: 'IxOS.NetResolver.DnsCache.evictExpired_all_fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetResolver.DnsCache.evictExpired_all_fresh

/-- info: 'IxOS.NetResolver.DnsCache.evictExpired_preserves_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.DnsCache.evictExpired_preserves_lookup

/-- info: 'IxOS.NetResolver.decodeAndCacheA_rejects_compression_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetResolver.decodeAndCacheA_rejects_compression_loop

/-- info: 'IxOS.NetCrypto.chacha20Block_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.chacha20Block_length

/-- info: 'IxOS.NetCrypto.chacha20Xor_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.chacha20Xor_length

/-- info: 'IxOS.NetCrypto.chacha20Xor_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.chacha20Xor_involutive

/-- info: 'IxOS.NetCrypto.chacha20Block_rfc8439_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.chacha20Block_rfc8439_vector

/-- info: 'IxOS.NetCrypto.poly1305Mac_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.poly1305Mac_length

/-- info: 'IxOS.NetCrypto.ctEqBytes_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.ctEqBytes_eq_iff

/-- info: 'IxOS.NetCrypto.poly1305Mac_rfc8439_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.poly1305Mac_rfc8439_vector

/-- info: 'IxOS.NetCrypto.aeadSeal_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.aeadSeal_length

/-- info: 'IxOS.NetCrypto.aeadOpen_aeadSeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.aeadOpen_aeadSeal

/-- info: 'IxOS.NetCrypto.aeadOpen_rejects_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.aeadOpen_rejects_short

/-- info: 'IxOS.NetCrypto.aeadOpen_rejects_corrupted_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.aeadOpen_rejects_corrupted_tag

/-- info: 'IxOS.NetCrypto.aeadOpen_rejects_flipped_tag_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.aeadOpen_rejects_flipped_tag_byte

/-- info: 'IxOS.NetCrypto.aead_rfc8439_sunscreen_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.aead_rfc8439_sunscreen_vector

/-- info: 'IxOS.NetCrypto.encodeNonce96_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.encodeNonce96_inj

/-- info: 'IxOS.NetCrypto.secureChannel_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.secureChannel_roundtrip

/-- info: 'IxOS.NetCrypto.secureChannel_rejects_unestablished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.secureChannel_rejects_unestablished

/-- info: 'IxOS.NetCrypto.secureChannel_nonce_strictly_increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.secureChannel_nonce_strictly_increasing

/-- info: 'IxOS.NetCrypto.secureChannel_rejects_nonce_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.secureChannel_rejects_nonce_exhausted

/-- info: 'IxOS.NetCrypto.secureChannel_rejects_replay_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.secureChannel_rejects_replay_concrete

/-- info: 'IxOS.NetCrypto.admitRemoteModule_rejects_tampered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.admitRemoteModule_rejects_tampered

/-- info: 'IxOS.NetCrypto.admitRemoteModule_rejects_hash_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.admitRemoteModule_rejects_hash_mismatch

/-- info: 'IxOS.NetCrypto.admitRemoteModule_prod_rejects_unsigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.admitRemoteModule_prod_rejects_unsigned

/-- info: 'IxOS.NetCrypto.admitRemoteModule_stark_admits_and_caches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.admitRemoteModule_stark_admits_and_caches

/-- info: 'IxOS.NetCrypto.admitRemoteModule_cache_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCrypto.admitRemoteModule_cache_reuse

/-- info: 'IxOS.Net.runNetActor_recvAll_eagain_yields' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.runNetActor_recvAll_eagain_yields

/-- info: 'IxOS.Net.runNetActor_recvAll_eof_delivers' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.Net.runNetActor_recvAll_eof_delivers

/-- info: 'IxOS.Net.isHttp200OkBytes_buildHttpOkBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.isHttp200OkBytes_buildHttpOkBytes

/-- info: 'IxOS.Stream.runNetTcpSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.runNetTcpSource

/-- info: 'IxOS.Stream.runNetTcpSink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.runNetTcpSink

/-- info: 'IxOS.Stream.runNetTcpSource_eof_closes_and_emits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.runNetTcpSource_eof_closes_and_emits

/-- info: 'IxOS.Stream.runNetTcpSink_chunk_sends_over_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.runNetTcpSink_chunk_sends_over_net

/-- info: 'IxOS.NetBlake3.cvToBytes_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetBlake3.cvToBytes_length

/-- info: 'IxOS.NetBlake3.blake3HashList_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3HashList_length

/-- info: 'IxOS.NetBlake3.blake3Hash_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3Hash_size

/-- info: 'IxOS.NetBlake3.blake3HashBytes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3HashBytes_size

/-- info: 'IxOS.NetBlake3.blake3KeyedHash_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3KeyedHash_length

/-- info: 'IxOS.NetBlake3.blake3KeyedHashBytes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3KeyedHashBytes_size

/-- info: 'IxOS.NetBlake3.blake3DeriveKey_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3DeriveKey_length

/-- info: 'IxOS.NetBlake3.blake3DeriveKeyBytes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3DeriveKeyBytes_size

/-- info: 'IxOS.NetBlake3.blake3BytesEq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3BytesEq_iff

/-- info: 'IxOS.NetBlake3.cvOfBytes_cvToBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.cvOfBytes_cvToBytes

/-- info: 'IxOS.NetBlake3.blake3DigestOfList_eq_digestOfBytes32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3DigestOfList_eq_digestOfBytes32

/-- info: 'IxOS.NetBlake3.blake3HashList_empty_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3HashList_empty_vector

/-- info: 'IxOS.NetBlake3.blake3HashList_abc_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3HashList_abc_vector

/-- info: 'IxOS.NetBlake3.blake3HashList_65bytes_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3HashList_65bytes_vector

/-- info: 'IxOS.NetBlake3.blake3HashList_1025bytes_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3HashList_1025bytes_vector

/-- info: 'IxOS.NetBlake3.blake3HashList_1025bytes_official_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3HashList_1025bytes_official_vector

/-- info: 'IxOS.NetBlake3.blake3HashList_2049bytes_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3HashList_2049bytes_vector

/-- info: 'IxOS.NetBlake3.blake3KeyedHash_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3KeyedHash_vector

/-- info: 'IxOS.NetBlake3.blake3DeriveKey_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3DeriveKey_vector

/-- info: 'IxOS.NetBlake3.blake3DeriveKey_domain_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3DeriveKey_domain_separation

/-- info: 'IxOS.NetBlake3.blake3DigestOfList_empty_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3DigestOfList_empty_vector

/-- info: 'IxOS.NetBlake3.blake3DigestOfBytes_empty_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetBlake3.blake3DigestOfBytes_empty_vector

/-- info: 'IxOS.NetAsymCrypto.natToBytesLe_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.natToBytesLe_length

/-- info: 'IxOS.NetAsymCrypto.natToBytesLe32_length' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.natToBytesLe32_length

/-- info: 'IxOS.NetAsymCrypto.clampScalar25519_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.clampScalar25519_length

/-- info: 'IxOS.NetAsymCrypto.x25519_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.x25519_length

/-- info: 'IxOS.NetAsymCrypto.x25519Base_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.x25519Base_length

/-- info: 'IxOS.NetAsymCrypto.isAllZero32_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.isAllZero32_iff

/-- info: 'IxOS.NetAsymCrypto.x25519Checked_rejects_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.x25519Checked_rejects_short

/-- info: 'IxOS.NetAsymCrypto.x25519Checked_some_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.x25519Checked_some_props

/-- info: 'IxOS.NetAsymCrypto.x25519Checked_rejects_zero_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.x25519Checked_rejects_zero_point

/-- info: 'IxOS.NetAsymCrypto.x25519_rfc7748_vector1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.x25519_rfc7748_vector1

/-- info: 'IxOS.NetAsymCrypto.x25519_rfc7748_vector2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.x25519_rfc7748_vector2

/-- info: 'IxOS.NetAsymCrypto.x25519_rfc7748_dh_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.x25519_rfc7748_dh_agreement

/-- info: 'IxOS.NetAsymCrypto.sha512_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.sha512_length

/-- info: 'IxOS.NetAsymCrypto.sha512_empty_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.sha512_empty_vector

/-- info: 'IxOS.NetAsymCrypto.sha512_abc_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.sha512_abc_vector

/-- info: 'IxOS.NetAsymCrypto.ed25519_constants_valid' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519_constants_valid

/-- info: 'IxOS.NetAsymCrypto.edEncodePoint_length' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.edEncodePoint_length

/-- info: 'IxOS.NetAsymCrypto.Sha512State.toNatLe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.Sha512State.toNatLe_eq

/-- info: 'IxOS.NetAsymCrypto.ed25519PublicKey_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519PublicKey_length

/-- info: 'IxOS.NetAsymCrypto.ed25519Sign_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519Sign_length

/-- info: 'IxOS.NetAsymCrypto.edDecodePoint_rejects_bad_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.edDecodePoint_rejects_bad_len

/-- info: 'IxOS.NetAsymCrypto.edDecodePoint_rejects_noncanonical_y' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.edDecodePoint_rejects_noncanonical_y

/-- info: 'IxOS.NetAsymCrypto.edDecodePoint_rejects_noncanonical_concrete' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.edDecodePoint_rejects_noncanonical_concrete

/-- info: 'IxOS.NetAsymCrypto.edDecodePoint_basepoint_roundtrip' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.edDecodePoint_basepoint_roundtrip

/-- info: 'IxOS.NetAsymCrypto.ed25519Verify_rejects_short_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519Verify_rejects_short_sig

/-- info: 'IxOS.NetAsymCrypto.ed25519Verify_rejects_bad_pub_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519Verify_rejects_bad_pub_len

/-- info: 'IxOS.NetAsymCrypto.ed25519Verify_rejects_noncanonical_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519Verify_rejects_noncanonical_s

/-- info: 'IxOS.NetAsymCrypto.ed25519_rfc8032_vector1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519_rfc8032_vector1

/-- info: 'IxOS.NetAsymCrypto.ed25519_rfc8032_vector2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519_rfc8032_vector2

/-- info: 'IxOS.NetAsymCrypto.ed25519_rejects_tampered_msg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519_rejects_tampered_msg

/-- info: 'IxOS.NetAsymCrypto.ed25519_rejects_tampered_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519_rejects_tampered_sig

/-- info: 'IxOS.NetAsymCrypto.ed25519_rejects_wrong_pubkey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetAsymCrypto.ed25519_rejects_wrong_pubkey

/-- info: 'IxOS.NetHandshake.noiseHkdf2_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseHkdf2_lengths

/-- info: 'IxOS.NetHandshake.noiseSym_init_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseSym_init_lengths

/-- info: 'IxOS.NetHandshake.noiseSym_mixHash_h_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseSym_mixHash_h_length

/-- info: 'IxOS.NetHandshake.noiseSym_mixKey_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseSym_mixKey_props

/-- info: 'IxOS.NetHandshake.noiseSym_encryptAndHash_length_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseSym_encryptAndHash_length_keyed

/-- info: 'IxOS.NetHandshake.noiseSym_encrypt_decrypt_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseSym_encrypt_decrypt_roundtrip

/-- info: 'IxOS.NetHandshake.noiseSym_encryptAndHash_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseSym_encryptAndHash_k

/-- info: 'IxOS.NetHandshake.noiseSym_decrypt_rejects_tamper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseSym_decrypt_rejects_tamper

/-- info: 'IxOS.NetHandshake.noiseSym_split_paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseSym_split_paired

/-- info: 'IxOS.NetHandshake.PeerIdentityCert.encode_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetHandshake.PeerIdentityCert.encode_length

/-- info: 'IxOS.NetHandshake.PeerIdentityCert.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.PeerIdentityCert.decode_encode

/-- info: 'IxOS.NetHandshake.PeerIdentityCert.decode_rejects_bad_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.PeerIdentityCert.decode_rejects_bad_len

/-- info: 'IxOS.NetHandshake.bytesInList_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.bytesInList_iff

/-- info: 'IxOS.NetHandshake.peerPin_checkPeerCert_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.peerPin_checkPeerCert_iff

/-- info: 'IxOS.NetHandshake.peerPin_rejects_unpinned_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.peerPin_rejects_unpinned_static

/-- info: 'IxOS.NetHandshake.peerPin_rejects_unpinned_ed25519' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.peerPin_rejects_unpinned_ed25519

/-- info: 'IxOS.NetHandshake.peerPin_rejects_bad_ed25519_sig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.peerPin_rejects_bad_ed25519_sig

/-- info: 'IxOS.NetHandshake.rekeyKey_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.rekeyKey_length

/-- info: 'IxOS.NetHandshake.rekey_rejects_unestablished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.rekey_rejects_unestablished

/-- info: 'IxOS.NetHandshake.rekeyBoth_eq_tx_then_rx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.rekeyBoth_eq_tx_then_rx

/-- info: 'IxOS.NetHandshake.rekeyBoth_preserves_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.rekeyBoth_preserves_pairing

/-- info: 'IxOS.NetHandshake.rekeyBoth_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.rekeyBoth_roundtrip

/-- info: 'IxOS.NetHandshake.rekeyKey_rejects_old_key_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.rekeyKey_rejects_old_key_frame

/-- info: 'IxOS.NetHandshake.noiseIK_bilateral_symbolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_bilateral_symbolic

/--
info: 'IxOS.NetHandshake.noiseIK_rejects_unpinned_initiator_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_rejects_unpinned_initiator_universal

/-- info: 'IxOS.NetHandshake.noiseXX_bilateral_symbolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseXX_bilateral_symbolic

/-- info: 'IxOS.NetHandshake.noiseXX_rejects_bad_resp_cert_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseXX_rejects_bad_resp_cert_universal

/-- info: 'IxOS.NetHandshake.noiseIK_bilateral_handshake_and_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_bilateral_handshake_and_transport

/-- info: 'IxOS.NetHandshake.noiseIK_rejects_mitm_tampered_msg1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_rejects_mitm_tampered_msg1

/-- info: 'IxOS.NetHandshake.noiseIK_rejects_unpinned_initiator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_rejects_unpinned_initiator

/-- info: 'IxOS.NetHandshake.noiseIK_rejects_wrong_responder_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_rejects_wrong_responder_key

/--
info: 'IxOS.NetHandshake.noiseXX_bilateral_handshake_with_ed25519_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseXX_bilateral_handshake_with_ed25519_pin

/-- info: 'IxOS.NetHandshake.noiseXX_rejects_forged_ed25519_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseXX_rejects_forged_ed25519_cert

/--
info: 'IxOS.NetHandshake.noiseIK_compose_admitRemoteModule_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_compose_admitRemoteModule_universal

/-- info: 'IxOS.NetHandshake.noiseIK_compose_admitRemoteModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_compose_admitRemoteModule

/-- info: 'IxOS.NetHandshake.noiseIK_rekey_compose_admitRemoteModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_rekey_compose_admitRemoteModule

/-- info: 'IxOS.NetHandshake.noiseIK_compose_admitRemoteModule_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetHandshake.noiseIK_compose_admitRemoteModule_witness

/-- info: 'IxOS.AdmissionVerify.digestToBytesLe32_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.AdmissionVerify.digestToBytesLe32_length

/-- info: 'IxOS.AdmissionVerify.digestOfBytes32_digestToBytesLe32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AdmissionVerify.digestOfBytes32_digestToBytesLe32

/-- info: 'IxOS.AdmissionVerify.digestToBytesLe32_blake3DigestOfList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AdmissionVerify.digestToBytesLe32_blake3DigestOfList

/--
info: 'IxOS.AdmissionVerify.verifyRecheckEd25519_rejects_unbound_claim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.AdmissionVerify.verifyRecheckEd25519_rejects_unbound_claim

/--
info: 'IxOS.AdmissionVerify.verifyRecheckEd25519_rejects_short_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.AdmissionVerify.verifyRecheckEd25519_rejects_short_cert

/--
info: 'IxOS.AdmissionVerify.verifyRecheckEd25519_rejects_noncanonical_sig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.AdmissionVerify.verifyRecheckEd25519_rejects_noncanonical_sig

/--
info: 'IxOS.AdmissionVerify.verifyStarkClaimBinding_rejects_wrong_vk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.AdmissionVerify.verifyStarkClaimBinding_rejects_wrong_vk

/--
info: 'IxOS.AdmissionVerify.verifyStarkClaimBinding_rejects_unbound_claim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.AdmissionVerify.verifyStarkClaimBinding_rejects_unbound_claim

/-- info: 'IxOS.AdmissionVerify.admitImage_recheckEd25519_prod_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.AdmissionVerify.admitImage_recheckEd25519_prod_vector

/-- info: 'IxOS.NetDnsActor.runPureDnsResolverActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.runPureDnsResolverActor

/-- info: 'IxOS.NetDnsActor.decodeDnsRespWire_rejects_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.decodeDnsRespWire_rejects_short

/--
info: 'IxOS.NetDnsActor.decodeDnsRespWire_rejects_self_pointer_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetDnsActor.decodeDnsRespWire_rejects_self_pointer_loop

/--
info: 'IxOS.NetDnsActor.decodeDnsRespWire_rejects_mutual_pointer_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetDnsActor.decodeDnsRespWire_rejects_mutual_pointer_loop

/-- info: 'IxOS.NetDnsActor.decodeDnsRespWire_rejects_reserved_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.decodeDnsRespWire_rejects_reserved_tag

/-- info: 'IxOS.NetDnsActor.decodeDnsRespWire_roundtrip_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.decodeDnsRespWire_roundtrip_a

/-- info: 'IxOS.NetDnsActor.decodeDnsRespWire_roundtrip_aaaa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.decodeDnsRespWire_roundtrip_aaaa

/-- info: 'IxOS.NetDnsActor.decodeDnsRespWire_nxdomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.decodeDnsRespWire_nxdomain

/-- info: 'IxOS.NetDnsActor.encodeDnsQueryWire_sound_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.encodeDnsQueryWire_sound_examples

/-- info: 'IxOS.NetDnsActor.ixDnsCache_lookup_after_insert_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.ixDnsCache_lookup_after_insert_fresh

/-- info: 'IxOS.NetDnsActor.ixDnsCache_lookup_after_expiry_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.ixDnsCache_lookup_after_expiry_misses

/-- info: 'IxOS.NetDnsActor.ixDnsCache_flush_empties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.ixDnsCache_flush_empties

/-- info: 'IxOS.NetDnsActor.ixDnsCache_size_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.ixDnsCache_size_bounded

/-- info: 'IxOS.NetDnsActor.runPureDnsResolverActor_cache_hit_no_udp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDnsActor.runPureDnsResolverActor_cache_hit_no_udp

/--
info: 'IxOS.NetDnsActor.runPureDnsResolverActor_quit_logs_and_exits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetDnsActor.runPureDnsResolverActor_quit_logs_and_exits

/-- info: 'IxOS.NetCryptoActor.runPureCryptoProxyActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.runPureCryptoProxyActor

/-- info: 'IxOS.NetCryptoActor.chacha20BlockFast_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.chacha20BlockFast_length

/-- info: 'IxOS.NetCryptoActor.poly1305Finish_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.poly1305Finish_length

/-- info: 'IxOS.NetCryptoActor.poly1305MacFast_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.poly1305MacFast_length

/-- info: 'IxOS.NetCryptoActor.aeadComputeTagFast_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.aeadComputeTagFast_length

/-- info: 'IxOS.NetCryptoActor.chacha20XorFast_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.chacha20XorFast_length

/-- info: 'IxOS.NetCryptoActor.chacha20XorFast_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.chacha20XorFast_involutive

/-- info: 'IxOS.NetCryptoActor.aeadOpenFast_aeadSealFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.aeadOpenFast_aeadSealFast

/-- info: 'IxOS.NetCryptoActor.chacha20BlockFast_rfc8439_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.chacha20BlockFast_rfc8439_vector

/-- info: 'IxOS.NetCryptoActor.poly1305MacFast_rfc8439_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.poly1305MacFast_rfc8439_vector

/-- info: 'IxOS.NetCryptoActor.aeadFast_rfc8439_sunscreen_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.aeadFast_rfc8439_sunscreen_vector

/-- info: 'IxOS.NetCryptoActor.aeadFast_rejects_tampered_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.aeadFast_rejects_tampered_tag

/-- info: 'IxOS.NetCryptoActor.aeadFast_rejects_wrong_nonce_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.aeadFast_rejects_wrong_nonce_replay

/-- info: 'IxOS.NetCryptoActor.cryptoSession_monotonic_nonce_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.cryptoSession_monotonic_nonce_step

/-- info: 'IxOS.NetCryptoActor.cryptoFetch_rejects_hash_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.cryptoFetch_rejects_hash_mismatch

/--
info: 'IxOS.NetCryptoActor.runPureCryptoProxyActor_quit_logs_and_exits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetCryptoActor.runPureCryptoProxyActor_quit_logs_and_exits

/-- info: 'IxOS.NetVirtActor.runPureVirtNetActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.runPureVirtNetActor

/-- info: 'IxOS.NetVirtActor.virtCapAllowsAddr4_blocks_external' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtCapAllowsAddr4_blocks_external

/-- info: 'IxOS.NetVirtActor.virtCapAllowsAddr4_blocks_8_8_8_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtCapAllowsAddr4_blocks_8_8_8_8

/-- info: 'IxOS.NetVirtActor.virtCapAllowsAddr6_blocks_ipv4_mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtCapAllowsAddr6_blocks_ipv4_mapped

/--
info: 'IxOS.NetVirtActor.virtCapAllowsAddr6_blocks_ipv4_mapped_8_8_8_8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtCapAllowsAddr6_blocks_ipv4_mapped_8_8_8_8

/-- info: 'IxOS.NetVirtActor.virtCapAllowsAddr6_allows_loopback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtCapAllowsAddr6_allows_loopback

/-- info: 'IxOS.NetVirtActor.virtMintNonAmplifying_rejects_escalation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtMintNonAmplifying_rejects_escalation

/-- info: 'IxOS.NetVirtActor.virtStepReq_mintCap_rejects_escalation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtStepReq_mintCap_rejects_escalation

/-- info: 'IxOS.NetVirtActor.virtUdp_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtUdp_roundtrip

/-- info: 'IxOS.NetVirtActor.virtTcp_connect_accept_send_recv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtTcp_connect_accept_send_recv

/-- info: 'IxOS.NetVirtActor.virtClose_cleans_owner_sockets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtClose_cleans_owner_sockets

/-- info: 'IxOS.Shell.runShellActor_boot_ext_no_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.runShellActor_boot_ext_no_net

/-- info: 'IxOS.Shell.runShellActor_boot_ext_with_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.runShellActor_boot_ext_with_net

/-- info: 'IxOS.Shell.streamB3Feed_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.streamB3Feed_append

/-- info: 'IxOS.Shell.streamB3_empty_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.streamB3_empty_digest

/-- info: 'IxOS.Shell.streamB3_abc_chunked_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.streamB3_abc_chunked_digest

/-- info: 'IxOS.Shell.streamB3_1025_chunked_official_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.streamB3_1025_chunked_official_vector

/-- info: 'IxOS.Shell.shellEncodeDnsQueryA_matches_netDnsActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.shellEncodeDnsQueryA_matches_netDnsActor

/-- info: 'IxOS.Shell.shellDecodeDnsRespA_matches_netDnsActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.shellDecodeDnsRespA_matches_netDnsActor

/-- info: 'IxOS.NativeMonitor.admitImageFastConst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NativeMonitor.admitImageFastConst_eq

/-- info: 'IxOS.MemPool.Slab.gpuDma_not_writable' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxOS.MemPool.Slab.gpuDma_not_writable

/-- info: 'IxOS.pinSlabForGpu_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.pinSlabForGpu_wellFormed

/-- info: 'IxOS.unpinSlabFromGpu_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromGpu_wellFormed

/-- info: 'IxOS.reclaimAllGpuDma_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.reclaimAllGpuDma_wellFormed

/-- info: 'IxOS.grantGpuDevice_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.grantGpuDevice_unique

/-- info: 'IxOS.gpuDevice_revoked_on_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.gpuDevice_revoked_on_exit

/-- info: 'IxOS.gpuDevice_revoked_on_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.gpuDevice_revoked_on_kill

/-- info: 'IxOS.gpuDma_not_cpu_writable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.gpuDma_not_cpu_writable

/-- info: 'IxOS.killSip_no_dma_uaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.killSip_no_dma_uaf

/-- info: 'IxOS.unpinSlabFromGpu_reclaims_dead_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromGpu_reclaims_dead_owner

/-- info: 'IxOS.gpuHolder_exit_reclaims_all_dma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.gpuHolder_exit_reclaims_all_dma

/-- info: 'IxOS.GpuIR.encodeKernel_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.encodeKernel_size

/-- info: 'IxOS.GpuIR.decodeKernel_encodeKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.decodeKernel_encodeKernel

/-- info: 'IxOS.GpuIR.validateKernel_ro_immutable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.validateKernel_ro_immutable

/-- info: 'IxOS.GpuIR.execGrid_preserves_buf_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.execGrid_preserves_buf_count

/-- info: 'IxOS.GpuIR.execGrid_preserves_buf_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.execGrid_preserves_buf_lengths

/-- info: 'IxOS.GpuSpirv.emitSpirvWords_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuSpirv.emitSpirvWords_header

/-- info: 'IxOS.GpuSpirv.emitSpirvBytes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuSpirv.emitSpirvBytes_size

/-- info: 'IxOS.GpuPtx.emitPtx_starts_with_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPtx.emitPtx_starts_with_version

/-- info: 'IxOS.GpuAmd.encodeAqlPacket_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.GpuAmd.encodeAqlPacket_size

/-- info: 'IxOS.GpuAmd.decodeAqlPacket_encodeAqlPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuAmd.decodeAqlPacket_encodeAqlPacket

/-- info: 'IxOS.GpuAmd.emitAmdgcnIr_has_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuAmd.emitAmdgcnIr_has_triple

/-- info: 'IxOS.Gpu.vecAddBytecode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.vecAddBytecode_eq

/-- info: 'IxOS.Gpu.saxpyBytecode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.saxpyBytecode_eq

/-- info: 'IxOS.Gpu.babyBearAddBytecode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.babyBearAddBytecode_eq

/-- info: 'IxOS.Gpu.badRoWriteBytecode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.badRoWriteBytecode_eq

/-- info: 'IxOS.Gpu.babyBearMontMulBytecode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.babyBearMontMulBytecode_eq

/-- info: 'IxOS.Gpu.babyBearNttButterflyBytecode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.babyBearNttButterflyBytecode_eq

/-- info: 'IxOS.Gpu.decodeU32LeList_encodeU32LeList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.decodeU32LeList_encodeU32LeList

/-- info: 'IxOS.Gpu.decodeU32Chunks_splitU32Chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.decodeU32Chunks_splitU32Chunks

/-- info: 'IxOS.Gpu.runGpuActor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.runGpuActor

/-- info: 'IxOS.GpuQueue.init_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.init_wellFormed

/-- info: 'IxOS.GpuQueue.step_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.step_preserves_wellFormed

/-- info: 'IxOS.GpuQueue.cross_ctx_buf_isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.cross_ctx_buf_isolation

/-- info: 'IxOS.GpuQueue.inflight_buf_free_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.inflight_buf_free_rejected

/-- info: 'IxOS.GpuQueue.subctx_monotonic_attenuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.subctx_monotonic_attenuation

/-- info: 'IxOS.GpuQueue.timeline_fence_monotonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.timeline_fence_monotonic

/-- info: 'IxOS.GpuQueue.revokeCtx_reclaims_unpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.revokeCtx_reclaims_unpinned

/-- info: 'IxOS.GpuQueue.retireFence_reclaims_revoked_unpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.retireFence_reclaims_revoked_unpinned

/-- info: 'IxOS.GpuQueue.concrete_lifecycle_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.concrete_lifecycle_witness

/-- info: 'IxOS.GpuHw.unpackPm4Header_packPm4Header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.unpackPm4Header_packPm4Header

/-- info: 'IxOS.GpuHw.emitPm4DispatchDirect_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.emitPm4DispatchDirect_length

/-- info: 'IxOS.GpuHw.emitPm4ReleaseMem_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.emitPm4ReleaseMem_length

/-- info: 'IxOS.GpuHw.unpackNvMethodHdr_packNvMethodHdr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.unpackNvMethodHdr_packNvMethodHdr

/-- info: 'IxOS.GpuHw.unpackNvGpfifoEntry_packNvGpfifoEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.unpackNvGpfifoEntry_packNvGpfifoEntry

/-- info: 'IxOS.GpuHw.emitNvComputeQmdLaunch_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.emitNvComputeQmdLaunch_length

/-- info: 'IxOS.GpuHw.encodeVirtioCtrlHdr_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.GpuHw.encodeVirtioCtrlHdr_size

/-- info: 'IxOS.GpuHw.decodeVirtioCtrlHdr_encodeVirtioCtrlHdr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.decodeVirtioCtrlHdr_encodeVirtioCtrlHdr

/-- info: 'IxOS.GpuHw.encodeVirtioSubmit3dHdr_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.GpuHw.encodeVirtioSubmit3dHdr_size

/-- info: 'IxOS.GpuHw.decodeVirtioSubmit3dHdr_encodeVirtioSubmit3dHdr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.decodeVirtioSubmit3dHdr_encodeVirtioSubmit3dHdr

/-- info: 'IxOS.GpuIR.babyBear_mont_params_ok' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBear_mont_params_ok

/-- info: 'IxOS.GpuIR.bbMontMul_lt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.bbMontMul_lt_prime

/-- info: 'IxOS.GpuIR.bbMontMul_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.bbMontMul_correct

/-- info: 'IxOS.GpuIR.babyBearMontMulKernel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearMontMulKernel_valid

/-- info: 'IxOS.GpuIR.babyBearMontMulKernel_lane_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearMontMulKernel_lane_eq

/-- info: 'IxOS.GpuIR.babyBearNttButterflyKernel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearNttButterflyKernel_valid

/-- info: 'IxOS.GpuIR.babyBearNttButterflyKernel_lane_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearNttButterflyKernel_lane_eq

/-- info: 'IxOS.GpuIR.babyBearOmega16_spec' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearOmega16_spec

/-- info: 'IxOS.GpuIR.babyBearNtt16_roundtrip_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearNtt16_roundtrip_witness

/-- info: 'IxOS.GpuIR.encodeKernel_size_v1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.encodeKernel_size_v1

/-- info: 'IxOS.GpuIR.validateLoops_unrollOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.validateLoops_unrollOps

/-- info: 'IxOS.GpuIR.reduceSumKernel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.reduceSumKernel_valid

/-- info: 'IxOS.GpuIR.reduceSumKernel_workgroup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.reduceSumKernel_workgroup_eq

/-- info: 'IxOS.GpuIR.reduceSumKernel_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.reduceSumKernel_witness

/-- info: 'IxOS.GpuIR.matMulKernel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.matMulKernel_valid

/-- info: 'IxOS.GpuIR.matMulKernel_exec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.matMulKernel_exec_eq

/-- info: 'IxOS.GpuIR.matMulKernel_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.matMulKernel_witness

/-- info: 'IxOS.GpuIR.badUnbalancedLoopKernel_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.badUnbalancedLoopKernel_invalid

/-- info: 'IxOS.GpuIR.badLdsWithoutAllocKernel_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.badLdsWithoutAllocKernel_invalid

/-- info: 'IxOS.GpuPoseidon2.babyBear_sbox7_coprime' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.babyBear_sbox7_coprime

/-- info: 'IxOS.GpuPoseidon2.bbSbox7Mont_lt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.bbSbox7Mont_lt_prime

/-- info: 'IxOS.GpuPoseidon2.bbSbox7Mont_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.bbSbox7Mont_correct

/-- info: 'IxOS.GpuPoseidon2.mdsExternal8_lt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.mdsExternal8_lt_prime

/-- info: 'IxOS.GpuPoseidon2.mdsInternal8_lt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.mdsInternal8_lt_prime

/-- info: 'IxOS.GpuPoseidon2.mdsInternal8_det_nonzero' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.mdsInternal8_det_nonzero

/-- info: 'IxOS.GpuPoseidon2.poseidon2Perm8Mont_lt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2Perm8Mont_lt_prime

/-- info: 'IxOS.GpuPoseidon2.poseidon2Perm8_lt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2Perm8_lt_prime

/-- info: 'IxOS.GpuPoseidon2.poseidon2_round_consts_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2_round_consts_len

/-- info: 'IxOS.GpuPoseidon2.poseidon2_round_consts_lt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2_round_consts_lt_prime

/-- info: 'IxOS.GpuPoseidon2.poseidon2_avalanche_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2_avalanche_witness

/-- info: 'IxOS.GpuPoseidon2.poseidon2ConstBuf_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2ConstBuf_len

/-- info: 'IxOS.GpuPoseidon2.poseidon2Perm8Kernel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2Perm8Kernel_valid

/-- info: 'IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel_valid

/-- info: 'IxOS.GpuPoseidon2.poseidon2Perm8Kernel_exec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2Perm8Kernel_exec_eq

/-- info: 'IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel_exec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel_exec_eq

/-- info: 'IxOS.GpuPoseidon2.poseidon2Perm8Kernel_matches_spec_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2Perm8Kernel_matches_spec_witness

/-- info: 'IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel_tree_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPoseidon2.poseidon2MerkleLayerKernel_tree_witness

/-- info: 'IxOS.Gpu.reduceSumBytecode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.reduceSumBytecode_eq

/-- info: 'IxOS.Gpu.matMulBytecode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.matMulBytecode_eq

/-- info: 'IxOS.pinSlabForGpu_non_holder_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.pinSlabForGpu_non_holder_refused

/-- info: 'IxOS.unpinSlabFromGpu_non_holder_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromGpu_non_holder_refused

/-- info: 'IxOS.non_holder_no_gpu_dma_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.non_holder_no_gpu_dma_ops

/-- info: 'IxOS.GpuQueue.step_preserves_totalQuotaBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.step_preserves_totalQuotaBytes

/-- info: 'IxOS.GpuQueue.mintSubCtx_conserves_quota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.mintSubCtx_conserves_quota

/-- info: 'IxOS.GpuQueue.runTrace_no_quota_amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.runTrace_no_quota_amplification

/-- info: 'IxOS.GpuQueue.quota_conservation_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.quota_conservation_witness

/-- info: 'IxOS.NetVirtActor.virtTcp_send_backpressures_full_rxQueue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetVirtActor.virtTcp_send_backpressures_full_rxQueue

/-- info: 'IxOS.NetCryptoActor.cryptoSession_appRecv_buffers_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetCryptoActor.cryptoSession_appRecv_buffers_remainder

/-- info: 'IxOS.Net.buildHttpGetBytesChecked_rejects_crlf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.buildHttpGetBytesChecked_rejects_crlf

/-- info: 'IxOS.Stream.parsePortDecStr_rejects_overflow_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.parsePortDecStr_rejects_overflow_and_bounds

/-- info: 'IxOS.Shell.shellMsgPack_net_indices_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.shellMsgPack_net_indices_aligned

/-- info: 'IxOS.Shell.isStreamCapKind_classifies_fs_and_net_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.isStreamCapKind_classifies_fs_and_net_caps

/-- info: 'IxOS.Shell.shell_dns_reuses_held_netcap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.shell_dns_reuses_held_netcap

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
      netReqCid := 0, netRespCid := 0, hasNet := false,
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


def runNetTests : IO Unit := do
  -- 1. Monitor Networking & Zero-Race NIC DMA Slab Pinning Scenario
  let netAddr := Digest.ofNats 0x4E 0x45 0x54 0x01
  let netMod : CodeModule :=
    { id := 0, elfHash := Digest.ofNats 0x4E 0x45 0x54 0xAA,
      envRoot := Digest.ofNats 1 2 3 4, targetAddr := netAddr,
      codeBase := 0xFFFFFFFFC0001000, textSize := 4096,
      ring0Admitted := true,
      entries := [{ targetAddr := netAddr, textOffset := 0, kind := .actor,
                    params := [], retType := typePacket }] }
  let nSt0 := MonitorState.init 2 (MemPool.mkUniform 0xFFFF880000000000 65536 4 4)
  let (nSt1, rAdm) := nSt0.step (.admitCode netMod)
  let (nSt2, rSp0) := nSt1.step (.spawnSip 0 1000 0xFFFF880000100000 4096) -- netSip = 0
  let (nSt3, rSp1) := nSt2.step (.spawnSip 0 1000 0xFFFF880000200000 4096) -- otherSip = 1
  let (nSt4, rGr0) := nSt3.step (.grantNetDriver 0)
  let (nSt4Dup, rGr1Dup) := nSt4.step (.grantNetDriver 1) -- duplicate net driver MUST fail closed
  check "grantNetDriver succeeds for netSip 0 and refuses duplicate grant to otherSip 1"
    (rAdm == .codeAdmitted 0 false && rSp0 == .sipSpawned 0 && rSp1 == .sipSpawned 1 &&
     rGr0 == .ok && nSt4.netHolder == some 0 &&
     rGr1Dup == .rejected "net driver capability already held or sip not live" &&
     nSt4Dup == nSt4)

  let (nSt5, rAlloc) := nSt4.step (.allocSlab 0 4)
  -- Adversarial: non-holder `otherSip = 1` attempting `pinSlabForNet` must fail closed
  let (nSt5BadPin, rBadPin) := nSt5.step (.pinSlabForNet 1 0 7)
  -- Positive: `netSip = 0` pins slab 0 onto NIC ring 7 -> owner = `.netDma 0 4 7`, CPU write revoked
  let (nSt6, rPinOk) := nSt5.step (.pinSlabForNet 0 0 7)
  let slab6 := nSt6.mem.findSlab? 0
  check "pinSlabForNet refuses non-holder, pins slab to .netDma, and revokes CPU write access"
    (rAlloc == .slabAllocated 0 &&
     rBadPin == .rejected "missing net driver capability" && nSt5BadPin == nSt5 &&
     rPinOk == .ok &&
     slab6.map (·.owner) == some (.netDma 0 4 7) &&
     slab6.map (·.writableBy 0) == some false &&
     slab6.map (·.writableBy 1) == some false)

  -- Adversarial: non-holder `unpinSlabFromNet` AND wrong ring ID from holder must fail closed
  let (nSt6BadHolder, rUnpinBadHolder) := nSt6.step (.unpinSlabFromNet 1 0 7)
  let (nSt6BadRing, rUnpinBadRing) := nSt6.step (.unpinSlabFromNet 0 0 99)
  -- Positive: holder unpins with matching ring 7 -> restores `.sipPrivate 0 4` & CPU write access
  let (nSt7, rUnpinOk) := nSt6.step (.unpinSlabFromNet 0 0 7)
  let slab7 := nSt7.mem.findSlab? 0
  check "unpinSlabFromNet refuses non-holder & ring mismatch, restores .sipPrivate on valid unpin"
    (rUnpinBadHolder == .rejected "missing net driver capability" && nSt6BadHolder == nSt6 &&
     rUnpinBadRing == .rejected "net dma ring mismatch" && nSt6BadRing == nSt6 &&
     rUnpinOk == .ok &&
     slab7.map (·.owner) == some (.sipPrivate 0 4) &&
     slab7.map (·.writableBy 0) == some true)

  -- Re-pin slab 0 and forcibly kill `netSip = 0` -> `netHolder` cleared, slab reclaimed to `.free`,
  -- and `otherSip = 1` can now take over `grantNetDriver` (and clean exit revokes it again).
  let (nSt8, rRepin) := nSt7.step (.pinSlabForNet 0 0 7)
  let (nSt9, rKillNet) := nSt8.step (.killSip 0 .monitorKill)
  let (nSt10, rGr1Now) := nSt9.step (.grantNetDriver 1)
  let (nSt11, rExit1) := nSt10.step (.exitSip 1 0)
  check "killSip revokes netHolder, reclaims .netDma slab to .free, and allows grantNetDriver takeover"
    (rRepin == .ok && rKillNet == .ok &&
     nSt9.netHolder == none &&
     (nSt9.mem.findSlab? 0).map (·.owner) == some .free &&
     rGr1Now == .ok && nSt10.netHolder == some 1 &&
     rExit1 == .ok && nSt11.netHolder == none && nSt11.mem.freeSlabCount == 4)

  -- 2. Wire Packet Codecs & RFC 1071 Checksum Scenario (`IxOS.NetPacket`)
  let rfcVec : List UInt8 := [0x00, 0x01, 0xf2, 0x03, 0xf4, 0xf5, 0xf6, 0xf7]
  let rfcCsum := NetPacket.inetChecksum rfcVec
  let rfcChecked := rfcVec ++ NetPacket.u16ToBe rfcCsum
  let rfcCorrupt := rfcChecked.set 3 (rfcChecked[3]! ^^^ 0x01)
  check "RFC 1071 Section 3 checksum vector = 0x220D, self-verifies, and rejects corruption"
    (rfcCsum == 0x220D &&
     NetPacket.verifyInetChecksum rfcChecked == true &&
     NetPacket.verifyInetChecksum rfcCorrupt == false)

  let macDst : NetPacket.MacAddr := ⟨0x52, 0x54, 0x00, 0x12, 0x34, 0x56⟩
  let macSrc : NetPacket.MacAddr := ⟨0x52, 0x54, 0x00, 0xAB, 0xCD, 0xEF⟩
  let ethHdr : NetPacket.EthHeader :=
    { dst := macDst, src := macSrc, etherType := NetPacket.etherTypeIpv4 }
  let ethBytes := NetPacket.encodeEthHeader ethHdr
  let ethTrail : List UInt8 := [0xDE, 0xAD]
  check "Ethernet II header 14B roundtrip + short-frame rejection"
    (ethBytes.length == 14 &&
     NetPacket.decodeEthHeader (ethBytes ++ ethTrail) == some (ethHdr, ethTrail) &&
     NetPacket.decodeEthHeader (ethBytes.take 13) == none)

  let ipSrc : NetPacket.Ipv4Addr := ⟨10, 0, 2, 15⟩
  let ipDst : NetPacket.Ipv4Addr := ⟨10, 0, 2, 2⟩
  let ipHdr : NetPacket.Ipv4Header :=
    { dscpEcn := 0, totalLen := 40, ident := 0x1234, flagsFrag := 0x4000,
      ttl := 64, proto := NetPacket.protoTcp, src := ipSrc, dst := ipDst }
  let ipBytes := NetPacket.encodeIpv4Header ipHdr
  let ipCorrupt := ipBytes.set 8 (ipBytes[8]! ^^^ 0x01) -- flip TTL bit -> invalid checksum
  let ipBadVer := ipBytes.set 0 0x65 -- IPv6 version nibble -> must fail closed
  check "IPv4 header 20B roundtrip, valid RFC 1071 checksum, and corrupted/bad-version rejection"
    (ipBytes.length == 20 &&
     NetPacket.verifyInetChecksum ipBytes == true &&
     NetPacket.decodeIpv4Header ipBytes == some (ipHdr, []) &&
     NetPacket.verifyInetChecksum ipCorrupt == false &&
     NetPacket.decodeIpv4Header ipCorrupt == none &&
     NetPacket.decodeIpv4Header ipBadVer == none)

  let udpPayload : List UInt8 := "IxOS-UDP-wire!".toByteArray.data.toList
  let udpWire := NetPacket.encapsulateUdpIpv4 ipSrc ipDst 12345 8080 udpPayload 0x42 64
  let udpWireCorrupt := udpWire.set (udpWire.length - 1) (udpWire[udpWire.length - 1]! ^^^ 0xFF)
  check "UDP-over-IPv4 encapsulate/decapsulate roundtrip + corrupted UDP & non-UDP rejection"
    (udpWire.length == 28 + udpPayload.length &&
     NetPacket.decapsulateUdpIpv4 udpWire ==
       some { src := ipSrc, dst := ipDst, srcPort := 12345, dstPort := 8080, payload := udpPayload } &&
     NetPacket.decapsulateUdpIpv4 udpWireCorrupt == none &&
     NetPacket.decapsulateUdpIpv4 (ipBytes ++ [1, 2, 3, 4]) == none)

  let tcpFlags : NetPacket.TcpFlags := { syn := true, ack := true, psh := true }
  let tcpHdr : NetPacket.TcpHeader :=
    { srcPort := 443, dstPort := 54321, seqNum := 0x01020304, ackNum := 0x05060708,
      flags := tcpFlags, window := 65535, checksum := 0xBEEF, urgentPtr := 0 }
  let tcpBytes := NetPacket.encodeTcpHeader tcpHdr
  let arpPkt : NetPacket.ArpPacket :=
    { op := .request, sha := macSrc, spa := ipSrc, tha := NetPacket.MacAddr.zero, tpa := ipDst }
  let arpBytes := NetPacket.encodeArp arpPkt
  let arpBadOp := arpBytes.set 7 0x09 -- invalid ARP opcode 9
  let cidrLo : NetPacket.Cidr4 := { network := ⟨127, 0, 0, 0⟩, prefixLen := 8 }
  check "TCP header 20B, ARP 28B, IPv4/CIDR codecs roundtrip & fail closed on malformed inputs"
    (NetPacket.TcpFlags.ofUInt8 tcpFlags.toUInt8 == tcpFlags &&
     tcpBytes.length == 20 &&
     NetPacket.decodeTcpHeader tcpBytes == some (tcpHdr, []) &&
     NetPacket.decodeTcpHeader (tcpBytes.take 19) == none &&
     arpBytes.length == 28 &&
     NetPacket.decodeArp arpBytes == some (arpPkt, []) &&
     NetPacket.decodeArp arpBadOp == none &&
     NetPacket.Ipv4Addr.ofUInt32 ipSrc.toUInt32 == ipSrc &&
     cidrLo.contains NetPacket.Ipv4Addr.localhost == true &&
     cidrLo.contains ⟨8, 8, 8, 8⟩ == false &&
     ({ network := ⟨127, 0, 0, 0⟩, prefixLen := 33 } : NetPacket.Cidr4).contains ⟨127, 0, 0, 1⟩ == false)

  -- 3. Capability Policy Attenuation, RFC 9293 TCP FSM & HTTP/1.1 Codec Scenario (`IxOS.Net`)
  let parentPol := Net.NetPolicy.ofMask Net.capMaskLoopbackAll.toNat 8000 8999 16
  let childOk : Net.NetPolicy :=
    { allowTcpConnect := true, allowTcpListen := false, allowUdp := false, allowExternal := false,
      portMin := 8080, portMax := 8080, maxSockets := 4 }
  let ipLo := (Net.mkIpv4 127 0 0 1).toUInt32
  let ipExt := (Net.mkIpv4 8 8 8 8).toUInt32
  check "NetPolicy.canMint allows strict attenuation and rejects every form of amplification"
    (Net.NetPolicy.toMask parentPol == 7 &&
     parentPol.canMint childOk == true &&
     parentPol.canMint { childOk with allowExternal := true } == false &&
     childOk.canMint { childOk with allowTcpListen := true } == false &&
     parentPol.canMint { childOk with portMin := 7999 } == false &&
     parentPol.canMint { childOk with portMax := 9000 } == false &&
     parentPol.canMint { childOk with maxSockets := 17 } == false)

  check "NetPolicy loopback, port-range, protocol-bit & socket-quota confinement"
    (childOk.permits (.tcpConnect ipLo 8080) 0 == true &&
     childOk.permits (.tcpConnect ipExt 8080) 0 == false &&
     childOk.permits (.tcpConnect ipLo 8081) 0 == false &&
     childOk.permits (.tcpConnect ipLo 8080) 4 == false &&
     childOk.permits (.tcpListen ipLo 8080) 0 == false)

  check "RFC 9293 TCP FSM handshakes, established data, close trajectories, RST abort & closed refusal"
    (Net.tcpSteps .closed [.activeOpen, .recvSynAck] == some .established &&
     Net.tcpSteps .closed [.passiveOpen, .recvSyn, .recvAck] == some .established &&
     Net.tcpStep .established .appSend == some .established &&
     Net.tcpStep .established .appRecv == some .established &&
     Net.tcpStep .established .recvRst == some .closed &&
     Net.tcpSteps .established [.appClose, .recvAck, .recvFin, .timeout2Msl] == some .closed &&
     Net.tcpSteps .established [.recvFin, .appClose, .recvAck] == some .closed &&
     Net.tcpStep .closed .appSend == none &&
     Net.tcpStep .closed .appRecv == none &&
     Net.tcpStep .synSent .appSend == none)

  let httpReq : Net.HttpRequest :=
    { method := .get
      path := "/status"
      headers := [{ name := "Host", value := "127.0.0.1:8080" },
                  { name := "User-Agent", value := "IxOS-Net" }]
      body := "" }
  let httpResp : Net.HttpResponse :=
    { statusCode := 200
      reason := "OK"
      headers := [{ name := "Content-Type", value := "application/json" }]
      body := "{\"ok\":true}\r\n" }
  check "HTTP/1.1 GET /status & 200 OK roundtrip + fail-closed CRLF-injection & bare-LF rejection"
    (Net.parseHttpRequest (Net.formatHttpRequest httpReq) == some httpReq &&
     Net.parseHttpResponse (Net.formatHttpResponse httpResp) == some httpResp &&
     Net.parseHttpRequest "GET /status\r\nX-Injected: evil HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n" == none &&
     Net.parseHttpRequest "GET /status HTTP/1.1\nHost: 127.0.0.1\n\n" == none &&
     Net.parseHttpRequest "HACK /status HTTP/1.1\r\n\r\n" == none &&
     Net.parseHttpRequest "GET /status HTTP/1.0\r\n\r\n" == none &&
     Net.parseHttpResponse "HTTP/1.1 99 OK\r\n\r\n" == none)

  -- 4. RFC 1035 DNS Codec & Compression-Loop Security Scenario (`IxOS.NetDns`)
  let dnsName : NetDns.DnsName :=
    ["example".toByteArray.data.toList, "com".toByteArray.data.toList]
  let dnsQuery := NetDns.mkStandardQuery 0x1234 dnsName .a
  let dnsQueryBytes := NetDns.encodeDnsMessage dnsQuery
  let dnsResp := NetDns.mkAResponse 0x1234 dnsName ⟨93, 184, 216, 34⟩ 60
  let dnsRespBytes := NetDns.encodeDnsMessage dnsResp
  check "RFC 1035 DNS mkStandardQuery & mkAResponse roundtrip + short/trailing rejection"
    (NetDns.DnsFlags.ofUInt16 dnsResp.flags.toUInt16 == dnsResp.flags &&
     NetDns.DnsQType.ofUInt16 (NetDns.DnsQType.cname.toUInt16) == .cname &&
     NetDns.decodeDnsMessage dnsQueryBytes == some dnsQuery &&
     NetDns.decodeDnsMessage dnsRespBytes == some dnsResp &&
     NetDns.decodeDnsMessage (dnsQueryBytes.take 11) == none &&
     NetDns.decodeDnsMessage (dnsQueryBytes ++ [0x00]) == none)

  let dnsCompA : List UInt8 :=
    [0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
     0x03, 0x63, 0x6F, 0x6D, 0x00, 0x00, 0x01, 0x00, 0x01,
     0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x04,
     93, 184, 216, 34]
  let dnsCompCname : List UInt8 :=
    [0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
     0x03, 0x63, 0x6F, 0x6D, 0x00, 0x00, 0x05, 0x00, 0x01,
     0xC0, 0x0C, 0x00, 0x05, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x06,
     0x03, 0x77, 0x77, 0x77, 0xC0, 0x0C]
  let dnsExpectedCname : NetDns.DnsMessage :=
    { id        := 0x1234
      flags     := { qr := true, opcode := 0, aa := false, tc := false,
                     rd := true, ra := true, rcode := 0 }
      questions := [{ qname := [[0x63, 0x6F, 0x6D]], qtype := .cname,
                      qclass := NetDns.dnsClassIn }]
      answers   := [{ name   := [[0x63, 0x6F, 0x6D]]
                      rtype  := .cname
                      rclass := NetDns.dnsClassIn
                      ttl    := 60
                      rdata  := .cname [[0x77, 0x77, 0x77], [0x63, 0x6F, 0x6D]] }] }
  check "RFC 1035 compressed DNS A and CNAME packet decode"
    (NetDns.decodeDnsMessage dnsCompA ==
       some (NetDns.mkAResponse 0x1234 [[0x63, 0x6F, 0x6D]] ⟨93, 184, 216, 34⟩ 60) &&
     NetDns.decodeDnsMessage dnsCompCname == some dnsExpectedCname)

  let dnsLoopMsg : List UInt8 :=
    [0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01]
  let dnsBadARdlen : List UInt8 :=
    [0x12, 0x34, 0x81, 0x80, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x03,
     0x01, 0x02, 0x03]
  check "RFC 1035 DNS fails closed on self/mutual loops, OOB pointer, reserved 0x40 tag & bad A rdlength"
    (NetDns.decodeDnsNameAt [0xC0, 0x00] 0 256 == none &&
     NetDns.decodeDnsNameAt [0xC0, 0x02, 0xC0, 0x00] 0 256 == none &&
     NetDns.decodeDnsNameAt [0xC0, 0x02, 0xC0, 0x00] 2 256 == none &&
     NetDns.decodeDnsNameAt [0x01, 0x61, 0xC0, 0x00] 0 256 == none &&
     NetDns.decodeDnsNameAt [0xC0, 0xFF] 0 256 == none &&
     NetDns.decodeDnsNameAt [0x40, 0x00] 0 256 == none &&
     NetDns.decodeDnsNameAt [0x80, 0x00] 0 256 == none &&
     NetDns.decodeDnsMessage dnsLoopMsg == none &&
     NetDns.decodeDnsMessage dnsBadARdlen == none)

  -- 5. Stage-3 Virtual NIC, ARP, CIDR Router, Wire TCP Handshake & L2 Switch (`IxOS.NetStack`)
  let arpMacA : NetPacket.MacAddr := ⟨0x02, 0x00, 0x00, 0x00, 0x00, 0x11⟩
  let arpMacB : NetPacket.MacAddr := ⟨0x02, 0x00, 0x00, 0x00, 0x00, 0x22⟩
  let arpIpA : NetPacket.Ipv4Addr := ⟨10, 0, 1, 1⟩
  let arpIpB : NetPacket.Ipv4Addr := ⟨10, 0, 1, 2⟩
  let arpReqPkt : NetPacket.ArpPacket :=
    { op := .request, sha := arpMacA, spa := arpIpA, tha := NetPacket.MacAddr.zero, tpa := arpIpB }
  let (arpSrvTbl, arpReply?) := NetStack.handleArp arpMacB arpIpB [] arpReqPkt
  let arpResolvedOk :=
    match arpReply? with
    | none => false
    | some rep =>
      let (arpReqTbl, arpRep2?) := NetStack.handleArp arpMacA arpIpA [] rep
      arpSrvTbl.lookup arpIpA == some arpMacA &&
      arpReqTbl.lookup arpIpB == some arpMacB &&
      arpRep2? == none
  check "ARP request -> reply -> requester ArpTable.lookup resolution" arpResolvedOk

  let rt8 : NetStack.RouteEntry :=
    { dest := { network := ⟨10, 0, 0, 0⟩, prefixLen := 8 },
      nextHop := some ⟨10, 0, 0, 1⟩, outPort := 1 }
  let rt24a : NetStack.RouteEntry :=
    { dest := { network := ⟨10, 0, 2, 0⟩, prefixLen := 24 },
      nextHop := some ⟨10, 0, 2, 1⟩, outPort := 2 }
  let rt24b : NetStack.RouteEntry :=
    { dest := { network := ⟨10, 0, 2, 0⟩, prefixLen := 24 },
      nextHop := some ⟨10, 0, 2, 254⟩, outPort := 9 }
  let rt32 : NetStack.RouteEntry :=
    { dest := { network := ⟨10, 0, 2, 42⟩, prefixLen := 32 },
      nextHop := none, outPort := 3 }
  let routeTbl : NetStack.RouteTable := [rt8, rt24a, rt24b, rt32]
  check "Longest-prefix-match CIDR router (/8 vs /24 tie-break vs /32 & no-match)"
    (routeTbl.lookup ⟨10, 9, 9, 9⟩ == some rt8 &&
     routeTbl.lookup ⟨10, 0, 2, 10⟩ == some rt24a &&
     routeTbl.lookup ⟨10, 0, 2, 42⟩ == some rt32 &&
     routeTbl.lookup ⟨192, 168, 1, 1⟩ == none)

  let loUdpPolicy : Net.NetPolicy :=
    { allowTcpConnect := false, allowTcpListen := false, allowUdp := true, allowExternal := false,
      portMin := 5000, portMax := 5999, maxSockets := 4 }
  let udpNodeA : NetStack.NetNode :=
    { mac := ⟨0x02, 0x00, 0x00, 0x00, 0x01, 0x01⟩
      ip := ⟨127, 0, 0, 1⟩
      policy := loUdpPolicy }
  let udpNodeB : NetStack.NetNode :=
    { mac := ⟨0x02, 0x00, 0x00, 0x00, 0x01, 0x02⟩
      ip := ⟨127, 0, 0, 2⟩
      policy := loUdpPolicy
      boundUdpPorts := [5353] }
  let udpMsgBytes : List UInt8 := "IxOS-Stage3-UDP".toByteArray.data.toList
  let udpExtDenied := udpNodeA.txUdp udpNodeB.mac ⟨8, 8, 8, 8⟩ 5000 5353 udpMsgBytes
  let udpPortDenied := udpNodeA.txUdp udpNodeB.mac udpNodeB.ip 5000 8080 udpMsgBytes
  let udpTxOk? := udpNodeA.txUdp udpNodeB.mac udpNodeB.ip 5000 5353 udpMsgBytes
  let udpTxUnbound? := udpNodeA.txUdp udpNodeB.mac udpNodeB.ip 5000 5354 udpMsgBytes
  let udpNodeOk :=
    match udpTxOk?, udpTxUnbound? with
    | some frameOk, some frameUnbound =>
      let (nodeBRx, repOk) := udpNodeB.rxEthFrame frameOk
      let frameWrongMac := frameOk.set 5 (frameOk[5]! ^^^ 0xFF)
      let frameBadIpCsum := frameOk.set 22 (frameOk[22]! ^^^ 0x01)
      let frameBadUdpCsum := frameOk.set (frameOk.length - 1) (frameOk[frameOk.length - 1]! ^^^ 0xFF)
      udpExtDenied == none &&
      udpPortDenied == none &&
      repOk == none &&
      nodeBRx.udpInbox ==
        [{ srcIp := udpNodeA.ip, srcPort := 5000, dstPort := 5353, payload := udpMsgBytes }] &&
      udpNodeB.rxEthFrame frameWrongMac == (udpNodeB, none) &&
      udpNodeB.rxEthFrame frameBadIpCsum == (udpNodeB, none) &&
      udpNodeB.rxEthFrame frameBadUdpCsum == (udpNodeB, none) &&
      udpNodeB.rxEthFrame frameUnbound == (udpNodeB, none)
    | _, _ => false
  check "NetNode.txUdp loopback policy + UDP delivery + wrong-MAC/bad-checksum/unbound-port drops"
    udpNodeOk

  let tcpDenyClient : NetStack.NetNode :=
    { NetStack.handshakeClientNode with
        policy := { NetStack.handshakeClientNode.policy with allowTcpConnect := false } }
  let tcpClientKey : NetStack.TcpConnKey :=
    { localPort := 40000, peerIp := NetStack.handshakeServerNode.ip, peerPort := 8080 }
  let tcpServerKey : NetStack.TcpConnKey :=
    { localPort := 8080, peerIp := NetStack.handshakeClientNode.ip, peerPort := 40000 }
  let tcpHandshakeAndRstOk :=
    tcpDenyClient.tcpActiveOpen NetStack.handshakeServerNode.mac NetStack.handshakeServerNode.ip
      40000 8080 500 == none &&
    match NetStack.handshakeClientNode.tcpActiveOpen
        NetStack.handshakeServerNode.mac NetStack.handshakeServerNode.ip 40000 8080 500 with
    | none => false
    | some (cli1, synFrame) =>
      let badSynFrame := synFrame.set (synFrame.length - 1) (synFrame[synFrame.length - 1]! ^^^ 0x01)
      let badSynDropped := NetStack.handshakeServerNode.rxEthFrame badSynFrame ==
        (NetStack.handshakeServerNode, none)
      let (srv1, synAck?) := NetStack.handshakeServerNode.rxEthFrame synFrame
      match synAck? with
      | none => false
      | some synAckFrame =>
        let (cli2, ack?) := cli1.rxEthFrame synAckFrame
        match ack? with
        | none => false
        | some ackFrame =>
          let (srv2, done?) := srv1.rxEthFrame ackFrame
          let rstHdr : NetPacket.TcpHeader :=
            { srcPort := 40000, dstPort := 8080, seqNum := 501, ackNum := 1001,
              flags := { rst := true }, window := 0 }
          let rstFrame := cli2.txTcpSegment srv2.mac srv2.ip rstHdr
          let (srv3, rstRep?) := srv2.rxEthFrame rstFrame
          synFrame.length == 54 &&
          badSynDropped &&
          done? == none &&
          (NetStack.lookupTcpConn cli2.tcpConns tcpClientKey).map (·.state) == some .established &&
          (NetStack.lookupTcpConn srv2.tcpConns tcpServerKey).map (·.state) == some .established &&
          rstRep? == none &&
          (NetStack.lookupTcpConn srv3.tcpConns tcpServerKey).map (·.state) == some .closed
  check "End-to-end 3-packet wire TCP handshake (SYN -> SYN-ACK -> ACK), bad-csum drop & RST close"
    tcpHandshakeAndRstOk

  let eveNode : NetStack.NetNode :=
    { mac := ⟨0x02, 0x00, 0x00, 0x00, 0x01, 0x03⟩
      ip := udpNodeB.ip
      policy := loUdpPolicy
      boundUdpPorts := [5353] }
  let sw0 : NetStack.VirtualSwitch :=
    { ports := [{ portId := 0, node := udpNodeA },
                { portId := 1, node := udpNodeB },
                { portId := 2, node := eveNode }] }
  let swIsolationOk :=
    match udpTxOk? with
    | none => false
    | some frameOk =>
      let (sw1, swReps) := sw0.deliverFrame 0 frameOk
      let uniArpEth : NetPacket.EthHeader :=
        { dst := udpNodeB.mac, src := udpNodeA.mac, etherType := NetPacket.etherTypeArp }
      let arpProbePkt : NetPacket.ArpPacket :=
        { op := .request, sha := udpNodeA.mac, spa := udpNodeA.ip,
          tha := NetPacket.MacAddr.zero, tpa := udpNodeB.ip }
      let (swUniArp, uniArpReps) := sw0.deliverFrame 0
        (NetPacket.encodeEthHeader uniArpEth ++ NetPacket.encodeArp arpProbePkt)
      let uniArpRoundtripOk :=
        match uniArpReps with
        | [(1, repFrame)] =>
          let (swAfterRep, repReps) := swUniArp.deliverFrame 1 repFrame
          repReps == [] &&
          (swAfterRep.ports[0]?.bind (fun sp => sp.node.arp.lookup udpNodeB.ip)) ==
            some udpNodeB.mac &&
          swAfterRep.ports[2]? == some { portId := 2, node := eveNode }
        | _ => false
      let bcastArpEth : NetPacket.EthHeader :=
        { dst := NetStack.broadcastMac, src := udpNodeA.mac, etherType := NetPacket.etherTypeArp }
      let (swBcast, bcastReps) := sw0.deliverFrame 0
        (NetPacket.encodeEthHeader bcastArpEth ++ NetPacket.encodeArp arpProbePkt)
      swReps == [] &&
      sw1.ports[0]? == some { portId := 0, node := udpNodeA } &&
      (sw1.ports[1]?.map (·.node.udpInbox)) ==
        some [{ srcIp := udpNodeA.ip, srcPort := 5000, dstPort := 5353, payload := udpMsgBytes }] &&
      sw1.ports[2]? == some { portId := 2, node := eveNode } &&
      swUniArp.ports[2]? == some { portId := 2, node := eveNode } &&
      uniArpRoundtripOk &&
      swBcast.ports[0]? == some { portId := 0, node := udpNodeA } &&
      bcastReps.length >= 1
  check "3-port VirtualSwitch unicast isolates eavesdropper port 2, reply-only-from-dst & broadcast excludes src"
    swIsolationOk


  -- 6. Stage-2A IPv6 Addressing, CIDR6, 40B Header & UDP-over-IPv6 (`IxOS.NetPacket`)
  let ip6Src : NetPacket.Ipv6Addr := ⟨0x20010DB8, 0, 0, 1⟩
  let ip6Dst : NetPacket.Ipv6Addr := NetPacket.Ipv6Addr.localhost
  let ip6MappedExt : NetPacket.Ipv6Addr := ⟨0, 0, 0x0000FFFF, 0x08080808⟩
  let cidr6Lo : NetPacket.Cidr6 :=
    { network := NetPacket.Ipv6Addr.localhost, prefixLen := 128 }
  let cidr6Mapped : NetPacket.Cidr6 :=
    { network := ⟨0, 0, 0x0000FFFF, 0⟩, prefixLen := 96 }
  let cidr6Invalid : NetPacket.Cidr6 :=
    { network := NetPacket.Ipv6Addr.localhost, prefixLen := 129 }
  let ip6Hdr : NetPacket.Ipv6Header :=
    { trafficClass := 0x28, flowLabel := 0x12345, payloadLen := 32,
      nextHeader := NetPacket.protoUdp, hopLimit := 64, src := ip6Src, dst := ip6Dst }
  let ip6Bytes := NetPacket.encodeIpv6Header ip6Hdr
  let ip6Trail : List UInt8 := [0xCA, 0xFE]
  let ip6BadVer := ip6Bytes.set 0 0x45
  check "IPv6 40B header roundtrip, short/bad-version rejection & Cidr6 (::1/128, ::ffff:0:0/96, prefixLen=129)"
    (ip6Src.toBeBytes.length == 16 &&
     NetPacket.Ipv6Addr.ofBeBytes? (ip6Src.toBeBytes ++ ip6Trail) == some (ip6Src, ip6Trail) &&
     ip6Dst.isLoopback == true &&
     ip6Dst.isIpv4Mapped == false &&
     ip6MappedExt.isIpv4Mapped == true &&
     cidr6Lo.contains ip6Dst == true &&
     cidr6Lo.contains ⟨0, 0, 0, 2⟩ == false &&
     cidr6Mapped.contains ip6MappedExt == true &&
     cidr6Mapped.contains ip6Dst == false &&
     cidr6Invalid.contains ip6Dst == false &&
     ip6Bytes.length == 40 &&
     NetPacket.decodeIpv6Header (ip6Bytes ++ ip6Trail) == some (ip6Hdr, ip6Trail) &&
     NetPacket.decodeIpv6Header (ip6Bytes.take 39) == none &&
     NetPacket.decodeIpv6Header ip6BadVer == none)

  let udp6Payload : List UInt8 := "IxOS-UDP6-wire!".toByteArray.data.toList
  let udp6Dgram : NetPacket.UdpIpv6Datagram :=
    { src := ip6Src, dst := ip6Dst, srcPort := 5353, dstPort := 8080, payload := udp6Payload }
  let udp6Wire := NetPacket.encapsulateUdpIpv6 udp6Dgram 64
  let udp6Corrupt := udp6Wire.set (udp6Wire.length - 1) (udp6Wire[udp6Wire.length - 1]! ^^^ 0xFF)
  let udp6ZeroHdr : NetPacket.Ipv6Header :=
    { payloadLen := UInt16.ofNat (8 + udp6Payload.length),
      nextHeader := NetPacket.protoUdp, hopLimit := 64, src := ip6Src, dst := ip6Dst }
  let udp6ZeroPkt : NetPacket.UdpPacket :=
    { srcPort := 5353, dstPort := 8080, checksum := 0, payload := udp6Payload }
  let udp6ZeroWire :=
    NetPacket.encodeIpv6Header udp6ZeroHdr ++ NetPacket.encodeUdpPacket udp6ZeroPkt
  let udp6NonUdpWire :=
    NetPacket.encodeIpv6Header { udp6ZeroHdr with nextHeader := NetPacket.protoTcp } ++
      NetPacket.encodeUdpPacket udp6ZeroPkt
  check "UDP-over-IPv6 encapsulate/decapsulate roundtrip + RFC 8200 zero-checksum, corrupt & non-UDP rejection"
    (udp6Wire.length == 48 + udp6Payload.length &&
     NetPacket.decapsulateUdpIpv6 udp6Wire == some udp6Dgram &&
     NetPacket.decapsulateUdpIpv6 udp6Corrupt == none &&
     NetPacket.decapsulateUdpIpv6 udp6ZeroWire == none &&
     NetPacket.decapsulateUdpIpv6 udp6NonUdpWire == none)

  -- 7. Stage-2A RFC 3596 DNS AAAA & RFC 6891 EDNS0 OPT (`IxOS.NetDns`)
  let dnsAaaaResp := NetDns.mkAaaaResponse 0x4321 dnsName ip6Src 120
  let dnsAaaaBytes := NetDns.encodeDnsMessage dnsAaaaResp
  let ednsOpt : NetDns.Edns0Opt :=
    { udpPayloadSize := 1232, extRcode := 0, version := 0, flags := 0x8000,
      options := [0x00, 0x0A, 0x00, 0x02, 0xAB, 0xCD] }
  let dnsEdnsBytes := NetDns.encodeDnsMessageWithEdns0 dnsAaaaResp ednsOpt
  let dnsBadAaaaRdlen : List UInt8 :=
    [0x12, 0x34, 0x81, 0x80, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
     0x00, 0x00, 0x1C, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x04,
     0x7F, 0x00, 0x00, 0x01]
  check "RFC 3596 DNS AAAA & RFC 6891 EDNS0 OPT roundtrip + bad AAAA rdlen & non-root OPT rejection"
    (NetDns.decodeDnsMessage dnsAaaaBytes == some dnsAaaaResp &&
     NetDns.Edns0Opt.ofRR? ednsOpt.toRR == some ednsOpt &&
     ednsOpt.dnssecOk == true &&
     NetDns.Edns0Opt.ofRR? { ednsOpt.toRR with name := [[0x61]] } == none &&
     NetDns.decodeDnsMessageWithEdns0 dnsEdnsBytes == some (dnsAaaaResp, some ednsOpt) &&
     NetDns.decodeDnsMessage dnsBadAaaaRdlen == none)

  -- 8. Stage-2A Dual-Stack Policy, Quotas, Idle Timeouts & Bounded DNS TTL Cache (`IxOS.NetResolver`)
  let dsParent := NetResolver.DualStackPolicy.ofMask 23 1024 65535 16 4096 10 300
  let dsChildOk : NetResolver.DualStackPolicy :=
    { allowTcpConnect := true, allowTcpListen := false, allowUdp := true,
      allowExternal := false, allowIpv6 := true, portMin := 8000, portMax := 9000,
      maxSockets := 4, maxBytesPerWindow := 1024, maxPacketsPerWindow := 2,
      idleTimeoutTicks := 120 }
  check "DualStackPolicy ::ffff:8.8.8.8 block, allowIpv6 kill-switch & canMint quota/timeout non-amplification"
    (dsParent.toMask == 23 &&
     dsParent.permits (.tcp6Connect 0 0 0 1 8080) 0 == true &&
     dsParent.permits (.tcp6Connect 0 0 0x0000FFFF 0x08080808 53) 0 == false &&
     dsParent.addr6Allowed 0 0 0x0000FFFF 0x7F000001 == false &&
     ({ dsParent with allowIpv6 := false }).permits (.tcp6Connect 0 0 0 1 8080) 0 == false &&
     dsParent.canMint dsChildOk == true &&
     dsParent.canMint { dsChildOk with maxBytesPerWindow := 4097 } == false &&
     dsParent.canMint { dsChildOk with maxPacketsPerWindow := 11 } == false &&
     dsParent.canMint { dsChildOk with idleTimeoutTicks := 301 } == false &&
     dsParent.canMint { dsChildOk with allowExternal := true } == false &&
     NetResolver.dnsResolveReqTypeHash != NetResolver.dnsResolveRespTypeHash &&
     NetResolver.dnsResolveReqTypeHash != Net.netReqTypeHash &&
     NetResolver.dnsResolveRespTypeHash != Net.netRespTypeHash)

  let rate0 : NetResolver.RateState := { windowStartTick := 100, bytesUsed := 0, packetsUsed := 0 }
  let rate1? := NetResolver.tryConsumeQuota dsChildOk rate0 105 50 600
  let rateOverBytes := rate1?.bind fun st => NetResolver.tryConsumeQuota dsChildOk st 110 50 500
  let rate2? := rate1?.bind fun st => NetResolver.tryConsumeQuota dsChildOk st 110 50 400
  let rateOverPkts := rate2?.bind fun st => NetResolver.tryConsumeQuota dsChildOk st 115 50 1
  let rateReset? := rate2?.bind fun st => NetResolver.tryConsumeQuota dsChildOk st 150 50 900
  check "DualStackPolicy tryConsumeQuota budget/window-reset enforcement & isSocketIdleExpired monotonicity"
    (rate1? == some { windowStartTick := 100, bytesUsed := 600, packetsUsed := 1 } &&
     rateOverBytes == none &&
     rate2? == some { windowStartTick := 100, bytesUsed := 1000, packetsUsed := 2 } &&
     rateOverPkts == none &&
     rateReset? == some { windowStartTick := 150, bytesUsed := 900, packetsUsed := 1 } &&
     NetResolver.isSocketIdleExpired dsChildOk 100 219 == false &&
     NetResolver.isSocketIdleExpired dsChildOk 100 220 == true &&
     NetResolver.isSocketIdleExpired dsChildOk 100 500 == true)

  let dnsCache0 := NetResolver.DnsCache.empty 2
  let dnsEntry1 : NetResolver.DnsCacheEntry :=
    { name := "a.example", isV6 := false, val := .ipv4 ipLo, insertedAt := 10, ttl := 30 }
  let dnsEntry2 : NetResolver.DnsCacheEntry :=
    { name := "b.example", isV6 := true, val := .ipv6 0 0 0 1, insertedAt := 10, ttl := 60 }
  let dnsEntry3 : NetResolver.DnsCacheEntry :=
    { name := "c.example", isV6 := false, val := .ipv4 ipExt, insertedAt := 20, ttl := 50 }
  let dnsCache1 := dnsCache0.insertAt 10 dnsEntry1
  let dnsCache2 := dnsCache1.insertAt 10 dnsEntry2
  let dnsCache3 := dnsCache2.insertAt 20 dnsEntry3
  let dnsCacheEvicted := dnsCache2.evictExpired 40
  check "DnsCache fresh hit, TTL expiry, bounded capacity, evictExpired & fail-closed compression-loop decode"
    (dnsCache1.lookupAt 39 "a.example" false == some dnsEntry1 &&
     dnsCache1.lookupAt 40 "a.example" false == none &&
     dnsCache2.lookupAt 10 "b.example" true == some dnsEntry2 &&
     dnsCache2.lookupAt 10 "b.example" false == none &&
     dnsCache3.entries.length == 2 &&
     dnsCache3.lookupAt 20 "c.example" false == some dnsEntry3 &&
     dnsCacheEvicted.entries.length == 1 &&
     dnsCacheEvicted.lookupAt 40 "a.example" false == none &&
     dnsCacheEvicted.lookupAt 40 "b.example" true == some dnsEntry2 &&
     NetResolver.decodeAndCacheA dnsCache0 100 "loop.test" dnsLoopMsg == none &&
     (NetResolver.decodeAndCacheA dnsCache0 100 "example.com" dnsRespBytes).isSome == true)

  -- 9. Stage-2B RFC 8439 ChaCha20-Poly1305 AEAD, SecureChannelState & Remote .ixsip Admission (`IxOS.NetCrypto`)
  let aeadSealed := NetCrypto.aeadSeal NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439SunscreenNonce
    NetCrypto.rfc8439SunscreenAad NetCrypto.rfc8439SunscreenPlaintext
  let aeadFlippedTag :=
    aeadSealed.set (aeadSealed.length - 1) (aeadSealed[aeadSealed.length - 1]! ^^^ 0x01)
  let aeadFlippedCt := aeadSealed.set 0 (aeadSealed[0]! ^^^ 0x80)
  check "RFC 8439 ChaCha20, Poly1305 & AEAD Sunscreen vectors + flipped tag/ciphertext/short-frame rejection"
    (NetCrypto.chacha20Block NetCrypto.rfc8439BlockTestKey 1 NetCrypto.rfc8439BlockTestNonce ==
       NetCrypto.rfc8439BlockTestExpected &&
     NetCrypto.poly1305Mac NetCrypto.rfc8439PolyTestOtk NetCrypto.rfc8439PolyTestMsg ==
       NetCrypto.rfc8439PolyTestExpected &&
     aeadSealed == NetCrypto.rfc8439SunscreenCiphertext ++ NetCrypto.rfc8439SunscreenTag &&
     NetCrypto.aeadOpen NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439SunscreenNonce
       NetCrypto.rfc8439SunscreenAad aeadSealed == some NetCrypto.rfc8439SunscreenPlaintext &&
     NetCrypto.aeadOpen NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439SunscreenNonce
       NetCrypto.rfc8439SunscreenAad aeadFlippedTag == none &&
     NetCrypto.aeadOpen NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439SunscreenNonce
       NetCrypto.rfc8439SunscreenAad aeadFlippedCt == none &&
     NetCrypto.aeadOpen NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439SunscreenNonce
       NetCrypto.rfc8439SunscreenAad [1, 2, 3] == none)

  let (cliCh0, srvCh0) :=
    NetCrypto.SecureChannelState.mkPaired NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439BlockTestKey 2
  let chAad : List UInt8 := "IX-CH0".toByteArray.data.toList
  let chPt0 : List UInt8 := "hello-secure-ixos".toByteArray.data.toList
  let chPt1 : List UInt8 := "second-frame".toByteArray.data.toList
  let secureChanOk :=
    ({ cliCh0 with phase := .init }.sealFrame chAad chPt0 == none) &&
    ({ srvCh0 with phase := .closed }.openFrame chAad chPt0 == none) &&
    NetCrypto.tlsProxyReqTypeHash != NetCrypto.tlsProxyRespTypeHash &&
    NetCrypto.tlsProxyReqTypeHash != Net.netReqTypeHash &&
    NetCrypto.tlsProxyReqTypeHash != NetResolver.dnsResolveReqTypeHash &&
    match cliCh0.sealFrame chAad chPt0 with
    | none => false
    | some (cliCh1, frame0) =>
      match srvCh0.openFrame chAad frame0 with
      | none => false
      | some (srvCh1, pt0Out) =>
        -- Replaying frame0 on srvCh1 (rxNonce = 1) MUST fail closed!
        let replayBlocked := srvCh1.openFrame chAad frame0 == none
        match cliCh1.sealFrame chAad chPt1 with
        | none => false
        | some (cliCh2, frame1) =>
          -- Nonce exhaustion: maxNonce = 2, so frame 2 MUST fail closed!
          let exhaustedBlocked := cliCh2.sealFrame chAad chPt1 == none
          match srvCh1.openFrame chAad frame1 with
          | none => false
          | some (srvCh2, pt1Out) =>
            pt0Out == chPt0 && pt1Out == chPt1 &&
            cliCh1.txNonce == 1 && srvCh1.rxNonce == 1 &&
            cliCh2.txNonce == 2 && srvCh2.rxNonce == 2 &&
            replayBlocked && exhaustedBlocked
  check "SecureChannelState paired roundtrip, replay rejection, unestablished & nonce-exhaustion refusal"
    secureChanOk

  let remVk : Digest := Digest.ofNats 0x61 0x62 0x63 0x64
  let remExpectedHash : Digest := Digest.ofNats 0x77 0x78 0x79 0x7A
  let remWrongHash : Digest := Digest.ofNats 0xDE 0xAD 0xBE 0xEF
  let remTarget : Digest := Digest.ofNats 0x31 0x32 0x33 0x34
  let remTypeUnit : Digest := Digest.ofNats 0x00 0x00 0x00 0x01
  let remImg : Format.IxSipImage :=
    { version := Format.currentVersion
      isa := .x86_64_base
      policy := .plainRc
      initOffset := 0
      minStackBytes := 4096
      envRoot := Digest.ofNats 10 20 30 40
      entries := [{ targetAddr := remTarget, textOffset := 0, kind := .actor,
                    params := [], retType := remTypeUnit }]
      text := [0x90, 0xC3]
      rodata := [0x49, 0x58]
      relocs := []
      boundaryTypes := [{ typeAddr := remTypeUnit, firstOrder := true, abiVersion := 1 }]
      proof := .starkProof [1, 2, 3] remVk [4, 5, 6] }
  let remUnsignedImg : Format.IxSipImage := { remImg with proof := .devUnsigned }
  let remProdPol : Format.AdmissionPolicy :=
    { allowDevUnsigned := false, pinnedVkHash := remVk, hostIsa := .x86_64_avx2 }
  let remAcceptStark : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => false
      verifyStark := fun h _ vk _ => h == remExpectedHash && vk == remVk }
  let remRejectAll : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => false
      verifyStark := fun _ _ _ _ => false }
  let remHashFn : List UInt8 → Digest := fun _ => remExpectedHash
  let remLoadBase : UInt64 := UInt64.ofNat 0xFFFFFFFFC0002000
  let remAad : List UInt8 := "IX-REM".toByteArray.data.toList
  let remImgBytes := Format.encodeImage remImg
  let remUnsignedBytes := Format.encodeImage remUnsignedImg
  let (remTx0, remRx0) :=
    NetCrypto.SecureChannelState.mkPaired NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439BlockTestKey 8
  let remCache0 := Format.AdmissionCache.empty
  let remAdmitOk :=
    match remTx0.sealFrame remAad remImgBytes, remTx0.sealFrame remAad remUnsignedBytes with
    | some (remTx1, sealedImg0), some (_, sealedUnsigned0) =>
      let tampered0 := sealedImg0.set (sealedImg0.length - 1) (sealedImg0[sealedImg0.length - 1]! ^^^ 0xFF)
      let resTamper := NetCrypto.admitRemoteModule remRx0 remProdPol remAcceptStark remCache0
        remHashFn remExpectedHash remLoadBase remAad tampered0
      let resHashMis := NetCrypto.admitRemoteModule remRx0 remProdPol remAcceptStark remCache0
        remHashFn remWrongHash remLoadBase remAad sealedImg0
      let resUnsigned := NetCrypto.admitRemoteModule remRx0 remProdPol remAcceptStark remCache0
        remHashFn remExpectedHash remLoadBase remAad sealedUnsigned0
      let resStark := NetCrypto.admitRemoteModule remRx0 remProdPol remAcceptStark remCache0
        remHashFn remExpectedHash remLoadBase remAad sealedImg0
      match resStark, remTx1.sealFrame remAad remImgBytes with
      | .admitted remRx1 mod1 remCache1 false, some (_, sealedImg1) =>
        let resCacheHit := NetCrypto.admitRemoteModule remRx1 remProdPol remRejectAll remCache1
          remHashFn remExpectedHash (remLoadBase + 0x1000) remAad sealedImg1
        resTamper == .rejected "transport authentication failed" &&
        resHashMis == .rejected "remote codeHash mismatch" &&
        (match resUnsigned with | .rejected _ => true | _ => false) &&
        remRx1.rxNonce == 1 &&
        mod1.elfHash == remExpectedHash &&
        (match resCacheHit with
         | .admitted remRx2 mod2 _ true =>
           remRx2.rxNonce == 2 && mod2.elfHash == remExpectedHash &&
           mod2.codeBase == remLoadBase + 0x1000
         | _ => false)
      | _, _ => false
    | _, _ => false
  check "admitRemoteModule rejects tampered frame, hash mismatch & prod unsigned, admits & caches STARK module"
    remAdmitOk

  -- 10. Stage-1.5 Pure-Ix HTTP/1.1 Byte Helpers & Net <-> Stream Bridge Drivers (`IxOS.Net`, `IxOS.Stream`)
  let httpGetBa := Net.buildHttpGetBytes "/health" "127.0.0.1"
  let httpOkBa := Net.buildHttpOkBytes "IXOS-OK"
  let netSrcEofOk :=
    match Stream.runNetTcpSource Net.ipv4Loopback 8080
        (.waitRecvResp 7 128 2) (.okReply (.okBytes 1 ByteArray.empty) 0) with
    | .sendNet 0 (.close 7) (.waitCloseSend 128 2) => true
    | _ => false
  let netSinkChunkOk :=
    match Stream.runNetTcpSink Net.ipv4Loopback 8080
        (.waitStream 7 0 0) (.okObj (.chunk 0 httpOkBa) 0) with
    | .sendNet 0 (.send 7 0 d) (.waitSendReq 7 _ 0 0) => d == httpOkBa
    | _ => false
  check "Pure-Ix buildHttpGetBytes/buildHttpOkBytes/isHttp200OkBytes & runNetTcpSource/Sink step checks"
    (httpGetBa == "GET /health HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n".toByteArray &&
     Net.buildHttpGetBytesChecked "/health" "127.0.0.1" == some httpGetBa &&
     Net.buildHttpGetBytesChecked "/a HTTP/1.1\r\nX-Injected: 1" "127.0.0.1" == none &&
     Net.buildHttpGetBytesChecked "/health" "127.0.0.1\nX-Bad: 1" == none &&
     Stream.parsePortDecStr "1" == some 1 &&
     Stream.parsePortDecStr "8080" == some 8080 &&
     Stream.parsePortDecStr "65535" == some 65535 &&
     Stream.parsePortDecStr "" == none &&
     Stream.parsePortDecStr "0" == none &&
     Stream.parsePortDecStr "65536" == none &&
     Stream.parsePortDecStr "99999999999999999999" == none &&
     Abi.netReqHash.toDigest == Net.netReqTypeHash &&
     Abi.netRespHash.toDigest == Net.netRespTypeHash &&
     httpOkBa == "HTTP/1.1 200 OK\r\nContent-Length: 7\r\nConnection: close\r\n\r\nIXOS-OK".toByteArray &&
     Net.isHttp200OkBytes httpOkBa == true &&
     Net.isHttp200OkBytes (Net.buildHttpOkBytes "") == true &&
     Net.isHttp200OkBytes "HTTP/1.1 404 Not Found\r\n\r\n".toByteArray == false &&
     Net.isHttp200OkBytes "HTTP/1.1 200 OK\n\n".toByteArray == false &&
     Net.isHttp200OkBytes ByteArray.empty == false &&
     netSrcEofOk && netSinkChunkOk)

  IO.println "ALL IXOS NETWORKING TESTS PASSED!"


def runStage2cdTests : IO Unit := do
  -- 1. Pure-Ix Zero-NatLib BLAKE3-256 Standard, Multi-Chunk Merkle, Keyed MAC & KDF (`IxOS.NetBlake3`)
  let seq65 : List UInt8 := (List.range 65).map Nat.toUInt8
  let off1025 : List UInt8 := (List.range 1025).map fun i => (i % 251).toUInt8
  let seq2049 : List UInt8 := (List.range 2049).map Nat.toUInt8
  let b3Empty := NetBlake3.blake3HashList []
  let b3Abc := NetBlake3.blake3HashList [0x61, 0x62, 0x63]
  let b365 := NetBlake3.blake3HashList seq65
  let b31025 := NetBlake3.blake3HashList off1025
  let b32049 := NetBlake3.blake3HashList seq2049
  let b3EmptyExpected : List UInt8 :=
    [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
     0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
     0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
     0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62]
  let b3AbcExpected : List UInt8 :=
    [0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33,
     0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5,
     0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03,
     0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85]
  let b365Expected : List UInt8 :=
    [0xde, 0x1e, 0x5f, 0xa0, 0xbe, 0x70, 0xdf, 0x6d,
     0x2b, 0xe8, 0xff, 0xfd, 0x0e, 0x99, 0xce, 0xaa,
     0x8e, 0xb6, 0xe8, 0xc9, 0x3a, 0x63, 0xf2, 0xd8,
     0xd1, 0xc3, 0x0e, 0xcb, 0x6b, 0x26, 0x3d, 0xee]
  let b31025Expected : List UInt8 :=
    [0xd0, 0x02, 0x78, 0xae, 0x47, 0xeb, 0x27, 0xb3,
     0x4f, 0xae, 0xcf, 0x67, 0xb4, 0xfe, 0x26, 0x3f,
     0x82, 0xd5, 0x41, 0x29, 0x16, 0xc1, 0xff, 0xd9,
     0x7c, 0x8c, 0xb7, 0xfb, 0x81, 0x4b, 0x84, 0x44]
  let b32049Expected : List UInt8 :=
    [0x26, 0x9a, 0xdc, 0xbf, 0x32, 0x97, 0x82, 0x0e,
     0xa2, 0x74, 0xb3, 0x5c, 0xc1, 0x22, 0x66, 0x0b,
     0xc0, 0xc4, 0xc6, 0x9e, 0x3c, 0x4f, 0x20, 0x72,
     0x5d, 0xd4, 0x3e, 0x68, 0x70, 0xf2, 0x88, 0x64]
  check "NetBlake3 official empty/abc/65B/1025B/2049B vectors, Digest ABI & blake3BytesEq"
    (b3Empty == b3EmptyExpected &&
     b3Abc == b3AbcExpected &&
     b365 == b365Expected &&
     b31025 == b31025Expected &&
     b32049 == b32049Expected &&
     NetBlake3.blake3DigestOfList [] == NetBlake3.digestOfBytes32 b3EmptyExpected &&
     NetBlake3.blake3DigestOfBytes ByteArray.empty == NetBlake3.blake3DigestOfList [] &&
     NetBlake3.blake3BytesEq b3Empty b3EmptyExpected == true &&
     NetBlake3.blake3BytesEq b3Empty b3Abc == false)

  let b3Key : List UInt8 :=
    [  3, 123,  16, 175,   8, 196, 101, 134,
     144, 184, 221,  34,  25, 106, 122, 200,
     213,  14, 159, 189,  82, 166,  91, 107,
      33,  78,  26, 226,  89,  65, 188,  92]
  let b3KeyFlipped := b3Key.set 0 (b3Key[0]! ^^^ 0x01)
  let b3Keyed := NetBlake3.blake3KeyedHash b3Key [0]
  let b3KeyedExpected : List UInt8 :=
    [0x91, 0xbb, 0xdc, 0xea, 0xce, 0x8b, 0xcd, 0x8a,
     0xdc, 0x67, 0x23, 0x41, 0xc7, 0x60, 0xd2, 0x12,
     0x91, 0xc9, 0x83, 0xfe, 0x4f, 0xd0, 0xe5, 0x9d,
     0x02, 0x1d, 0x0c, 0x20, 0x11, 0x76, 0xb5, 0xe8]
  let b3Kdf := NetBlake3.blake3DeriveKey ((List.range 16).map Nat.toUInt8) [0]
  let b3KdfExpected : List UInt8 :=
    [0x22, 0x39, 0x16, 0x2b, 0xa4, 0xd3, 0x41, 0x83,
     0x5a, 0x37, 0x37, 0x5c, 0x44, 0x5a, 0x3f, 0x88,
     0x03, 0xeb, 0x34, 0x75, 0x8f, 0xf6, 0x9e, 0xe0,
     0xb2, 0xaa, 0xea, 0xd3, 0x94, 0x15, 0x61, 0xb7]
  let kdfTx := NetBlake3.blake3DeriveKey ("ixos 2026 tx".toByteArray.data.toList) b3Key
  let kdfRx := NetBlake3.blake3DeriveKey ("ixos 2026 rx".toByteArray.data.toList) b3Key
  check "NetBlake3 keyed MAC vector, 1-bit sensitivity & deriveKey KDF domain separation"
    (b3Keyed == b3KeyedExpected &&
     b3Keyed != NetBlake3.blake3HashList [0] &&
     NetBlake3.blake3KeyedHash b3KeyFlipped [0] != b3Keyed &&
     NetBlake3.blake3KeyedHash b3Key [1] != b3Keyed &&
     b3Kdf == b3KdfExpected &&
     kdfTx.length == 32 && kdfRx.length == 32 &&
     kdfTx != kdfRx && kdfTx != NetBlake3.blake3HashList b3Key)

  -- 2. Verified Asymmetric Cryptography: RFC 7748 X25519, FIPS 180-4 SHA-512, RFC 8032 Ed25519 (`IxOS.NetAsymCrypto`)
  let zeroPoint32 : List UInt8 := List.replicate 32 0
  check "NetAsymCrypto RFC 7748 X25519 vectors, Alice/Bob DH & fail-closed short/zero-point rejection"
    (NetAsymCrypto.x25519 NetAsymCrypto.rfc7748Vec1Scalar NetAsymCrypto.rfc7748Vec1U ==
       NetAsymCrypto.rfc7748Vec1Expected &&
     NetAsymCrypto.x25519 NetAsymCrypto.rfc7748Vec2Scalar NetAsymCrypto.rfc7748Vec2U ==
       NetAsymCrypto.rfc7748Vec2Expected &&
     NetAsymCrypto.x25519Base NetAsymCrypto.rfc7748AlicePriv == NetAsymCrypto.rfc7748AlicePubExpected &&
     NetAsymCrypto.x25519Base NetAsymCrypto.rfc7748BobPriv == NetAsymCrypto.rfc7748BobPubExpected &&
     NetAsymCrypto.x25519Checked NetAsymCrypto.rfc7748AlicePriv NetAsymCrypto.rfc7748BobPubExpected ==
       some NetAsymCrypto.rfc7748SharedExpected &&
     NetAsymCrypto.x25519Checked NetAsymCrypto.rfc7748BobPriv NetAsymCrypto.rfc7748AlicePubExpected ==
       some NetAsymCrypto.rfc7748SharedExpected &&
     NetAsymCrypto.x25519Checked NetAsymCrypto.rfc7748AlicePriv zeroPoint32 == none &&
     NetAsymCrypto.x25519Checked [1, 2, 3] NetAsymCrypto.rfc7748BobPubExpected == none)

  check "NetAsymCrypto FIPS 180-4 SHA-512 empty & 'abc' 64-byte digests"
    ((NetAsymCrypto.sha512 []).length == 64 &&
     NetAsymCrypto.sha512 [] == NetAsymCrypto.sha512EmptyExpected &&
     NetAsymCrypto.sha512 [0x61, 0x62, 0x63] == NetAsymCrypto.sha512AbcExpected)

  let nonCanonS : List UInt8 :=
    NetAsymCrypto.rfc8032Vec1Sig.take 32 ++ NetAsymCrypto.natToBytesLe32 NetAsymCrypto.ed25519L
  check "NetAsymCrypto RFC 8032 Ed25519 TEST 1/2, basepoint codec & tamper/malleability/wrong-key rejections"
    (NetAsymCrypto.ed25519PublicKey NetAsymCrypto.rfc8032Vec1Seed == NetAsymCrypto.rfc8032Vec1Pub &&
     NetAsymCrypto.ed25519Sign NetAsymCrypto.rfc8032Vec1Seed [] == NetAsymCrypto.rfc8032Vec1Sig &&
     NetAsymCrypto.ed25519Verify NetAsymCrypto.rfc8032Vec1Pub [] NetAsymCrypto.rfc8032Vec1Sig == true &&
     NetAsymCrypto.ed25519PublicKey NetAsymCrypto.rfc8032Vec2Seed == NetAsymCrypto.rfc8032Vec2Pub &&
     NetAsymCrypto.ed25519Sign NetAsymCrypto.rfc8032Vec2Seed [0x72] == NetAsymCrypto.rfc8032Vec2Sig &&
     NetAsymCrypto.ed25519Verify NetAsymCrypto.rfc8032Vec2Pub [0x72] NetAsymCrypto.rfc8032Vec2Sig == true &&
     NetAsymCrypto.edDecodePoint (NetAsymCrypto.edEncodePoint NetAsymCrypto.edBasepoint) ==
       some NetAsymCrypto.edBasepoint &&
     NetAsymCrypto.edDecodePoint (NetAsymCrypto.natToBytesLe32 NetAsymCrypto.p25519) == none &&
     NetAsymCrypto.ed25519Verify NetAsymCrypto.rfc8032Vec1Pub [0x00] NetAsymCrypto.rfc8032Vec1Sig == false &&
     NetAsymCrypto.ed25519Verify NetAsymCrypto.rfc8032Vec1Pub []
       (NetAsymCrypto.flipByteBit NetAsymCrypto.rfc8032Vec1Sig 0 0x01) == false &&
     NetAsymCrypto.ed25519Verify NetAsymCrypto.rfc8032Vec1Pub []
       (NetAsymCrypto.flipByteBit NetAsymCrypto.rfc8032Vec1Sig 32 0x01) == false &&
     NetAsymCrypto.ed25519Verify NetAsymCrypto.rfc8032Vec2Pub [] NetAsymCrypto.rfc8032Vec1Sig == false &&
     NetAsymCrypto.ed25519Verify NetAsymCrypto.rfc8032Vec1Pub [] (NetAsymCrypto.rfc8032Vec1Sig.take 63) == false &&
     NetAsymCrypto.ed25519Verify NetAsymCrypto.rfc8032Vec1Pub [] nonCanonS == false)

  -- 3. Noise_IK / Noise_XX Handshake, Ed25519 Peer Pinning, Rekeying & Remote Admission (`IxOS.NetHandshake`)
  let ikMsg1Pt : List UInt8 := [0x49, 0x4b, 0x31]
  let ikMsg2Pt : List UInt8 := [0x49, 0x4b, 0x32]
  let hsAad : List UInt8 := [0x49, 0x58]
  let hsPt : List UInt8 := "Noise-Transport-OK".toByteArray.data.toList
  let noiseIkOk :=
    match NetHandshake.NoiseIKInitiator.init NetAsymCrypto.rfc7748AlicePriv
            NetAsymCrypto.rfc7748BobPubExpected [],
          NetHandshake.NoiseIKResponder.init NetAsymCrypto.rfc7748BobPriv [] with
    | some i0, some r0 =>
      match i0.writeMsg1 NetAsymCrypto.rfc7748Vec1Scalar ikMsg1Pt with
      | some (i1, msg1) =>
        let tamperedMsg1 : NetHandshake.NoiseIKMsg1 :=
          { msg1 with encryptedStatic := NetAsymCrypto.flipByteBit msg1.encryptedStatic 0 0x01 }
        let mitmRejected := r0.readMsg1 NetHandshake.rfc7748AlicePinPolicy tamperedMsg1 == none
        let unpinnedRejected := r0.readMsg1 NetHandshake.rfc7748BobPinPolicy msg1 == none
        let wrongRespRejected :=
          match NetHandshake.NoiseIKResponder.init NetAsymCrypto.rfc7748AlicePriv [] with
          | some rWrong => rWrong.readMsg1 NetHandshake.rfc7748AlicePinPolicy msg1 == none
          | none => false
        match r0.readMsg1 NetHandshake.rfc7748AlicePinPolicy msg1 with
        | some (r1, pt1Out) =>
          match r1.writeMsg2 NetAsymCrypto.rfc7748Vec2Scalar ikMsg2Pt 16 with
          | some (symResp, chanResp, msg2) =>
            match i1.readMsg2 msg2 16 with
            | some (symInit, chanInit, pt2Out) =>
              match chanInit.sealFrame hsAad hsPt with
              | some (tx1, frame0) =>
                match chanResp.openFrame hsAad frame0 with
                | some (rx1, ptOut) =>
                  pt1Out == ikMsg1Pt && pt2Out == ikMsg2Pt &&
                  symInit == symResp &&
                  chanInit.txKey == chanResp.rxKey && chanInit.rxKey == chanResp.txKey &&
                  ptOut == hsPt && tx1.txNonce == 1 && rx1.rxNonce == 1 &&
                  mitmRejected && unpinnedRejected && wrongRespRejected
                | none => false
              | none => false
            | none => false
          | none => false
        | none => false
      | none => false
    | _, _ => false
  check "NetHandshake Noise_IK bilateral RFC 7748 handshake, transport roundtrip & MITM/unpinned/wrong-key rejections"
    noiseIkOk

  let aliceCert := NetHandshake.PeerIdentityCert.issue
    NetAsymCrypto.rfc8032Vec1Seed NetAsymCrypto.rfc7748AlicePubExpected
  let bobCert := NetHandshake.PeerIdentityCert.issue
    NetAsymCrypto.rfc8032Vec2Seed NetAsymCrypto.rfc7748BobPubExpected
  let forgedBobCert : NetHandshake.PeerIdentityCert :=
    { bobCert with bindingSig := NetAsymCrypto.flipByteBit bobCert.bindingSig 0 0x01 }
  let noiseXxOk :=
    aliceCert.encode.length == 128 &&
    NetHandshake.PeerIdentityCert.decode aliceCert.encode == some aliceCert &&
    NetHandshake.PeerIdentityCert.decode (aliceCert.encode.take 127) == none &&
    aliceCert.verifyBinding == true &&
    forgedBobCert.verifyBinding == false &&
    match NetHandshake.NoiseXXInitiator.init NetAsymCrypto.rfc7748AlicePriv aliceCert [],
          NetHandshake.NoiseXXResponder.init NetAsymCrypto.rfc7748BobPriv bobCert [],
          NetHandshake.NoiseXXResponder.init NetAsymCrypto.rfc7748BobPriv forgedBobCert [] with
    | some i0, some r0, some rForged =>
      match i0.writeMsg1 NetAsymCrypto.rfc7748Vec1Scalar [0x58, 0x31] with
      | some (i1, m1) =>
        let forgedRejected :=
          match rForged.readMsg1 m1 with
          | some (rf1, _) =>
            match rf1.writeMsg2 NetAsymCrypto.rfc7748Vec2Scalar [] with
            | some (_, badM2) => i1.readMsg2 NetHandshake.rfc7748BobPinPolicy badM2 == none
            | none => false
          | none => false
        match r0.readMsg1 m1 with
        | some (r1, p1Out) =>
          match r1.writeMsg2 NetAsymCrypto.rfc7748Vec2Scalar [0x58, 0x32] with
          | some (r2, m2) =>
            match i1.readMsg2 NetHandshake.rfc7748BobPinPolicy m2 with
            | some (i2, rCertOut, p2Out) =>
              match i2.writeMsg3 [0x58, 0x33] 16 with
              | some (symInit, chanInit, m3) =>
                match r2.readMsg3 NetHandshake.rfc7748AlicePinPolicy m3 16 with
                | some (symResp, chanResp, iCertOut, p3Out) =>
                  p1Out == [0x58, 0x31] && p2Out == [0x58, 0x32] && p3Out == [0x58, 0x33] &&
                  rCertOut == bobCert && iCertOut == aliceCert &&
                  symInit == symResp &&
                  chanInit.txKey == chanResp.rxKey && chanInit.rxKey == chanResp.txKey &&
                  forgedRejected
                | none => false
              | none => false
            | none => false
          | none => false
        | none => false
      | none => false
    | _, _, _ => false
  check "NetHandshake Noise_XX 3-msg bilateral handshake with Ed25519 PeerIdentityCert pinning & forged-cert rejection"
    noiseXxOk

  let (rkCli0, rkSrv0) :=
    NetCrypto.SecureChannelState.mkPaired NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439BlockTestKey 16
  let rekeyOk :=
    ({ rkCli0 with phase := .init }.rekeyBoth == none) &&
    ({ rkCli0 with phase := .closed }.rekeyTx == none) &&
    match rkCli0.sealFrame hsAad hsPt, rkCli0.rekeyBoth, rkSrv0.rekeyBoth with
    | some (_, oldFrame), some rkCli1, some rkSrv1 =>
      let oldRejected := rkSrv1.openFrame hsAad oldFrame == none
      match rkCli1.sealFrame hsAad hsPt with
      | some (rkCli2, newFrame) =>
        match rkSrv1.openFrame hsAad newFrame with
        | some (rkSrv2, ptOut) =>
          rkCli1.txKey.length == 32 && rkCli1.txKey != rkCli0.txKey &&
          rkCli1.txKey == rkSrv1.rxKey && rkCli1.rxKey == rkSrv1.txKey &&
          rkCli1.txNonce == 0 && rkSrv1.rxNonce == 0 &&
          oldRejected && ptOut == hsPt && rkCli2.txNonce == 1 && rkSrv2.rxNonce == 1
        | none => false
      | none => false
    | _, _, _ => false
  check "NetHandshake Noise §4.2 rekeyBoth pairing, nonce reset, unestablished refusal & old-key frame rejection"
    rekeyOk

  let compVk : Digest := Digest.ofNats 0x61 0x62 0x63 0x64
  let compImg : Format.IxSipImage :=
    { version := Format.currentVersion
      isa := .x86_64_base
      policy := .plainRc
      initOffset := 0
      minStackBytes := 65536
      envRoot := Digest.ofNats 1 2 3 4
      entries := [{ targetAddr := Digest.ofNats 10 20 30 40, textOffset := 0,
                    kind := .pure, params := [], retType := Digest.ofNats 0 0 0 1 }]
      text := [0xC3]
      rodata := []
      relocs := []
      boundaryTypes := []
      proof := .starkProof [1, 2, 3] compVk [4, 5, 6] }
  let compHash := NetBlake3.blake3DigestOfList (Format.canonicalImageBytes compImg)
  let compImgBytes := Format.encodeImage compImg
  let compPol : Format.AdmissionPolicy :=
    { allowDevUnsigned := false, pinnedVkHash := compVk, hostIsa := .x86_64_base }
  let compVerifiers : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => false
      verifyStark := fun h _ vk _ => h == compHash && vk == compVk }
  let noiseComposeOk :=
    match NetHandshake.NoiseIKInitiator.init NetAsymCrypto.rfc7748AlicePriv
            NetAsymCrypto.rfc7748BobPubExpected [],
          NetHandshake.NoiseIKResponder.init NetAsymCrypto.rfc7748BobPriv [] with
    | some i0, some r0 =>
      match i0.writeMsg1 NetAsymCrypto.rfc7748Vec1Scalar [] with
      | some (i1, m1) =>
        match r0.readMsg1 NetHandshake.rfc7748AlicePinPolicy m1 with
        | some (r1, _) =>
          match r1.writeMsg2 NetAsymCrypto.rfc7748Vec2Scalar [] 16 with
          | some (_, chResp, m2) =>
            match i1.readMsg2 m2 16 with
            | some (_, chInit, _) =>
              match chInit.rekeyBoth, chResp.rekeyBoth with
              | some chInit1, some chResp1 =>
                match chInit1.sealFrame hsAad compImgBytes with
                | some (_, wireImg) =>
                  match NetCrypto.admitRemoteModule chResp1 compPol compVerifiers
                          Format.AdmissionCache.empty NetBlake3.blake3DigestOfList
                          compHash 0x10000000 hsAad wireImg with
                  | .admitted chResp2 mod1 _ false =>
                    chResp2.rxNonce == 1 && mod1.elfHash == compHash && mod1.ring0Admitted
                  | _ => false
                | none => false
              | _, _ => false
            | none => false
          | none => false
        | none => false
      | none => false
    | _, _ => false
  check "NetHandshake Noise_IK + rekeyBoth + NetCrypto.admitRemoteModule end-to-end remote admission"
    noiseComposeOk

  -- 4. Production Admission Verification (`IxOS.AdmissionVerify`) & `NativeMonitor.admitImageFastConst`
  let admBaseImg : Format.IxSipImage := { compImg with proof := .devUnsigned }
  let admHash := NetBlake3.blake3DigestOfList (Format.canonicalImageBytes admBaseImg)
  let admClaim := AdmissionVerify.digestToBytesLe32 admHash
  let (admPinnedVk, admCert) := AdmissionVerify.signRecheckEd25519
    NetAsymCrypto.rfc8032Vec1Seed admHash admClaim
  let admSignedImg : Format.IxSipImage := { admBaseImg with proof := .recheckCert admClaim admCert }
  let admFlippedImg : Format.IxSipImage :=
    { admBaseImg with proof := .recheckCert admClaim (NetAsymCrypto.flipByteBit admCert 32 0x01) }
  let admStarkImg : Format.IxSipImage :=
    { admBaseImg with proof := .starkProof admClaim admPinnedVk [0x01, 0x02] }
  let admPol : Format.AdmissionPolicy :=
    { allowDevUnsigned := false, pinnedVkHash := admPinnedVk, hostIsa := .x86_64_base }
  let admProdVerifiers := AdmissionVerify.mkProdVerifiers admPinnedVk (fun _ _ _ _ => false)
  let admRejectAll : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => false, verifyStark := fun _ _ _ _ => false }
  let admWrongHash : Digest := { admHash with w0 := admHash.w0 ^^^ 1 }
  let admWrongVk : Digest := NetBlake3.digestOfBytes32 NetAsymCrypto.rfc8032Vec2Pub
  let admVerifyOk :=
    AdmissionVerify.digestToBytesLe32 admHash == NetBlake3.blake3HashList (Format.canonicalImageBytes admBaseImg) &&
    NetBlake3.digestOfBytes32 (AdmissionVerify.digestToBytesLe32 admHash) == admHash &&
    AdmissionVerify.verifyStarkClaimBinding admPinnedVk admHash admClaim admPinnedVk == true &&
    AdmissionVerify.verifyStarkClaimBinding admPinnedVk admHash admClaim admWrongVk == false &&
    AdmissionVerify.verifyStarkClaimBinding admPinnedVk admWrongHash admClaim admPinnedVk == false &&
    AdmissionVerify.verifyRecheckEd25519 admPinnedVk admWrongHash admClaim admCert == false &&
    AdmissionVerify.verifyRecheckEd25519 admPinnedVk admHash admClaim (admCert.take 63) == false &&
    match Format.admitImage admPol admProdVerifiers Format.AdmissionCache.empty admHash 0x10000000 admSignedImg with
    | .admittedVerified mod1 cache1 =>
      mod1.elfHash == admHash &&
      (match Format.admitImage admPol admRejectAll cache1 admHash 0x20000000 admSignedImg with
       | .admittedFromCache mod2 _ => mod2.elfHash == admHash && mod2.codeBase == 0x20000000
       | _ => false) &&
      Format.admitImage admPol admProdVerifiers Format.AdmissionCache.empty admHash 0x10000000 admBaseImg ==
        .rejected "unsigned .ixsip refused under production admission policy" &&
      Format.admitImage admPol admProdVerifiers Format.AdmissionCache.empty admHash 0x10000000 admFlippedImg ==
        .rejected "recheck certificate verification failed" &&
      Format.admitImage admPol admProdVerifiers Format.AdmissionCache.empty admHash 0x10000000 admStarkImg ==
        .rejected "STARK proof verification failed"
    | _ => false
  check "AdmissionVerify Ed25519 recheck admission + cache hit, Digest ABI & STARK/tamper/unsigned rejections"
    admVerifyOk

  let fastConstVerTrue : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => true, verifyStark := fun _ _ _ _ => false }
  let fastConstVerFalse : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => false, verifyStark := fun _ _ _ _ => false }
  check "NativeMonitor.admitImageFastConst matches Format.admitImage on accept, reject, unsigned & stark"
    (NativeMonitor.admitImageFastConst admPol true false Format.AdmissionCache.empty admHash 0x10000000 admSignedImg ==
       Format.admitImage admPol fastConstVerTrue Format.AdmissionCache.empty admHash 0x10000000 admSignedImg &&
     NativeMonitor.admitImageFastConst admPol false false Format.AdmissionCache.empty admHash 0x10000000 admSignedImg ==
       Format.admitImage admPol fastConstVerFalse Format.AdmissionCache.empty admHash 0x10000000 admSignedImg &&
     NativeMonitor.admitImageFastConst admPol true false Format.AdmissionCache.empty admHash 0x10000000 admBaseImg ==
       Format.admitImage admPol fastConstVerTrue Format.AdmissionCache.empty admHash 0x10000000 admBaseImg &&
     NativeMonitor.admitImageFastConst admPol false false Format.AdmissionCache.empty admHash 0x10000000 admStarkImg ==
       Format.admitImage admPol fastConstVerFalse Format.AdmissionCache.empty admHash 0x10000000 admStarkImg)

  -- 5. Pure-Ix Isolated DNS Resolver SIP (`IxOS.NetDnsActor`)
  let dnsNxPkt : ByteArray :=
    ByteArray.mk #[0x12, 0x34, 0x81, 0x83, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
  check "NetDnsActor wire codec A/AAAA/NXDOMAIN roundtrip & short/self-loop/mutual-loop/reserved-tag rejection"
    ((NetDnsActor.encodeDnsQueryWire 0x1234 "ixos.local" 1).isSome &&
     NetDnsActor.encodeDnsQueryWire 0x1234 "" 1 == none &&
     NetDnsActor.encodeDnsQueryWire 0x1234 "ixos..local" 1 == none &&
     NetDnsActor.decodeDnsRespWire NetDnsActor.validARespPacket 0x1234 1 ==
       .okA (Net.mkIpv4 127 0 0 42) 60 &&
     NetDnsActor.decodeDnsRespWire NetDnsActor.validAaaaRespPacket 0x2345 28 ==
       .okAAAA 0x20010DB8 0x85A30000 0x00008A2E 0x03707334 300 &&
     NetDnsActor.decodeDnsRespWire dnsNxPkt 0x1234 1 == .nxdomain &&
     NetDnsActor.decodeDnsRespWire (ByteArray.mk #[1, 2, 3]) 0x1234 1 == .badPacket &&
     NetDnsActor.decodeDnsRespWire NetDnsActor.selfPointerLoopPacket 0x1234 1 == .badPacket &&
     NetDnsActor.decodeDnsRespWire NetDnsActor.mutualPointerLoopPacket 0x1234 1 == .badPacket &&
     NetDnsActor.decodeDnsRespWire NetDnsActor.reservedTagPacket 0x1234 1 == .badPacket)

  let ixDnsE1 : NetDnsActor.IxDnsCacheEntry :=
    { name := "IxOS.Local", isV6 := false, ip4 := Net.mkIpv4 127 0 0 42,
      ip6a := 0, ip6b := 0, ip6c := 0, ip6d := 0, ttl := 60, expiresTick := 100 }
  let ixDnsE2 : NetDnsActor.IxDnsCacheEntry :=
    { name := "peer.local", isV6 := false, ip4 := Net.mkIpv4 127 0 0 43,
      ip6a := 0, ip6b := 0, ip6c := 0, ip6d := 0, ttl := 60, expiresTick := 100 }
  let ixCache0 := NetDnsActor.IxDnsCache.empty 1
  let ixCache1 := ixCache0.insertCap 10 ixDnsE1
  let ixCache2 := ixCache1.insertCap 10 ixDnsE2
  let dnsCtxHit : NetDnsActor.DnsResolverCtx :=
    { upstreamIp := Net.ipv4Loopback, upstreamPort := 15353, nextTxId := 1,
      tick := 20, hits := 0, misses := 0, rejectedLoops := 0, cache := ixCache1 }
  let dnsCacheHitStepOk :=
    match NetDnsActor.runPureDnsResolverActor (.waitClientReq dnsCtxHit)
            (.okObj (.resolveA "ixos.local") 0) with
    | .sendClient 1 (.okA ip4 ttl 1) _ => ip4 == Net.mkIpv4 127 0 0 42 && ttl == 60
    | _ => false
  let dnsQuitStepOk :=
    match NetDnsActor.runPureDnsResolverActor (.waitClientReq dnsCtxHit) (.okObj (.quit 0) 0) with
    | .sendClient 1 (.okUnit 0) (.waitClientSend _ true) =>
      match NetDnsActor.runPureDnsResolverActor (.waitClientSend dnsCtxHit true) (.okWord 0) with
      | .log 760 0 0 .afterQuitLog =>
        match NetDnsActor.runPureDnsResolverActor .afterQuitLog .init with
        | .exit 0 => true
        | _ => false
      | _ => false
    | _ => false
  check "NetDnsActor IxDnsCache case-insensitive hit, expiry miss, capacity bound, flush & actor hit/quit"
    ((ixCache1.lookupFresh 20 "ixos.local" false).map (·.ip4) == some (Net.mkIpv4 127 0 0 42) &&
     (ixCache1.lookupFresh 100 "ixos.local" false).isNone &&
     ixCache2.entries.length == 1 &&
     (ixCache1.flush.lookupFresh 20 "ixos.local" false).isNone &&
     dnsCacheHitStepOk && dnsQuitStepOk)

  -- 6. Pure-Ix Isolated AEAD + BLAKE3 Crypto Proxy SIP (`IxOS.NetCryptoActor`)
  let fastSealed := NetCryptoActor.aeadSealFast NetCrypto.rfc8439SunscreenKey
    NetCrypto.rfc8439SunscreenNonce NetCrypto.rfc8439SunscreenAad NetCrypto.rfc8439SunscreenPlaintext
  let fastBadTag := fastSealed.set (fastSealed.length - 1) (fastSealed[fastSealed.length - 1]! ^^^ 0x01)
  let seq0 := NetCryptoActor.seq64Zero
  let seq1 := NetCryptoActor.seq64Inc seq0
  let hdr0 := NetCryptoActor.encodeFrameHdr12 seq0 4
  let pt4 : List UInt8 := [0x49, 0x78, 0x4f, 0x53]
  let wireFrame0 := NetCryptoActor.aeadSealFast NetCryptoActor.sessionKeyS2C
    (NetCryptoActor.encodeNonce96Fast seq0) hdr0 pt4
  check "NetCryptoActor fast ChaCha20/Poly1305/AEAD Sunscreen vectors + tag-tamper & nonce-replay rejection"
    (NetCryptoActor.chacha20BlockFast NetCrypto.rfc8439BlockTestKey 1 NetCrypto.rfc8439BlockTestNonce ==
       NetCrypto.rfc8439BlockTestExpected &&
     NetCryptoActor.poly1305MacFast NetCrypto.rfc8439PolyTestOtk NetCrypto.rfc8439PolyTestMsg ==
       NetCrypto.rfc8439PolyTestExpected &&
     fastSealed == NetCrypto.rfc8439SunscreenCiphertext ++ NetCrypto.rfc8439SunscreenTag &&
     NetCryptoActor.aeadOpenFast NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439SunscreenNonce
       NetCrypto.rfc8439SunscreenAad fastSealed == some NetCrypto.rfc8439SunscreenPlaintext &&
     NetCryptoActor.aeadOpenFast NetCrypto.rfc8439SunscreenKey NetCrypto.rfc8439SunscreenNonce
       NetCrypto.rfc8439SunscreenAad fastBadTag == none &&
     NetCryptoActor.aeadOpenFast NetCryptoActor.sessionKeyS2C
       (NetCryptoActor.encodeNonce96Fast seq0) hdr0 wireFrame0 == some pt4 &&
     NetCryptoActor.aeadOpenFast NetCryptoActor.sessionKeyS2C
       (NetCryptoActor.encodeNonce96Fast seq1) hdr0 wireFrame0 == none)

  let cSess0 : NetCryptoActor.CryptoSession :=
    { connId := 1, netSockId := 10, txSeq := seq0, rxSeq := seq0,
      txKey := NetCryptoActor.sessionKeyC2S, rxKey := NetCryptoActor.sessionKeyS2C }
  let cCtx0 : NetCryptoActor.CryptoProxyCtx :=
    { NetCryptoActor.mkInitCtx with nextConnId := 2, sessionsActive := 1, conns := [cSess0] }
  let cryptoActorRxOk :=
    match NetCryptoActor.runPureCryptoProxyActor
            (.waitRecvResp cCtx0 10 (UInt64.ofNat wireFrame0.length) 0 false []
              (.frameBody 10 hdr0 seq0 4 (.appRecv 1 64)))
            (.okReply (.okBytes 0 (ByteArray.mk wireFrame0.toArray)) 0) with
    | .sendClient 1 (.okBytes 0 bs) (.waitClientSend cCtx1 false) =>
      bs.data.toList == pt4 && cCtx1.framesOpened == 1 &&
      (NetCryptoActor.findSession cCtx1.conns 1).map (·.rxSeq) == some seq1
    | _ => false
  let cryptoActorReplayOk :=
    match NetCryptoActor.runPureCryptoProxyActor
            (.waitRecvResp cCtx0 10 (UInt64.ofNat wireFrame0.length) 0 false []
              (.frameBody 10 hdr0 seq1 4 (.appRecv 1 64)))
            (.okReply (.okBytes 0 (ByteArray.mk wireFrame0.toArray)) 0) with
    | .sendClient 1 (.err 1) (.waitClientSend cCtxR false) => cCtxR.replayRejected == 1
    | _ => false
  let cryptoHashMismatchOk :=
    match NetCryptoActor.runPureCryptoProxyActor
            (.waitCloseResp NetCryptoActor.mkInitCtx
              (.afterFetchClose 3 (List.replicate 32 0) [ByteArray.mk #[1, 2, 3]]))
            (.okReply (.okUnit 0) 0) with
    | .sendClient 1 (.err 13) _ => true
    | _ => false
  let cryptoQuitOk :=
    match NetCryptoActor.runPureCryptoProxyActor (.waitClientReq NetCryptoActor.mkInitCtx)
            (.okObj (.quit 0) 0) with
    | .sendClient 1 (.okUnit 0) (.waitClientSend _ true) =>
      match NetCryptoActor.runPureCryptoProxyActor (.waitClientSend NetCryptoActor.mkInitCtx true)
              (.okWord 0) with
      | .log 780 0 0 .afterQuitLog =>
        match NetCryptoActor.runPureCryptoProxyActor .afterQuitLog .init with
        | .exit 0 => true
        | _ => false
      | _ => false
    | _ => false
  let cryptoActorRxBufRemOk :=
    match NetCryptoActor.runPureCryptoProxyActor
            (.waitRecvResp cCtx0 10 (UInt64.ofNat wireFrame0.length) 0 false []
              (.frameBody 10 hdr0 seq0 4 (.appRecv 1 2)))
            (.okReply (.okBytes 0 (ByteArray.mk wireFrame0.toArray)) 0) with
    | .sendClient 1 (.okBytes 0 bs1) (.waitClientSend cCtxMid false) =>
      bs1.data.toList == [0x49, 0x78] &&
      (NetCryptoActor.findSession cCtxMid.conns 1).map (·.rxPending) == some [0x4f, 0x53] &&
      match NetCryptoActor.runPureCryptoProxyActor
              (.waitClientReq cCtxMid) (.okObj (.recv 1 64) 0) with
      | .sendClient 1 (.okBytes 0 bs2) (.waitClientSend cCtxDone false) =>
        bs2.data.toList == [0x4f, 0x53] &&
        (NetCryptoActor.findSession cCtxDone.conns 1).map (·.rxPending) == some []
      | _ => false
    | _ => false
  check "NetCryptoActor monotonic rxSeq step, buffered rxPending remainder, replay refusal (err 1), BLAKE3 hash-pin refusal (err 13) & quit"
    (cryptoActorRxOk && cryptoActorRxBufRemOk && cryptoActorReplayOk && cryptoHashMismatchOk && cryptoQuitOk)

  -- 7. Pure-Ix Zero-IoCap Virtual Network Switch SIP (`IxOS.NetVirtActor`)
  let vSt0 := NetVirtActor.initVirtNetState 10 11
  let vRootCap : NetVirtActor.VirtCapSlot :=
    { id := 1, isRoot := true, reqCid := 10, respCid := 11,
      allowMask := Net.capMaskLoopbackDual, portMin := 1, portMax := 65535,
      maxSockets := 32, activeSockets := 0 }
  let vEscRespOk :=
    match NetVirtActor.virtStepReq vSt0 1 (.mintCap (Net.capMaskLoopbackDual ||| Net.capExternal) 1 65535 32) with
    | .reply st' (.err 1) => st'.totalOps == 1
    | _ => false
  check "NetVirtActor address confinement (blocks 8.8.8.8 & ::ffff:8.8.8.8, allows ::1) & mintCap non-amplification"
    (NetVirtActor.virtCapAllowsAddr4 vRootCap Net.ipv4Loopback == true &&
     NetVirtActor.virtCapAllowsAddr4 vRootCap (Net.mkIpv4 8 8 8 8) == false &&
     NetVirtActor.virtCapAllowsAddr6 vRootCap 0 0 0 1 == true &&
     NetVirtActor.virtCapAllowsAddr6 vRootCap 0 0 0xFFFF (Net.mkIpv4 8 8 8 8) == false &&
     NetVirtActor.virtMintNonAmplifying vRootCap Net.capTcpConnect 8080 8080 4 == true &&
     NetVirtActor.virtMintNonAmplifying vRootCap (Net.capMaskLoopbackDual ||| Net.capExternal) 1 65535 32 == false &&
     NetVirtActor.virtMintNonAmplifying vRootCap Net.capTcpConnect 1 65535 33 == false &&
     vEscRespOk)

  let vUdpPayload := "Pure-Ix-Virt-UDP!".toByteArray
  let vTcpPayload := "Pure-Ix-Virt-TCP-Stream!".toByteArray
  let vUdpOk :=
    match NetVirtActor.virtStepReq vSt0 1 (.udpBind Net.ipv4Loopback 0) with
    | .reply s1 (.okSocket sockA _ portA) =>
      match NetVirtActor.virtStepReq s1 1 (.udpBind Net.ipv4Loopback 0) with
      | .reply s2 (.okSocket sockB _ portB) =>
        match NetVirtActor.virtStepReq s2 1 (.udpSendTo sockA Net.ipv4Loopback portB vUdpPayload) with
        | .reply s3 (.okSent n) =>
          match NetVirtActor.virtStepReq s3 1 (.udpRecvFrom sockB Net.maxNetChunkBytes) with
          | .reply s4 (.okDatagram srcIp srcPort dg) =>
            let sClean := NetVirtActor.virtCloseOwnerSockets s4 1
            n == UInt64.ofNat vUdpPayload.size &&
            srcIp == Net.ipv4Loopback && srcPort == portA && dg == vUdpPayload &&
            sClean.socks.isEmpty
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  let vTcpOk :=
    match NetVirtActor.virtStepReq vSt0 1 (.tcpListen Net.ipv4Loopback 0 8) with
    | .reply s1 (.okSocket lSock _ lPort) =>
      match NetVirtActor.virtStepReq s1 1 (.tcpConnect Net.ipv4Loopback lPort) with
      | .reply s2 (.okSocket cSock _ cPort) =>
        match NetVirtActor.virtStepReq s2 1 (.tcpAccept lSock) with
        | .reply s3 (.okAccept aSock _ aPort) =>
          match NetVirtActor.virtStepReq s3 1 (.send cSock 0 vTcpPayload) with
          | .reply s4 (.okSent n) =>
            match NetVirtActor.virtStepReq s4 1 (.recv aSock Net.maxNetChunkBytes 0) with
            | .reply _ (.okBytes 0 got) =>
              aPort == cPort && n == UInt64.ofNat vTcpPayload.size && got == vTcpPayload
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  let vTcpBackpressureOk :=
    let fullChunk := ByteArray.mk (Array.replicate 4096 0x41)
    let fullQ : List ByteArray := [fullChunk, fullChunk, fullChunk, fullChunk] -- 16384B = maxTcpRxBytes
    let cSock : NetVirtActor.VirtSock :=
      { sockId := 1, ownerCapId := 1, kind := .tcpConn 2 false [] false }
    let sSock : NetVirtActor.VirtSock :=
      { sockId := 2, ownerCapId := 1, kind := .tcpConn 1 false fullQ false }
    let bpSt : NetVirtActor.VirtNetState :=
      { caps := [vRootCap], socks := [cSock, sSock], nextCapId := 2,
        nextSockId := 3, nextEphemPort := 40000, totalOps := 0 }
    match NetVirtActor.virtStepReq bpSt 1 (.send 1 0 (ByteArray.mk #[0x42])) with
    | .reply st' (.err e) =>
      let rxUnchanged := match st'.socks with
        | [_, { sockId := 2, kind := .tcpConn 1 false rxQ false, .. }] => rxQ == fullQ
        | _ => false
      e == Net.errAgain && rxUnchanged && st'.totalOps == 1
    | _ => false
  check "NetVirtActor pure-Ix loopback UDP & TCP connect/accept/send/recv roundtrips, rxQueue backpressure + owner cleanup"
    (vUdpOk && vTcpOk && vTcpBackpressureOk)

  -- 8. Stage-2C Shell Networking Boot Compatibility, Streaming BLAKE3 & DNS Codec (`IxOS.Shell`)
  let shNoNetOk :=
    match Shell.runShellActor (.boot (.waitExt 2 3 0)) (.okWord 3) with
    | .openChan _ 8 (.boot (.waitCatReq 2 3 0 0 false 0)) => true
    | _ => false
  let shWithNetOk :=
    match Shell.runShellActor (.boot (.waitExt 2 3 0))
            (.okWord (((7 : UInt64) <<< 32) ||| ((8 : UInt64) <<< 16) ||| 15)) with
    | .openChan _ 8 (.boot (.waitCatReq 2 3 7 8 true 0)) => true
    | _ => false
  let shB3Chunked := Shell.streamB3Finalize
    (Shell.streamB3Feed
      (Shell.streamB3Feed
        (Shell.streamB3Feed Shell.StreamB3.empty (off1025.take 500))
        ((off1025.drop 500).take 524))
      (off1025.drop 1024))
  let shB3Expected := Abi.Hash256.mk8
    0xd00278ae 0x47eb27b3 0x4faecf67 0xb4fe263f
    0x82d54129 0x16c1ffd9 0x7c8cb7fb 0x814b8444
  check "IxOS.Shell Stage 2C boot ext-chans, unified ABI/catalog (51 entries), chunked StreamB3 1025B & DNS wire codec parity"
    (shNoNetOk && shWithNetOk &&
     Abi.capStreamNetSrc == 16 && Abi.capStreamNetSink == 17 &&
     Abi.ixNetStreamSrcAddr.h1 == 0x0000a801 && Abi.ixNetStreamSinkAddr.h1 == 0x0000a801 &&
     Abi.ixDnsResolverAddr.h1 == 0x0000a802 && Abi.ixVirtNetAddr.h1 == 0x0000a802 &&
     Shell.seedCatalog.length == 51 &&
     Shell.isStreamCapKind Abi.capFsActorDyn == false &&
     Shell.isStreamCapKind Abi.capFsActorPair == false &&
     Shell.isStreamCapKind Abi.capStreamNetSrc == true &&
     Shell.isStreamCapKind Abi.capStreamNetSink == true &&
     Abi.Hash256.eq shB3Chunked shB3Expected == true &&
     Shell.shellEncodeDnsQueryA 0x4958 "ixos.local" ==
       NetDnsActor.encodeDnsQueryWire 0x4958 "ixos.local" NetDnsActor.dnsQtypeA &&
     Shell.shellDecodeDnsRespA NetDnsActor.selfPointerLoopPacket 0x1234 == .badPacket &&
     Shell.shellDecodeDnsRespA NetDnsActor.validARespPacket 0x1234 ==
       .okA (Net.mkIpv4 127 0 0 42) 60)

  IO.println "ALL IXOS STAGE 2C/2D CRYPTO, HANDSHAKE, ADMISSION & PURE-IX SERVICE TESTS PASSED!"

private def strContains (haystack needle : String) : Bool :=
  Stream.listContains needle.toByteArray.data.toList haystack.toByteArray.data.toList

def runGpuTests : IO Unit := do
  -- 1. Monitor GPU capability (`grantGpuDevice`, `pinSlabForGpu`, `unpinSlabFromGpu`) &
  --    zero-DMA-UAF lifecycle under client kill and driver exit/kill.
  let gpuAddr := Digest.ofNats 0x69 0x58 0x47 0x50
  let gpuEntry : EntrySpec :=
    { targetAddr := gpuAddr
      textOffset := 0
      kind := .actor
      params := []
      retType := typePacket }
  let gpuMod : CodeModule :=
    { id := 0, elfHash := Digest.ofNats 0x69 0x58 0x01 0x02,
      envRoot := Digest.ofNats 1 2 3 4, targetAddr := gpuAddr,
      codeBase := 0xFFFFFFFFC0004000, textSize := 4096,
      ring0Admitted := true, entries := [gpuEntry] }
  let totalSlabs : Nat := 8
  let gSt0 := MonitorState.init 2 (MemPool.mkUniform 0xFFFF880000000000 65536 totalSlabs totalSlabs)
  let (gSt1, rAdm) := gSt0.step (.admitCode gpuMod)
  let (gSt2, rSp0) := gSt1.step (.spawnSip 0 1000 0xFFFF880000100000 4096) -- SIP 0: GPU driver
  let (gSt3, rSp1) := gSt2.step (.spawnSip 0 1000 0xFFFF880000200000 4096) -- SIP 1: client A
  let (gSt4, rSp2) := gSt3.step (.spawnSip 0 1000 0xFFFF880000300000 4096) -- SIP 2: rogue
  check "GPU monitor setup: admit module and spawn driver (0), client A (1), rogue (2)"
    (rAdm == .codeAdmitted 0 false &&
     rSp0 == .sipSpawned 0 && rSp1 == .sipSpawned 1 && rSp2 == .sipSpawned 2 &&
     gSt4.gpuHolder == none)

  -- Driver SIP 0 allocates slab 0 and client SIP 1 allocates slab 1; BEFORE any `gpuHolder`
  -- is registered, both SIP 0 and SIP 1 calling `pinSlabForGpu` fail closed.
  let (gSt5a, rAlloc0) := gSt4.step (.allocSlab 0 4)
  let (gSt5, rAlloc1) := gSt5a.step (.allocSlab 1 6)
  let (gSt5NoGpu0, rPinNoGpu0) := gSt5.step (.pinSlabForGpu 0 0 42)
  let (gSt5NoGpu1, rPinNoGpu1) := gSt5.step (.pinSlabForGpu 1 1 42)
  check "pinSlabForGpu rejected fail-closed when no gpuHolder is registered"
    (rAlloc0 == .slabAllocated 0 && rAlloc1 == .slabAllocated 1 &&
     rPinNoGpu0 == .rejected "caller does not hold gpu device capability" && gSt5NoGpu0 == gSt5 &&
     rPinNoGpu1 == .rejected "caller does not hold gpu device capability" && gSt5NoGpu1 == gSt5 &&
     (gSt5.mem.findSlab? 0).map (·.owner) == some (.sipPrivate 0 4) &&
     (gSt5.mem.findSlab? 1).map (·.owner) == some (.sipPrivate 1 6))

  -- Unique `grantGpuDevice`: SIP 0 succeeds (`gpuHolder = some 0`), second grant to SIP 1 fails closed.
  let (gSt6, rGrant0) := gSt5.step (.grantGpuDevice 0)
  let (gSt6Dup, rGrant1) := gSt6.step (.grantGpuDevice 1)
  check "grantGpuDevice unique: SIP 0 granted, second grantGpuDevice 1 rejected fail-closed"
    (rGrant0 == .ok && gSt6.gpuHolder == some 0 &&
     rGrant1 == .rejected "gpu device capability already held or sip not live" &&
     gSt6Dup == gSt6)

  -- Non-`gpuHolder` SIP 1 (even on its own slab 1) and rogue SIP 2 are rejected fail-closed;
  -- `gpuHolder` SIP 0 cannot pin SIP 1's slab 1, and SUCCEEDS pinning its own slab 0 -> `.gpuDma 0 4 42`.
  let (gSt6NonH1, rPinNonH1) := gSt6.step (.pinSlabForGpu 1 1 42)
  let (gSt6NonH2, rPinNonH2) := gSt6.step (.pinSlabForGpu 2 0 42)
  let (gSt6WrongOwn, rPinWrongOwn) := gSt6.step (.pinSlabForGpu 0 1 42)
  let (gSt7, rPin0) := gSt6.step (.pinSlabForGpu 0 0 42)
  let (gSt7Free, rFreePinned) := gSt7.step (.freeSlab 0 0)
  let (gSt7Rogue, rRogueUnpin) := gSt7.step (.unpinSlabFromGpu 2 0 42)
  let (gSt7BadJob, rBadJobUnpin) := gSt7.step (.unpinSlabFromGpu 0 0 99)
  check "pinSlabForGpu enforces gpuHolder + exclusive ownership; .gpuDma 0 4 42 non-writable; rogue/wrong-job unpins rejected"
    (rPinNonH1 == .rejected "caller does not hold gpu device capability" && gSt6NonH1 == gSt6 &&
     rPinNonH2 == .rejected "caller does not hold gpu device capability" && gSt6NonH2 == gSt6 &&
     rPinWrongOwn == .rejected "slab not exclusively owned by gpu driver" && gSt6WrongOwn == gSt6 &&
     rPin0 == .ok &&
     (gSt7.mem.findSlab? 0).map (·.owner) == some (.gpuDma 0 4 42) &&
     (gSt7.mem.findSlab? 0).map (·.writableBy 0) == some false &&
     (gSt7.mem.findSlab? 0).map (·.writableBy 1) == some false &&
     (gSt7.mem.findSlab? 0).map (·.writableBy 2) == some false &&
     rFreePinned == .rejected "slab not empty or not owned by sip" && gSt7Free == gSt7 &&
     rRogueUnpin == .rejected "caller does not hold gpu device capability" && gSt7Rogue == gSt7 &&
     rBadJobUnpin == .rejected "gpu dma job mismatch" && gSt7BadJob == gSt7)

  -- Live-owner `unpinSlabFromGpu` restores `.sipPrivate 0 4` with CPU write access, and
  -- `MemPool.unpinSlabFromGpu` with `ownerLive = false` reclaims a dead owner's `.gpuDma` slab straight to `.free`.
  let (gSt8, rUnpinLive) := gSt7.step (.unpinSlabFromGpu 0 0 42)
  let deadUnpinOk :=
    match gSt7.mem.unpinSlabFromGpu 0 42 false with
    | some (0, memDead) => (memDead.findSlab? 0).map (·.owner) == some .free
    | _ => false
  check "unpinSlabFromGpu restores .sipPrivate 0 4 for live owner and reclaims to .free for dead owner"
    (rUnpinLive == .ok &&
     (gSt8.mem.findSlab? 0).map (·.owner) == some (.sipPrivate 0 4) &&
     (gSt8.mem.findSlab? 0).map (·.writableBy 0) == some true &&
     deadUnpinOk)

  -- Driver re-pins slab 0 under job 77 and exits (`exitSip 0 0`) -> `gpuHolder = none` AND
  -- slab 0 automatically returns to `.free` while peer SIP 1's unpinned slab 1 remains intact!
  let (gSt9, rPin77) := gSt8.step (.pinSlabForGpu 0 0 77)
  let (gSt10, rExitDrv) := gSt9.step (.exitSip 0 0)
  check "driver exitSip revokes gpuHolder=none and reclaims pinned slab 0 to .free without disturbing peer SIP 1"
    (rPin77 == .ok && (gSt9.mem.findSlab? 0).map (·.owner) == some (.gpuDma 0 4 77) &&
     rExitDrv == .ok && gSt10.gpuHolder == none &&
     (gSt10.mem.findSlab? 0).map (·.owner) == some .free &&
     (gSt10.mem.findSlab? 1).map (·.owner) == some (.sipPrivate 1 6))

  -- Also exercise `gpuDevice_revoked_on_kill`: re-grant to SIP 2, SIP 2 allocates & pins slab 0,
  -- kill SIP 2 -> `gpuHolder = none` + slab 0 reclaimed; exit SIP 1 -> 100% slab conservation.
  let (gSt11, rGrant2) := gSt10.step (.grantGpuDevice 2)
  let (gSt12, rAlloc2) := gSt11.step (.allocSlab 2 5)
  let (gSt13, rPin88)  := gSt12.step (.pinSlabForGpu 2 0 88)
  let (gSt14, rKill2)  := gSt13.step (.killSip 2 .monitorKill)
  let (gSt15, rExit1)  := gSt14.step (.exitSip 1 0)
  check "killSip on gpuHolder revokes gpuHolder=none and reclaims .gpuDma slab with 100% conservation"
    (rGrant2 == .ok && gSt11.gpuHolder == some 2 &&
     rAlloc2 == .slabAllocated 0 && rPin88 == .ok &&
     (gSt13.mem.findSlab? 0).map (·.owner) == some (.gpuDma 2 5 88) &&
     rKill2 == .ok && gSt14.gpuHolder == none &&
     (gSt14.mem.findSlab? 0).map (·.owner) == some .free &&
     rExit1 == .ok &&
     gSt15.mem.freeSlabCount == totalSlabs && gSt15.mem.slabs.length == totalSlabs &&
     gSt15.mem.arenas.isEmpty)

  -- 2. `IxOS.GpuIR` codec, validator, & deterministic reference execution.
  let encVec := GpuIR.encodeKernel GpuIR.vecAddKernel
  let encSax := GpuIR.encodeKernel GpuIR.saxpyKernel
  let encBb  := GpuIR.encodeKernel GpuIR.babyBearAddKernel
  check "IxOS.GpuIR encodeKernel/decodeKernel lossless roundtrip for vecAdd, saxpy, babyBearAdd"
    (encVec.size == 16 + 8 * GpuIR.vecAddKernel.instrs.length &&
     encSax.size == 16 + 8 * GpuIR.saxpyKernel.instrs.length &&
     encBb.size == 16 + 8 * GpuIR.babyBearAddKernel.instrs.length &&
     GpuIR.decodeKernel encVec == some GpuIR.vecAddKernel &&
     GpuIR.decodeKernel encSax == some GpuIR.saxpyKernel &&
     GpuIR.decodeKernel encBb  == some GpuIR.babyBearAddKernel)

  -- Adversarial `decodeKernel` fixtures: truncated, trailing, bad magic, bad version, bad opcode.
  let truncHdr := encVec.extract 0 15
  let truncBody := encVec.extract 0 (encVec.size - 1)
  let trailing := encVec ++ ByteArray.mk #[0]
  let badMagic := encVec.set! 0 0x00
  let badVer   := encVec.set! 4 0x02
  let badOp    := encVec.set! 16 0xFF
  check "IxOS.GpuIR decodeKernel rejects truncated, trailing, bad-magic, bad-version, and bad-opcode bytes"
    (GpuIR.decodeKernel truncHdr == none &&
     GpuIR.decodeKernel truncBody == none &&
     GpuIR.decodeKernel trailing == none &&
     GpuIR.decodeKernel badMagic == none &&
     GpuIR.decodeKernel badVer == none &&
     GpuIR.decodeKernel badOp == none)

  check "IxOS.GpuIR validateKernel accepts vecAdd/saxpy/babyBearAdd and rejects badRoWriteKernel"
    (GpuIR.validateKernel GpuIR.vecAddKernel == true &&
     GpuIR.validateKernel GpuIR.saxpyKernel == true &&
     GpuIR.validateKernel GpuIR.babyBearAddKernel == true &&
     GpuIR.validateKernel GpuIR.badRoWriteKernel == false)

  -- Deterministic `execGrid`: vecAdd (including u32 wrap), saxpy, and babyBearAdd (including mod wrap),
  -- asserting RO input buffers remain bit-identical.
  let vaA : List UInt32 := [10, 20, 30, 0xFFFFFFFE]
  let vaB : List UInt32 := [1, 2, 3, 5]
  let vaOut0 : List UInt32 := [0, 0, 0, 0]
  let vaMem := GpuIR.execGrid GpuIR.vecAddKernel 64 [4] [vaA, vaB, vaOut0]
  check "IxOS.GpuIR execGrid vecAdd produces exact u32 output and preserves RO buffers"
    (vaMem == [vaA, vaB, [11, 22, 33, 3]])

  let sxX : List UInt32 := [1, 2, 3, 4]
  let sxY : List UInt32 := [10, 20, 30, 40]
  let sxOut0 : List UInt32 := [0, 0, 0, 0]
  let sxMem := GpuIR.execGrid GpuIR.saxpyKernel 64 [4, 7] [sxX, sxY, sxOut0]
  check "IxOS.GpuIR execGrid saxpy produces exact alpha*x+y output and preserves RO buffers"
    (sxMem == [sxX, sxY, [17, 34, 51, 68]])

  let bbA : List UInt32 := [0, 100, 0x78000000, 0x78000000]
  let bbB : List UInt32 := [0, 200, 1, 0x78000000]
  let bbOut0 : List UInt32 := [0, 0, 0, 0]
  let bbMem := GpuIR.execGrid GpuIR.babyBearAddKernel 64 [4] [bbA, bbB, bbOut0]
  check "IxOS.GpuIR execGrid babyBearAdd wraps 0x78000000 + 1 == 0 (mod 0x78000001) and preserves RO buffers"
    (bbMem == [bbA, bbB, [0, 300, 0, 0x77FFFFFF]])

  -- 3. Multi-vendor codegen (`IxOS.GpuSpirv`, `IxOS.GpuPtx`, `IxOS.GpuAmd`).
  let kernels : List GpuIR.GpuKernel :=
    [GpuIR.vecAddKernel, GpuIR.saxpyKernel, GpuIR.babyBearAddKernel]
  check "IxOS.GpuSpirv emits valid SPIR-V 1.3 header [0x07230203, 0x00010300, 0x49584750] and exact 4*words size"
    (kernels.all fun k =>
      let ws := GpuSpirv.emitSpirvWords k
      let bs := GpuSpirv.emitSpirvBytes k
      ws.take 3 == [0x07230203, 0x00010300, 0x49584750] &&
      bs.size == 4 * ws.length &&
      bs.get! 0 == 0x03 && bs.get! 1 == 0x02 && bs.get! 2 == 0x23 && bs.get! 3 == 0x07)

  check "IxOS.GpuPtx emits PTX 8.0 with .visible .entry ix_kernel, ld.global.u32, and st.global.u32"
    (kernels.all fun k =>
      let ptx := GpuPtx.emitPtx k
      ptx.startsWith ".version 8.0\n" &&
      strContains ptx ".visible .entry ix_kernel" &&
      strContains ptx "ld.global.u32" &&
      strContains ptx "st.global.u32")

  let aqlPkt := GpuAmd.mkAqlDispatchPacket
    (workgroupSizeX := 64)
    (gridSizeX := 256)
    (kernelObject := 0x00007F0012340000)
    (kernargAddress := 0x00007F0056780000)
    (completionSignal := 0x00007F009ABC0000)
    (barrier := true)
  let aqlBytes := GpuAmd.encodeAqlPacket aqlPkt
  check "IxOS.GpuAmd encodeAqlPacket is exact 64 bytes, roundtrips, and rejects wrong-sized packets"
    (aqlBytes.size == 64 &&
     GpuAmd.decodeAqlPacket aqlBytes == some aqlPkt &&
     GpuAmd.decodeAqlPacket (aqlBytes.extract 0 63) == none &&
     GpuAmd.decodeAqlPacket (aqlBytes ++ ByteArray.mk #[0]) == none)

  check "IxOS.GpuAmd emitAmdgcnIr starts with amdgcn-amd-amdhsa triple and defines @ix_kernel"
    (kernels.all fun k =>
      let ir := GpuAmd.emitAmdgcnIr k
      ir.startsWith "target triple = \"amdgcn-amd-amdhsa\"\n" &&
      strContains ir "define amdgpu_kernel void @ix_kernel")

  -- 4. `IxOS.Gpu` pure-Ix client library codecs, bytecode parity, and `runGpuActor` driver.
  let sampleU32s : List UInt64 := [0, 1, 42, 0x78000000, 0xFFFFFFFF]
  let roundtripped := Gpu.decodeU32LeList (Gpu.encodeU32LeList sampleU32s)
  check "IxOS.Gpu decodeU32LeList/encodeU32LeList exact roundtrip on edge u32 values"
    (roundtripped == sampleU32s &&
     Gpu.u32ListEq roundtripped sampleU32s &&
     Gpu.decodeU32LeList (Gpu.encodeU32LeList []) == [])

  check "IxOS.Gpu zero-NatLib prebuilt bytecodes match GpuIR.encodeKernel bit-for-bit"
    (Gpu.vecAddBytecode == GpuIR.encodeKernel GpuIR.vecAddKernel &&
     Gpu.saxpyBytecode == GpuIR.encodeKernel GpuIR.saxpyKernel &&
     Gpu.babyBearAddBytecode == GpuIR.encodeKernel GpuIR.babyBearAddKernel &&
     Gpu.badRoWriteBytecode == GpuIR.encodeKernel GpuIR.badRoWriteKernel)

  -- Exercise `Gpu.runGpuActor` on both root (`sendFrozen`/`recv`) and sub-context (`sendChan`/`recvChan`).
  let testHandler : Gpu.GpuCap → Gpu.GpuClientEvent → Gpu.GpuAction Gpu.GpuCap := fun cap ev =>
    match ev with
    | .start => .rpc cap Gpu.GpuCap.getInfoReq cap
    | .reply (.okUnit v) _ => .exit v
    | _ => .exit 99
  let rootS1 := Gpu.runGpuActor Gpu.GpuCap.root testHandler .init .init
  let rootOk :=
    match rootS1 with
    | .sendFrozen 0 _ st1 =>
      match Gpu.runGpuActor Gpu.GpuCap.root testHandler st1 (.okWord 0) with
      | .recv 1 st2 =>
        match Gpu.runGpuActor Gpu.GpuCap.root testHandler st2 (.okReply (.okUnit 7) 0) with
        | .exit 7 => true
        | _ => false
      | _ => false
    | _ => false
  let subCap := Gpu.GpuCap.ofSubCtx 5 6
  let subS1 := Gpu.runGpuActor subCap testHandler .init .init
  let subOk :=
    match subS1 with
    | .sendChan 5 _ _ st1 =>
      match Gpu.runGpuActor subCap testHandler st1 (.okWord 0) with
      | .recvChan 6 _ 4 st2 =>
        match Gpu.runGpuActor subCap testHandler st2 (.okReply (.okUnit 11) 0) with
        | .exit 11 => true
        | _ => false
      | _ => false
    | _ => false
  check "IxOS.Gpu runGpuActor drives root (sendFrozen/recv) and sub-context (sendChan/recvChan) RPCs"
    (rootOk && subOk)

  IO.println "ALL IXOS GPU TESTS PASSED!"

def runGpuStage2Tests : IO Unit := do
  -- 1. `IxOS.GpuQueue` lifecycle, pinning, monotonic fences, sub-context attenuation & revocation.
  let q0 := GpuQueue.GpuQueueState.init 4096
  let (q1, qrB0) := q0.step (.allocBuf 0 256 true)   -- buf 0: RO 256B
  let (q2, qrB1) := q1.step (.allocBuf 0 256 false)  -- buf 1: RW 256B
  let (q3, qrB2) := q2.step (.allocBuf 0 256 false)  -- buf 2: RW 256B
  let (q3BadProg, qrBadProg) := q3.step (.createProg 0 GpuIR.badRoWriteKernel)
  let (q4, qrProg0) := q3.step (.createProg 0 GpuIR.vecAddKernel)
  check "GpuQueue allocates RO/RW buffers, rejects badRoWriteKernel, and admits vecAddKernel"
    (qrB0 == .okBuf 0 && qrB1 == .okBuf 1 && qrB2 == .okBuf 2 &&
     (q3.findCtx? 0).map (·.usedBytes) == some 768 &&
     qrBadProg == .rejected "invalid GPU kernel" && q3BadProg == q3 &&
     qrProg0 == .okProg 0)

  -- Adversarial RO writes fail closed with zero state change.
  let (q4RoFill, qrRoFill) := q4.step (.submitBatch 0 [.fillBuf 0 0 64 0xDEADBEEF])
  let (q4RoCopy, qrRoCopy) := q4.step (.submitBatch 0 [.copyBuf 1 0 0 0 64])
  let (q4RoDisp, qrRoDisp) := q4.step (.submitBatch 0 [.dispatch 0 64 [1, 2, 0]])
  check "GpuQueue rejects RO writes via fillBuf, copyBuf, and RW kernel binding"
    (qrRoFill == .rejected "invalid command in batch" && q4RoFill == q4 &&
     qrRoCopy == .rejected "invalid command in batch" && q4RoCopy == q4 &&
     qrRoDisp == .rejected "invalid command in batch" && q4RoDisp == q4)

  -- Multi-command batch (`fillBuf` + `copyBuf` + `dispatch` + `barrier`) -> monotonic fence seqVal = 1.
  let multiBatch : List GpuQueue.GpuCmd :=
    [ .fillBuf 1 0 256 0x11223344
    , .copyBuf 0 2 0 0 256
    , .dispatch 0 64 [0, 1, 2]
    , .barrier ]
  let (q5, qrF0) := q4.step (.submitBatch 0 multiBatch)
  check "GpuQueue multi-command batch (fillBuf+copyBuf+dispatch+barrier) returns monotonic seqVal = 1"
    (qrF0 == .okFence 0 1 && q5.timelineSeq == 1 &&
     (q5.findFence? 0).map (·.state) == some .pending &&
     (q5.findBuf? 0).map (·.pinnedCount) == some 2 &&
     (q5.findBuf? 1).map (·.pinnedCount) == some 2 &&
     (q5.findBuf? 2).map (·.pinnedCount) == some 2)

  -- In-flight `freeBuf` fails closed while fence 0 is pending (zero GPU VRAM UAF).
  let (q5Free0, qrFree0) := q5.step (.freeBuf 0 0)
  let (q5Free1, qrFree1) := q5.step (.freeBuf 0 1)
  let (q5Free2, qrFree2) := q5.step (.freeBuf 0 2)
  check "GpuQueue rejects in-flight freeBuf on all pinned buffers while fence 0 is pending"
    (qrFree0 == .rejected "buffer pinned by in-flight batch" && q5Free0 == q5 &&
     qrFree1 == .rejected "buffer pinned by in-flight batch" && q5Free1 == q5 &&
     qrFree2 == .rejected "buffer pinned by in-flight batch" && q5Free2 == q5)

  -- Mint attenuated sub-contexts, verify parent quota deduction, sibling quota amplification
  -- refusal, flag escalation refusal, and cross-context `freeBuf` & `submitBatch` refusal.
  let (q5QuotaOvf, qrQuotaOvf) := q5.step (.mintSubCtx 0 4000 3)
  let (q5FlagSup, qrFlagSup) := q5.step (.mintSubCtx 0 1024 15)
  let (q6, qrSub1) := q5.step (.mintSubCtx 0 1024 (GpuQueue.ctxFlagCompute + GpuQueue.ctxFlagAlloc))
  let (q7, qrSub2) := q6.step (.mintSubCtx 0 512 (GpuQueue.ctxFlagAlloc + GpuQueue.ctxFlagMint))
  -- Sibling quota amplification check: ctx 0 now has quotaBytes = 2560 (used = 768, rem = 1792),
  -- so requesting 2000B MUST fail closed even though 768 + 2000 <= original 4096!
  let (q7QuotaAmp, qrQuotaAmp) := q7.step (.mintSubCtx 0 2000 3)
  let (q7NoComp, qrNoComp) := q7.step (.createProg 2 GpuIR.vecAddKernel)
  let (q7Sub1Mint, qrSub1Mint) := q7.step (.mintSubCtx 1 256 3)
  let (q7Sub2Esc, qrSub2Esc) := q7.step (.mintSubCtx 2 256 GpuQueue.ctxFlagsAll)
  let (q7XFree, qrXFree) := q7.step (.freeBuf 1 0)
  let (q7XSub, qrXSub) := q7.step (.submitBatch 1 [.fillBuf 1 0 64 0x42])
  check "GpuQueue sub-context attenuation, parent quota deduction & non-amplification, flag & cross-context isolation"
    (qrQuotaOvf == .rejected "sub-context quota exceeds parent remaining quota" && q5QuotaOvf == q5 &&
     qrFlagSup == .rejected "sub-context flag amplification refused" && q5FlagSup == q5 &&
     qrSub1 == .okCtx 1 &&
     (q6.findCtx? 0).map (·.quotaBytes) == some 3072 &&
     (q6.findCtx? 1).map (fun c =>
       c.quotaBytes == 1024 && c.flags == 3 && GpuQueue.flagsSubset c.flags 7) == some true &&
     GpuQueue.totalQuotaBytes q6.ctxs == 4096 &&
     qrSub2 == .okCtx 2 &&
     (q7.findCtx? 0).map (·.quotaBytes) == some 2560 &&
     (q7.findCtx? 2).map (·.quotaBytes) == some 512 &&
     GpuQueue.totalQuotaBytes q7.ctxs == 4096 &&
     qrQuotaAmp == .rejected "sub-context quota exceeds parent remaining quota" && q7QuotaAmp == q7 &&
     qrNoComp == .rejected "missing compute flag" && q7NoComp == q7 &&
     qrSub1Mint == .rejected "missing mint flag" && q7Sub1Mint == q7 &&
     qrSub2Esc == .rejected "sub-context flag amplification refused" && q7Sub2Esc == q7 &&
     qrXFree == .rejected "buffer not owned by context" && q7XFree == q7 &&
     qrXSub == .rejected "invalid command in batch" && q7XSub == q7)

  -- Sub-context 1 executes its own batch -> strictly monotonic timeline seqVal = 2, then
  -- `revokeCtx 1` restores its 1024B quota to parent ctx 0 (`2560 -> 3584`, total = 4096).
  let (q8, qrSubBuf) := q7.step (.allocBuf 1 128 false)
  let (q9, qrF1) := q8.step (.submitBatch 1 [.fillBuf 3 0 128 0x55AA55AA])
  let (q10, qrRetF1) := q9.step (.retireFence 1 true)
  let (q11, qrFreeSub) := q10.step (.freeBuf 1 3)
  let (q11b, qrRev1) := q11.step (.revokeCtx 1)
  check "GpuQueue sub-context batch yields seqVal = 2, unpins on retireFence & revokeCtx restores parent quota"
    (qrSubBuf == .okBuf 3 && qrF1 == .okFence 1 2 && q9.timelineSeq == 2 &&
     qrRetF1 == .ok && (q10.findFence? 1).map (·.state) == some .signaled &&
     qrFreeSub == .ok && (q11.findCtx? 1).map (·.usedBytes) == some 0 &&
     qrRev1 == .ok &&
     (q11b.findCtx? 1).map (fun c => !c.active && c.quotaBytes == 0 && c.usedBytes == 0) == some true &&
     (q11b.findCtx? 0).map (·.quotaBytes) == some 3584 &&
     GpuQueue.totalQuotaBytes q11b.ctxs == 4096)

  -- Allocate unpinned buf 4 on ctx 0, revoke ctx 0 while fence 0 is pending -> pinned bufs 0..2
  -- stay allocated (unpinned buf 4 freed immediately); retiring fence 0 frees revoked ctx 0's
  -- buffers via deferred reclamation back to usedBytes = 0 (with totalQuotaBytes conserved).
  let (q12, qrB4) := q11b.step (.allocBuf 0 128 false)
  let (q13, qrRev0) := q12.step (.revokeCtx 0)
  let (q14, qrRetF0) := q13.step (.retireFence 0 true)
  let (q14DupRet, qrDupRet) := q14.step (.retireFence 0 true)
  check "GpuQueue revokeCtx keeps pinned bufs until retireFence, then deferred reclamation restores usedBytes = 0"
    (qrB4 == .okBuf 4 && (q12.findCtx? 0).map (·.usedBytes) == some 896 &&
     qrRev0 == .ok &&
     (q13.findCtx? 0).map (fun c => !c.active && c.usedBytes == 768) == some true &&
     (q13.findBuf? 4).isNone &&
     (q13.findBuf? 0).isSome && (q13.findBuf? 1).isSome && (q13.findBuf? 2).isSome &&
     qrRetF0 == .ok &&
     (q14.findFence? 0).map (·.state) == some .signaled &&
     q14.bufs.isEmpty &&
     (q14.findCtx? 0).map (·.usedBytes) == some 0 &&
     GpuQueue.totalQuotaBytes q14.ctxs == 4096 &&
     qrDupRet == .rejected "fence not pending" && q14DupRet == q14)

  -- 2. `IxOS.GpuHw` multi-vendor hardware submission packet tests (AMD PM4, NVIDIA, VirtIO-GPU).
  let pm4Disp := GpuHw.emitPm4DispatchDirect 16 1 1 0x00000001
  let pm4Rel  := GpuHw.emitPm4ReleaseMem 0x00000014 0x00007F0012345678 0x0102030405060708
  let pm4Hdrs : List (UInt8 × Nat × Bool) :=
    [ (GpuHw.pm4OpDispatchDirect, 4, true)
    , (GpuHw.pm4OpReleaseMem, 6, true)
    , (GpuHw.pm4OpNop, 1, false)
    , (GpuHw.pm4OpAcquireMem, 16384, true) ]
  check "GpuHw AMD PM4 dispatch (5 words, 0xC0031502), releaseMem (7 words, 0xC0054902), roundtrip & non-Type-3 reject"
    (pm4Disp.length == 5 &&
     pm4Disp == [0xC0031502, 16, 1, 1, 1] &&
     pm4Rel.length == 7 &&
     pm4Rel == [0xC0054902, 0x40000014, 0x12345678, 0x00007F00, 0x05060708, 0x01020304, 0] &&
     (GpuHw.emitPm4SetShReg 0x200 [0x11, 0x22, 0x33]).length == 5 &&
     pm4Hdrs.all (fun (op, n, cs) =>
       GpuHw.unpackPm4Header (GpuHw.packPm4Header op n cs) ==
         some { opcode := op, bodyWords := n, computeShader := cs }) &&
     GpuHw.unpackPm4Header 0x00031502 == none &&
     GpuHw.unpackPm4Header 0x40031502 == none &&
     GpuHw.unpackPm4Header 0x80031502 == none)

  let nvHdrs : List GpuHw.NvMethodHdr :=
    [ { mode := 1, subch := 1, methodWord := 0x00AD, count := 1 }
    , { mode := 3, subch := 0, methodWord := 0x0000, count := 4 }
    , { mode := 7, subch := 7, methodWord := 0x1FFF, count := 0x1FFF } ]
  let nvGps : List GpuHw.NvGpfifoEntry :=
    [ { gpuVaAligned := 0x000000AB1234567C, lengthWords := 64, sync := true, noPrefetch := false }
    , { gpuVaAligned := 0x0000000000000000, lengthWords := 0, sync := false, noPrefetch := true }
    , { gpuVaAligned := 0x000000FFFFFFFFFC, lengthWords := 0x1FFFFF, sync := true, noPrefetch := true } ]
  let nvLaunch := GpuHw.emitNvComputeQmdLaunch 0x0000001234567800 0x00000009
  check "GpuHw NVIDIA NvMethodHdr & 64-bit NvGpfifoEntry roundtrips and 4-word QMD launch headers"
    (nvHdrs.all (fun h => GpuHw.unpackNvMethodHdr (GpuHw.packNvMethodHdr h) == h) &&
     nvGps.all (fun e =>
       let packed := GpuHw.packNvGpfifoEntry e
       GpuHw.unpackNvGpfifoEntry packed == e && packed.toNat < 2 ^ 63) &&
     nvLaunch.length == 4 &&
     nvLaunch == [0x200120AD, 0x12345678, 0x200120B0, 0x00000009] &&
     GpuHw.unpackNvMethodHdr 0x200120AD ==
       { mode := 1, subch := 1, methodWord := (GpuHw.nvMethodSendPcasA >>> 2).toUInt16, count := 1 } &&
     GpuHw.unpackNvMethodHdr 0x200120B0 ==
       { mode := 1, subch := 1, methodWord := (GpuHw.nvMethodSendSignalingPcas2B >>> 2).toUInt16, count := 1 })

  let vioHdr : GpuHw.VirtioGpuCtrlHdr :=
    { cmdType := GpuHw.virtioGpuCmdSubmit3d
    , flags   := GpuHw.virtioGpuFlagFence ||| GpuHw.virtioGpuFlagInfoRingIdx
    , fenceId := 0x0102030405060708
    , ctxId   := 0x11223344
    , ringIdx := 3
    , pad0    := 0
    , pad1    := 0
    , pad2    := 0 }
  let vioCtrlBytes := GpuHw.encodeVirtioCtrlHdr vioHdr
  let vioSubBytes  := GpuHw.encodeVirtioSubmit3dHdr vioHdr 0x00000400
  check "GpuHw VirtIO-GPU 24-byte ctrl_hdr & 28-byte submit3d LE roundtrip + wrong-size rejection"
    (vioCtrlBytes.size == 24 &&
     vioCtrlBytes.get! 0 == 0x07 && vioCtrlBytes.get! 1 == 0x02 &&
     vioCtrlBytes.get! 8 == 0x08 && vioCtrlBytes.get! 15 == 0x01 &&
     vioCtrlBytes.get! 20 == 3 &&
     GpuHw.decodeVirtioCtrlHdr vioCtrlBytes == some vioHdr &&
     GpuHw.decodeVirtioCtrlHdr (vioCtrlBytes.extract 0 23) == none &&
     GpuHw.decodeVirtioCtrlHdr (vioCtrlBytes ++ ByteArray.mk #[0]) == none &&
     vioSubBytes.size == 28 &&
     vioSubBytes.get! 24 == 0x00 && vioSubBytes.get! 25 == 0x04 &&
     vioSubBytes.get! 26 == 0x00 && vioSubBytes.get! 27 == 0x00 &&
     GpuHw.decodeVirtioSubmit3dHdr vioSubBytes == some (vioHdr, 0x00000400) &&
     GpuHw.decodeVirtioSubmit3dHdr (vioSubBytes.extract 0 27) == none &&
     GpuHw.decodeVirtioSubmit3dHdr (vioSubBytes ++ ByteArray.mk #[0]) == none)

  -- 3. `IxOS.GpuIR` BabyBear Montgomery multiply, 16-point Radix-2 NTT/INTT & multi-vendor lowering.
  let bbEdges : List UInt32 := [0, 1, GpuIR.babyBearPrime - 1, 0x12345678, 0x70000000]
  let bbPairs : List (UInt32 × UInt32) :=
    bbEdges.flatMap (fun a => bbEdges.map (fun b => (a, b)))
  let bbAsMont : List UInt32 := bbPairs.map (fun p => GpuIR.bbToMont p.1)
  let bbBsMont : List UInt32 := bbPairs.map (fun p => GpuIR.bbToMont p.2)
  let bbZeros  : List UInt32 := List.replicate bbPairs.length 0
  let bbMontMem := GpuIR.execGrid GpuIR.babyBearMontMulKernel 64
    [UInt32.ofNat bbPairs.length] [bbAsMont, bbBsMont, bbZeros]
  let bbMontRawOut := (bbMontMem[2]?).getD []
  let bbMontStdOut := bbMontRawOut.map GpuIR.bbFromMont
  let bbMontExpected := bbPairs.map (fun (a, b) =>
    UInt32.ofNat ((a.toNat * b.toNat) % GpuIR.babyBearPrime.toNat))
  check "GpuIR execGrid babyBearMontMulKernel matches (a*b) mod 0x78000001 on all 25 edge pairs"
    (GpuIR.validateKernel GpuIR.babyBearMontMulKernel &&
     GpuIR.decodeKernel (GpuIR.encodeKernel GpuIR.babyBearMontMulKernel) ==
       some GpuIR.babyBearMontMulKernel &&
     bbEdges.all (fun x => GpuIR.bbFromMont (GpuIR.bbToMont x) == x) &&
     bbMontMem[0]? == some bbAsMont &&
     bbMontMem[1]? == some bbBsMont &&
     bbMontRawOut.all (fun x => x < GpuIR.babyBearPrime) &&
     bbMontStdOut == bbMontExpected)

  let nttPoly1 : List UInt32 := GpuIR.babyBearNtt16WitnessPoly
  let nttPoly2 : List UInt32 :=
    [ GpuIR.babyBearPrime - 1, 0, 1, GpuIR.babyBearPrime - 1
    , 0x12345678, 0x70000000, 42, 0x77FFFFFF
    , 0x3C000000, 0x55555555, 0x2AAAAAAA, GpuIR.babyBearPrime - 1
    , 0, GpuIR.babyBearR, GpuIR.babyBearR2, GpuIR.babyBearPrime - 1 ]
  let nttFwd1 := GpuIR.runBabyBearNtt16 nttPoly1
  let nttFwd2 := GpuIR.runBabyBearNtt16 nttPoly2
  let nttInv1 := GpuIR.runBabyBearIntt16 nttFwd1
  let nttInv2 := GpuIR.runBabyBearIntt16 nttFwd2
  check "GpuIR 16-point Radix-2 BabyBear NTT/INTT roundtrips two distinct polynomials (with p-1) and is non-trivial"
    (GpuIR.validateKernel GpuIR.babyBearNttButterflyKernel &&
     GpuIR.decodeKernel (GpuIR.encodeKernel GpuIR.babyBearNttButterflyKernel) ==
       some GpuIR.babyBearNttButterflyKernel &&
     nttPoly1 != nttPoly2 &&
     nttFwd1 != nttPoly1 && nttFwd1.all (fun x => x < GpuIR.babyBearPrime) &&
     nttInv1 == nttPoly1 &&
     nttFwd2 != nttPoly2 && nttFwd2.all (fun x => x < GpuIR.babyBearPrime) &&
     nttInv2 == nttPoly2)

  let s2Kernels : List GpuIR.GpuKernel :=
    [GpuIR.babyBearMontMulKernel, GpuIR.babyBearNttButterflyKernel]
  check "GpuSpirv, GpuPtx, and GpuAmd lower babyBearMontMulKernel & babyBearNttButterflyKernel cleanly"
    (s2Kernels.all fun k =>
      let ws := GpuSpirv.emitSpirvWords k
      let bs := GpuSpirv.emitSpirvBytes k
      let ptx := GpuPtx.emitPtx k
      let ir := GpuAmd.emitAmdgcnIr k
      ws.take 3 == [0x07230203, 0x00010300, 0x49584750] &&
      ws.length > 5 &&
      bs.size == 4 * ws.length &&
      ptx.startsWith ".version 8.0\n" &&
      strContains ptx ".visible .entry ix_kernel" &&
      strContains ptx "mul.hi.u32" &&
      strContains ptx "ld.global.u32" &&
      strContains ptx "st.global.u32" &&
      ir.startsWith "target triple = \"amdgcn-amd-amdhsa\"\n" &&
      strContains ir "define amdgpu_kernel void @ix_kernel")

  IO.println "ALL IXOS GPU STAGE 2 TESTS PASSED!"

def runGpuStage3Tests : IO Unit := do
  -- 1. `IxOS.GpuIR` v2 codec (v2 LDS header + v1 structured loop header) & validation.
  let encRed := GpuIR.encodeKernel GpuIR.reduceSumKernel
  let encMm  := GpuIR.encodeKernel GpuIR.matMulKernel
  check "GpuIR v2 encodeKernel/decodeKernel exact roundtrip (reduceSum 236B v2, matMul 152B v1) & adversarial v2 reject"
    (encRed.size == 236 &&
     encRed.get! 4 == 2 &&
     GpuIR.decodeKernel encRed == some GpuIR.reduceSumKernel &&
     encMm.size == 152 &&
     encMm.get! 4 == 1 &&
     GpuIR.decodeKernel encMm == some GpuIR.matMulKernel &&
     GpuIR.decodeKernel ((encRed.set! 16 0).set! 17 0) == none &&
     GpuIR.decodeKernel (encRed.set! 18 1) == none &&
     GpuIR.decodeKernel (encRed.set! 4 3) == none &&
     GpuIR.decodeKernel (encRed.extract 0 19) == none)

  check "GpuIR v2 validateKernel accepts reduceSum & matMul and rejects badUnbalancedLoop & badLdsWithoutAlloc"
    (GpuIR.validateKernel GpuIR.reduceSumKernel == true &&
     GpuIR.validateKernel GpuIR.matMulKernel == true &&
     GpuIR.validateKernel GpuIR.badUnbalancedLoopKernel == false &&
     GpuIR.validateKernel GpuIR.badLdsWithoutAllocKernel == false)

  -- 2. `IxOS.GpuIR` v2 lockstep workgroup execution (LDS + barriers + bounded loops).
  let redMem := GpuIR.execGrid GpuIR.reduceSumKernel 128 [128]
    [GpuIR.reduceSumWitnessInput, [0, 0]]
  let redPartials := (redMem[1]?).getD []
  let redTotal : UInt32 := redPartials.foldl (· + ·) 0
  check "GpuIR execGrid reduceSumKernel on [1..128] yields [2080, 6176] (total 8256) and preserves RO input"
    (redMem == [GpuIR.reduceSumWitnessInput, [2080, 6176]] &&
     redTotal == 8256)

  let mmMem := GpuIR.execGrid GpuIR.matMulKernel 16 []
    [GpuIR.matMulWitnessA, GpuIR.matMulWitnessB, List.replicate 16 0]
  check "GpuIR execGrid matMulKernel on 4x4 witness matrices yields exact matMulWitnessC and preserves RO inputs"
    (mmMem == [GpuIR.matMulWitnessA, GpuIR.matMulWitnessB, GpuIR.matMulWitnessC])

  -- 3. `IxOS.GpuPoseidon2` avalanche, 4-leaf Merkle root, compact v2 kernels, & 2-layer GPU dispatch.
  let d0 := GpuPoseidon2.poseidon2Compress (0, 0, 0, 0) (0, 0, 0, 0)
  let d1 := GpuPoseidon2.poseidon2Compress (1, 0, 0, 0) (0, 0, 0, 0)
  let mLeaves : List GpuPoseidon2.Digest4 :=
    [(1, 2, 3, 4), (5, 6, 7, 8), (9, 10, 11, 12), (13, 14, 15, 16)]
  let mRoot := GpuPoseidon2.merkleRoot mLeaves
  check "GpuPoseidon2 compress avalanche flips all 4 digest lanes and 4-leaf merkleRoot matches exact root"
    (d0 == (1510135040, 1413876474, 795777103, 649835824) &&
     d1 == (1471824414, 781963362, 174280574, 1709826164) &&
     d0.1 != d1.1 && d0.2.1 != d1.2.1 && d0.2.2.1 != d1.2.2.1 && d0.2.2.2 != d1.2.2.2 &&
     mRoot == (1512556351, 1586850226, 57594633, 303208027))

  let encP2Perm := GpuIR.encodeKernel GpuPoseidon2.poseidon2Perm8Kernel
  let encP2Merk := GpuIR.encodeKernel GpuPoseidon2.poseidon2MerkleLayerKernel
  check "GpuPoseidon2 perm8 & merkleLayer kernels validate, encode to 3812B (<= 4093B), and roundtrip via decodeKernel"
    (GpuIR.validateKernel GpuPoseidon2.poseidon2Perm8Kernel == true &&
     GpuIR.validateKernel GpuPoseidon2.poseidon2MerkleLayerKernel == true &&
     encP2Perm.size == 3812 && encP2Perm.size <= 4093 &&
     encP2Merk.size == 3812 && encP2Merk.size <= 4093 &&
     GpuIR.decodeKernel encP2Perm == some GpuPoseidon2.poseidon2Perm8Kernel &&
     GpuIR.decodeKernel encP2Merk == some GpuPoseidon2.poseidon2MerkleLayerKernel &&
     GpuPoseidon2.poseidon2ConstBuf.length == 176)

  let st0 := (GpuPoseidon2.State8.mk 0 0 0 0 0 0 0 0).toMont
  let st1 := (GpuPoseidon2.State8.mk 1 0 0 0 0 0 0 0).toMont
  let st2 := (GpuPoseidon2.State8.mk 1 2 3 4 5 6 7 8).toMont
  let p2BatchIn := st0.toList ++ st1.toList ++ st2.toList
  let p2BatchExp :=
    (GpuPoseidon2.poseidon2Perm8Mont GpuPoseidon2.poseidon2RoundConsts st0).toList ++
    (GpuPoseidon2.poseidon2Perm8Mont GpuPoseidon2.poseidon2RoundConsts st1).toList ++
    (GpuPoseidon2.poseidon2Perm8Mont GpuPoseidon2.poseidon2RoundConsts st2).toList
  let p2BatchMem := GpuIR.execGrid GpuPoseidon2.poseidon2Perm8Kernel 3 [3]
    [p2BatchIn, GpuPoseidon2.poseidon2ConstBuf, List.replicate 24 0]
  check "GpuPoseidon2 execGrid poseidon2Perm8Kernel matches poseidon2Perm8Mont on 3-state batch & preserves RO buffers"
    (p2BatchMem == [p2BatchIn, GpuPoseidon2.poseidon2ConstBuf, p2BatchExp])

  let leavesMont : List UInt32 :=
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List UInt32).map GpuIR.bbToMont
  let p2Mem1 := GpuIR.execGrid GpuPoseidon2.poseidon2MerkleLayerKernel 2 [2]
    [leavesMont, GpuPoseidon2.poseidon2ConstBuf, List.replicate 8 0]
  let p2Layer1 := (p2Mem1[2]?).getD []
  let p2Mem2 := GpuIR.execGrid GpuPoseidon2.poseidon2MerkleLayerKernel 1 [1]
    [p2Layer1, GpuPoseidon2.poseidon2ConstBuf, List.replicate 4 0]
  let p2RootStd := ((p2Mem2[2]?).getD []).map GpuIR.bbFromMont
  check "GpuPoseidon2 2-layer GPU Merkle dispatch matches pure merkleRoot bit-for-bit & preserves RO buffers"
    (p2Mem1[0]? == some leavesMont &&
     p2Mem1[1]? == some GpuPoseidon2.poseidon2ConstBuf &&
     p2Mem2[0]? == some p2Layer1 &&
     p2Mem2[1]? == some GpuPoseidon2.poseidon2ConstBuf &&
     p2RootStd == [mRoot.1, mRoot.2.1, mRoot.2.2.1, mRoot.2.2.2] &&
     p2RootStd == [1512556351, 1586850226, 57594633, 303208027])

  -- 4. Multi-vendor v2 codegen (`GpuSpirv`, `GpuPtx`, `GpuAmd`) on Stage 3 kernels.
  let s3Kernels : List GpuIR.GpuKernel :=
    [GpuIR.reduceSumKernel, GpuIR.matMulKernel, GpuPoseidon2.poseidon2MerkleLayerKernel]
  let ptxRed := GpuPtx.emitPtx GpuIR.reduceSumKernel
  let irRed  := GpuAmd.emitAmdgcnIr GpuIR.reduceSumKernel
  let ptxP2  := GpuPtx.emitPtx GpuPoseidon2.poseidon2MerkleLayerKernel
  let irP2   := GpuAmd.emitAmdgcnIr GpuPoseidon2.poseidon2MerkleLayerKernel
  check "GpuSpirv, GpuPtx (.shared, bar.sync 0), and GpuAmd (@ix_lds, @llvm.amdgcn.s.barrier) lower v2 Stage 3 kernels cleanly"
    (s3Kernels.all (fun k =>
      let ws := GpuSpirv.emitSpirvWords k
      let bs := GpuSpirv.emitSpirvBytes k
      let ptx := GpuPtx.emitPtx k
      let ir := GpuAmd.emitAmdgcnIr k
      ws.take 3 == [0x07230203, 0x00010300, 0x49584750] &&
      ws.length > 5 &&
      bs.size == 4 * ws.length &&
      ptx.startsWith ".version 8.0\n" &&
      strContains ptx ".visible .entry ix_kernel" &&
      strContains ptx "ld.global.u32" &&
      strContains ptx "st.global.u32" &&
      ir.startsWith "target triple = \"amdgcn-amd-amdhsa\"\n" &&
      strContains ir "define amdgpu_kernel void @ix_kernel") &&
     strContains ptxRed ".shared" &&
     strContains ptxRed "bar.sync 0" &&
     strContains irRed "@ix_lds" &&
     strContains irRed "call void @llvm.amdgcn.s.barrier()" &&
     strContains ptxP2 ".shared" &&
     strContains ptxP2 "mul.hi.u32" &&
     strContains irP2 "@ix_lds")

  -- 5. `IxOS.Gpu` zero-`NatLib` prebuilt v2 bytecodes match `GpuIR.encodeKernel` bit-for-bit.
  check "IxOS.Gpu zero-NatLib v2 bytecodes (reduceSum 236B, matMul 152B) match GpuIR.encodeKernel bit-for-bit"
    (Gpu.reduceSumBytecode == encRed &&
     Gpu.matMulBytecode == encMm &&
     Gpu.reduceSumBytecode.size == 236 &&
     Gpu.matMulBytecode.size == 152)

  IO.println "ALL IXOS GPU STAGE 3 TESTS PASSED!"
end IxOSTests

def main : IO Unit := do
  IxOSTests.runAll
  IxOSTests.runFsTests
  IxOSTests.runNetTests
  IxOSTests.runStage2cdTests
  IxOSTests.runGpuTests
  IxOSTests.runGpuStage2Tests
  IxOSTests.runGpuStage3Tests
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
  IxOSTests.AgentTest.runTests
  IxOSTests.ResourceCapTest.runTests

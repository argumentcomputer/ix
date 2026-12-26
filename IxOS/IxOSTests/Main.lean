import IxOS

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
     (`IxOS.Net`), RFC 1035 DNS wire codec & compression-loop safety (`IxOS.NetDns`), and
     Stage-3 virtual NIC, ARP, CIDR router, wire TCP handshake & L2 switch isolation
     (`IxOS.NetStack`).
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

/-- info: 'IxOS.unadmitted_code_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.unadmitted_code_refused

/-- info: 'IxOS.ipc_type_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ipc_type_soundness

/-- info: 'IxOS.sendOwned_transfers_exclusive_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.sendOwned_transfers_exclusive_write

/-- info: 'IxOS.sendFrozen_preserves_readonly' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.sendFrozen_preserves_readonly

/-- info: 'IxOS.cross_sip_slab_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.cross_sip_slab_reuse

/-- info: 'IxOS.account_slab_quota_enforced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.account_slab_quota_enforced

/-- info: 'IxOS.grantFsMount_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.grantFsMount_unique

/-- info: 'IxOS.fsMount_revoked_on_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.fsMount_revoked_on_exit

/-- info: 'IxOS.fsMount_revoked_on_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.fsMount_revoked_on_kill

/-- info: 'IxOS.killSip_reclaims_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.killSip_reclaims_all

/-- info: 'IxOS.init_mkUniform_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.init_mkUniform_wellFormed

/-- info: 'IxOS.Format.decodeImage_encodeImage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.decodeImage_encodeImage

/-- info: 'IxOS.Format.patchImageText_preserves_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Format.patchImageText_preserves_length

/-- info: 'IxOS.Format.patchImageText_only_writes_disp_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.patchImageText_only_writes_disp_slots

/-- info: 'IxOS.Format.admitImage_prod_rejects_devUnsigned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_prod_rejects_devUnsigned

/-- info: 'IxOS.Format.admitImage_rejects_wrong_vkHash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_rejects_wrong_vkHash

/-- info: 'IxOS.Format.admitImage_cache_hit_skips_verifier' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_cache_hit_skips_verifier

/-- info: 'IxOS.Format.admitImage_stark_caches_for_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_stark_caches_for_reuse

/-- info: 'IxOS.Format.validateImage_pure_no_effect_stubs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.validateImage_pure_no_effect_stubs

/-- info: 'IxOS.spawnEntry_unloaded_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.spawnEntry_unloaded_rejected

/-- info: 'IxOS.RtM.head_usesOnly' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.RtM.head_usesOnly

/-- info: 'IxOS.RtM.stepRtM_preserves_wellFormed_and_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.RtM.stepRtM_preserves_wellFormed_and_slabs

/-- info: 'IxOS.RtM.RtStepMachine.simulates_next' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.RtM.RtStepMachine.simulates_next

/-- info: 'IxOS.RtM.RtPureStep.toStepMachine_eq_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.RtM.RtPureStep.toStepMachine_eq_next

/-- info: 'IxOS.RtM.StepReq.decode_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.RtM.StepReq.decode_encode

/-- info: 'IxOS.RtM.StepReq.encode_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.RtM.StepReq.encode_lt

/-- info: 'IxOS.HeapAbi.sealImmortalHeader_isImmortal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.HeapAbi.sealImmortalHeader_isImmortal

/-- info: 'IxOS.Fs.TextStats.updateList_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Fs.TextStats.updateList_append

/-- info: 'IxOS.Fs.TextStats.unpack_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Fs.TextStats.unpack_pack

/-- info: 'IxOS.Stream.u64Lt_eq_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.u64Lt_eq_decide

/-- info: 'IxOS.Stream.asciiUpperByte_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperByte_idem

/-- info: 'IxOS.Stream.asciiUpperList_eq_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperList_eq_map

/-- info: 'IxOS.Stream.asciiUpperList_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperList_length

/-- info: 'IxOS.Stream.asciiUpperList_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperList_append

/-- info: 'IxOS.Stream.asciiUpperList_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.asciiUpperList_idem

/-- info: 'IxOS.Stream.u8Eq_eq_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.u8Eq_eq_decide

/-- info: 'IxOS.Stream.listHasPrefix_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.listHasPrefix_nil

/-- info: 'IxOS.Stream.listContains_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.listContains_nil

/-- info: 'IxOS.Stream.listHasPrefix_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.listHasPrefix_iff

/-- info: 'IxOS.Stream.listContains_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.listContains_iff

/-- info: 'IxOS.Stream.grepFlushCarry_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.grepFlushCarry_nil

/-- info: 'IxOS.Stream.grepStepChunk_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.grepStepChunk_append

/-- info: 'IxOS.Stream.grepAll_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Stream.grepAll_append

/-- info: 'IxOS.Shell.runCatalogActor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.runCatalogActor

/-- info: 'IxOS.Shell.runShellActor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Shell.runShellActor

/-- info: 'IxOS.NativeMonitor.takeBytesFast_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.NativeMonitor.takeBytesFast_eq

/-- info: 'IxOS.NativeMonitor.decodeImageFast_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NativeMonitor.decodeImageFast_eq

/-- info: 'IxOS.NativeMonitor.canonicalImageBytesFast_eq' depends on axioms: [propext, Quot.sound] -/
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

/-- info: 'IxOS.HeapAbi.decodeNatWord_encodeNatWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.HeapAbi.decodeNatWord_encodeNatWord

/-- info: 'IxOS.transferSender_wellTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.transferSender_wellTyped

/-- info: 'IxOS.halfCloseSipChannels_wellTyped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.halfCloseSipChannels_wellTyped

/-- info: 'IxOS.no_cap_lookup_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.no_cap_lookup_refused

/-- info: 'IxOS.no_cap_load_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.no_cap_load_refused

/-- info: 'IxOS.no_cap_spawn_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.no_cap_spawn_refused

/-- info: 'IxOS.spawn_amplification_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.spawn_amplification_refused

/-- info: 'IxOS.spawn_non_amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.spawn_non_amplification

/-- info: 'IxOS.no_cap_kill_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.no_cap_kill_refused

/-- info: 'IxOS.no_cap_monitorView_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.no_cap_monitorView_refused

/-- info: 'IxOS.dropCaps_revokes_and_monotonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.dropCaps_revokes_and_monotonic

/-- info: 'IxOS.confined_sip_zero_control_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.confined_sip_zero_control_plane

/-- info: 'IxOS.Steward.runStewardActor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Steward.runStewardActor

/-- info: 'IxOS.Steward.runRogueCapActor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Steward.runRogueCapActor

/-- info: 'IxOS.Steward.runStewardClientActor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Steward.runStewardClientActor

/-- info: 'IxOS.MemPool.Slab.netDma_not_writable' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.MemPool.Slab.netDma_not_writable

/-- info: 'IxOS.pinSlabForNet_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.pinSlabForNet_wellFormed

/-- info: 'IxOS.unpinSlabFromNet_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromNet_wellFormed

/-- info: 'IxOS.reclaimNetDma_wellFormed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.reclaimNetDma_wellFormed

/-- info: 'IxOS.grantNetDriver_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.grantNetDriver_unique

/-- info: 'IxOS.netDriver_revoked_on_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.netDriver_revoked_on_exit

/-- info: 'IxOS.netDriver_revoked_on_kill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.netDriver_revoked_on_kill

/-- info: 'IxOS.pinSlabForNet_non_holder_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.pinSlabForNet_non_holder_refused

/-- info: 'IxOS.unpinSlabFromNet_non_holder_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromNet_non_holder_refused

/-- info: 'IxOS.pinSlabForNet_revokes_cpu_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.pinSlabForNet_revokes_cpu_write

/-- info: 'IxOS.unpinSlabFromNet_restores_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromNet_restores_owner

/-- info: 'IxOS.non_holder_no_net_dma_ops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.non_holder_no_net_dma_ops

/-- info: 'IxOS.NetPacket.Ipv4Addr.ofUInt32_toUInt32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv4Addr.ofUInt32_toUInt32

/-- info: 'IxOS.NetPacket.Ipv4Addr.ofBeBytes_toBeBytes' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv4Addr.ofBeBytes_toBeBytes

/-- info: 'IxOS.NetPacket.Ipv4Addr.isLoopback_iff_u32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Ipv4Addr.isLoopback_iff_u32

/-- info: 'IxOS.NetPacket.Cidr4.contains_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Cidr4.contains_self

/-- info: 'IxOS.NetPacket.Cidr4.loopback_contains_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.Cidr4.loopback_contains_iff

/-- info: 'IxOS.NetPacket.decodeEthHeader_encodeEthHeader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeEthHeader_encodeEthHeader

/-- info: 'IxOS.NetPacket.onesCompAdd_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.onesCompAdd_comm

/-- info: 'IxOS.NetPacket.onesCompAdd_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.onesCompAdd_assoc

/-- info: 'IxOS.NetPacket.inetChecksum_insert_zero_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.inetChecksum_insert_zero_slot

/-- info: 'IxOS.NetPacket.inetChecksum_append_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.inetChecksum_append_self

/-- info: 'IxOS.NetPacket.inetChecksum_rfc1071_vector' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.inetChecksum_rfc1071_vector

/-- info: 'IxOS.NetPacket.encodeIpv4Header_checksum_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.encodeIpv4Header_checksum_valid

/-- info: 'IxOS.NetPacket.decodeIpv4Header_encodeIpv4Header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeIpv4Header_encodeIpv4Header

/-- info: 'IxOS.NetPacket.decodeIpv4Header_rejects_bad_version' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeIpv4Header_rejects_bad_version

/-- info: 'IxOS.NetPacket.decodeIpv4Header_rejects_bad_checksum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeIpv4Header_rejects_bad_checksum

/-- info: 'IxOS.NetPacket.decodeUdpHeader_encodeUdpHeader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeUdpHeader_encodeUdpHeader

/-- info: 'IxOS.NetPacket.decodeUdpPacket_encodeUdpPacket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeUdpPacket_encodeUdpPacket

/-- info: 'IxOS.NetPacket.udpTransmitChecksum_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.udpTransmitChecksum_valid

/-- info: 'IxOS.NetPacket.TcpFlags.ofUInt8_toUInt8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.TcpFlags.ofUInt8_toUInt8

/-- info: 'IxOS.NetPacket.decodeTcpHeader_encodeTcpHeader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeTcpHeader_encodeTcpHeader

/-- info: 'IxOS.NetPacket.decodeArp_encodeArp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decodeArp_encodeArp

/-- info: 'IxOS.NetPacket.decapsulateUdpIpv4_encapsulateUdpIpv4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decapsulateUdpIpv4_encapsulateUdpIpv4

/-- info: 'IxOS.NetPacket.decapsulateUdpIpv4_rejects_non_udp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetPacket.decapsulateUdpIpv4_rejects_non_udp

/-- info: 'IxOS.Net.NetPolicy.toMask_ofMask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.toMask_ofMask

/-- info: 'IxOS.Net.NetPolicy.canMint_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.canMint_refl

/-- info: 'IxOS.Net.NetPolicy.canMint_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.canMint_trans

/-- info: 'IxOS.Net.NetPolicy.canMint_non_amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.canMint_non_amplification

/-- info: 'IxOS.Net.NetPolicy.loopbackOnly_confines_connect' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.loopbackOnly_confines_connect

/-- info: 'IxOS.Net.NetPolicy.loopbackOnly_confines_udpSend' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.loopbackOnly_confines_udpSend

/-- info: 'IxOS.Net.NetPolicy.portRange_confines_connect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.portRange_confines_connect

/-- info: 'IxOS.Net.NetPolicy.empty_denies_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.empty_denies_all

/-- info: 'IxOS.Net.NetPolicy.socketQuota_enforced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Net.NetPolicy.socketQuota_enforced

/-- info: 'IxOS.Net.tcpStep_closed_rejects_data' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.tcpStep_closed_rejects_data

/-- info: 'IxOS.Net.tcpStep_send_requires_canSend' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.tcpStep_send_requires_canSend

/-- info: 'IxOS.Net.tcpStep_recv_requires_canRecv' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.tcpStep_recv_requires_canRecv

/-- info: 'IxOS.Net.tcpStep_rst_always_closes' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.tcpStep_rst_always_closes

/-- info: 'IxOS.Net.tcp_client_handshake_established' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.tcp_client_handshake_established

/-- info: 'IxOS.Net.tcp_server_handshake_established' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.tcp_server_handshake_established

/-- info: 'IxOS.Net.tcp_active_close_reaches_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.tcp_active_close_reaches_closed

/-- info: 'IxOS.Net.tcp_passive_close_reaches_closed' depends on axioms: [propext] -/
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

/-- info: 'IxOS.Net.runNetActor' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Net.runNetActor

/-- info: 'IxOS.NetDns.DnsFlags.ofUInt16_toUInt16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.DnsFlags.ofUInt16_toUInt16

/-- info: 'IxOS.NetDns.encodeDnsHeader_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetDns.encodeDnsHeader_length

/-- info: 'IxOS.NetDns.decodeDnsHeader_encodeDnsHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsHeader_encodeDnsHeader

/-- info: 'IxOS.NetDns.decodeDnsHeader_rejects_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsHeader_rejects_short

/-- info: 'IxOS.NetDns.decodeDnsNameAt_encodeDnsName' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_encodeDnsName

/-- info: 'IxOS.NetDns.decodeDnsNameAt_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_valid

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_overlong' depends on axioms: [propext, Quot.sound] -/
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

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_label_self_cycle' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_label_self_cycle

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_oob_pointer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_oob_pointer

/-- info: 'IxOS.NetDns.decodeDnsNameAt_rejects_reserved_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsNameAt_rejects_reserved_tag

/-- info: 'IxOS.NetDns.DnsQType.ofUInt16_toUInt16' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetDns.DnsQType.ofUInt16_toUInt16

/-- info: 'IxOS.NetDns.decodeDnsMessage_encodeDnsMessage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_encodeDnsMessage

/-- info: 'IxOS.NetDns.decodeDnsMessage_mkStandardQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_mkStandardQuery

/-- info: 'IxOS.NetDns.decodeDnsMessage_mkAResponse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_mkAResponse

/-- info: 'IxOS.NetDns.decodeDnsMessage_rejects_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_rejects_short

/-- info: 'IxOS.NetDns.decodeDnsMessage_rejects_compression_loop' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_rejects_compression_loop

/-- info: 'IxOS.NetDns.decodeDnsMessage_rejects_bad_a_rdlen' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_rejects_bad_a_rdlen

/-- info: 'IxOS.NetDns.decodeDnsMessage_compressed_response_example' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_compressed_response_example

/-- info: 'IxOS.NetDns.decodeDnsMessage_compressed_cname_example' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.NetDns.decodeDnsMessage_compressed_cname_example

/-- info: 'IxOS.NetStack.ArpTable.lookup_upsert_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.ArpTable.lookup_upsert_same

/-- info: 'IxOS.NetStack.ArpTable.lookup_upsert_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.ArpTable.lookup_upsert_other

/-- info: 'IxOS.NetStack.handleArp_request_produces_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.handleArp_request_produces_reply

/-- info: 'IxOS.NetStack.handleArp_reply_resolves_requester' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.handleArp_reply_resolves_requester

/-- info: 'IxOS.NetStack.RouteTable.lookup_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.RouteTable.lookup_mem

/-- info: 'IxOS.NetStack.RouteTable.lookup_longest_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.RouteTable.lookup_longest_prefix

/-- info: 'IxOS.NetStack.RouteTable.lookup_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.RouteTable.lookup_none_iff

/-- info: 'IxOS.NetStack.tcpPseudoChecksum_signTcpHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.tcpPseudoChecksum_signTcpHeader

/-- info: 'IxOS.NetStack.NetNode.txUdp_policy_enforced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.NetStack.NetNode.txUdp_policy_enforced

/-- info: 'IxOS.NetStack.NetNode.tcpActiveOpen_policy_enforced' depends on axioms: [propext, Quot.sound] -/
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

  IO.println "ALL IXOS NETWORKING TESTS PASSED!"

end IxOSTests

def main : IO Unit := do
  IxOSTests.runAll
  IxOSTests.runFsTests
  IxOSTests.runNetTests

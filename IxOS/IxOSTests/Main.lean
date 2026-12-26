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

/-- info: 'IxOS.MemPool.Slab.gpuDma_not_writable' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.MemPool.Slab.gpuDma_not_writable

/-- info: 'IxOS.pinSlabForGpu_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.pinSlabForGpu_wellFormed

/-- info: 'IxOS.unpinSlabFromGpu_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.unpinSlabFromGpu_wellFormed

/-- info: 'IxOS.reclaimAllGpuDma_wellFormed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.reclaimAllGpuDma_wellFormed

/-- info: 'IxOS.grantGpuDevice_unique' depends on axioms: [propext] -/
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

/-- info: 'IxOS.GpuIR.encodeKernel_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.encodeKernel_size

/-- info: 'IxOS.GpuIR.decodeKernel_encodeKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.decodeKernel_encodeKernel

/-- info: 'IxOS.GpuIR.validateKernel_ro_immutable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.validateKernel_ro_immutable

/-- info: 'IxOS.GpuIR.execGrid_preserves_buf_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.execGrid_preserves_buf_count

/-- info: 'IxOS.GpuIR.execGrid_preserves_buf_lengths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.execGrid_preserves_buf_lengths

/-- info: 'IxOS.GpuSpirv.emitSpirvWords_header' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuSpirv.emitSpirvWords_header

/-- info: 'IxOS.GpuSpirv.emitSpirvBytes_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuSpirv.emitSpirvBytes_size

/-- info: 'IxOS.GpuPtx.emitPtx_starts_with_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuPtx.emitPtx_starts_with_version

/-- info: 'IxOS.GpuAmd.encodeAqlPacket_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuAmd.encodeAqlPacket_size

/-- info: 'IxOS.GpuAmd.decodeAqlPacket_encodeAqlPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuAmd.decodeAqlPacket_encodeAqlPacket

/-- info: 'IxOS.GpuAmd.emitAmdgcnIr_has_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuAmd.emitAmdgcnIr_has_triple

/-- info: 'IxOS.Gpu.vecAddBytecode_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Gpu.vecAddBytecode_eq

/-- info: 'IxOS.Gpu.saxpyBytecode_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Gpu.saxpyBytecode_eq

/-- info: 'IxOS.Gpu.babyBearAddBytecode_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Gpu.babyBearAddBytecode_eq

/-- info: 'IxOS.Gpu.badRoWriteBytecode_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Gpu.badRoWriteBytecode_eq

/-- info: 'IxOS.Gpu.babyBearMontMulBytecode_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Gpu.babyBearMontMulBytecode_eq

/-- info: 'IxOS.Gpu.babyBearNttButterflyBytecode_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.Gpu.babyBearNttButterflyBytecode_eq

/-- info: 'IxOS.Gpu.decodeU32LeList_encodeU32LeList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.decodeU32LeList_encodeU32LeList

/-- info: 'IxOS.Gpu.decodeU32Chunks_splitU32Chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.decodeU32Chunks_splitU32Chunks

/-- info: 'IxOS.Gpu.runGpuActor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Gpu.runGpuActor

/-- info: 'IxOS.GpuQueue.init_wellFormed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.init_wellFormed

/-- info: 'IxOS.GpuQueue.step_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.step_preserves_wellFormed

/-- info: 'IxOS.GpuQueue.cross_ctx_buf_isolation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.cross_ctx_buf_isolation

/-- info: 'IxOS.GpuQueue.inflight_buf_free_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.inflight_buf_free_rejected

/-- info: 'IxOS.GpuQueue.subctx_monotonic_attenuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.subctx_monotonic_attenuation

/-- info: 'IxOS.GpuQueue.timeline_fence_monotonic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.timeline_fence_monotonic

/-- info: 'IxOS.GpuQueue.revokeCtx_reclaims_unpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.revokeCtx_reclaims_unpinned

/-- info: 'IxOS.GpuQueue.retireFence_reclaims_revoked_unpinned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.retireFence_reclaims_revoked_unpinned

/-- info: 'IxOS.GpuQueue.concrete_lifecycle_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuQueue.concrete_lifecycle_witness

/-- info: 'IxOS.GpuHw.unpackPm4Header_packPm4Header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.unpackPm4Header_packPm4Header

/-- info: 'IxOS.GpuHw.emitPm4DispatchDirect_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.emitPm4DispatchDirect_length

/-- info: 'IxOS.GpuHw.emitPm4ReleaseMem_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.emitPm4ReleaseMem_length

/-- info: 'IxOS.GpuHw.unpackNvMethodHdr_packNvMethodHdr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.unpackNvMethodHdr_packNvMethodHdr

/-- info: 'IxOS.GpuHw.unpackNvGpfifoEntry_packNvGpfifoEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.unpackNvGpfifoEntry_packNvGpfifoEntry

/-- info: 'IxOS.GpuHw.emitNvComputeQmdLaunch_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.emitNvComputeQmdLaunch_length

/-- info: 'IxOS.GpuHw.encodeVirtioCtrlHdr_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.encodeVirtioCtrlHdr_size

/-- info: 'IxOS.GpuHw.decodeVirtioCtrlHdr_encodeVirtioCtrlHdr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.decodeVirtioCtrlHdr_encodeVirtioCtrlHdr

/-- info: 'IxOS.GpuHw.encodeVirtioSubmit3dHdr_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.encodeVirtioSubmit3dHdr_size

/-- info: 'IxOS.GpuHw.decodeVirtioSubmit3dHdr_encodeVirtioSubmit3dHdr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuHw.decodeVirtioSubmit3dHdr_encodeVirtioSubmit3dHdr

/-- info: 'IxOS.GpuIR.babyBear_mont_params_ok' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBear_mont_params_ok

/-- info: 'IxOS.GpuIR.bbMontMul_lt_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.bbMontMul_lt_prime

/-- info: 'IxOS.GpuIR.bbMontMul_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.bbMontMul_correct

/-- info: 'IxOS.GpuIR.babyBearMontMulKernel_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearMontMulKernel_valid

/-- info: 'IxOS.GpuIR.babyBearMontMulKernel_lane_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearMontMulKernel_lane_eq

/-- info: 'IxOS.GpuIR.babyBearNttButterflyKernel_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearNttButterflyKernel_valid

/-- info: 'IxOS.GpuIR.babyBearNttButterflyKernel_lane_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearNttButterflyKernel_lane_eq

/-- info: 'IxOS.GpuIR.babyBearOmega16_spec' does not depend on any axioms -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearOmega16_spec

/-- info: 'IxOS.GpuIR.babyBearNtt16_roundtrip_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.GpuIR.babyBearNtt16_roundtrip_witness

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

  -- SIP 1 allocates slab 0, then attempts `pinSlabForGpu` BEFORE any `gpuHolder` is registered.
  let (gSt5, rAlloc0) := gSt4.step (.allocSlab 1 4)
  let (gSt5NoGpu, rPinNoGpu) := gSt5.step (.pinSlabForGpu 1 0 42)
  check "pinSlabForGpu rejected fail-closed when no gpuHolder is registered"
    (rAlloc0 == .slabAllocated 0 &&
     rPinNoGpu == .rejected "sip not live or no gpu driver" &&
     gSt5NoGpu == gSt5 &&
     (gSt5.mem.findSlab? 0).map (·.owner) == some (.sipPrivate 1 4))

  -- Unique `grantGpuDevice`: SIP 0 succeeds (`gpuHolder = some 0`), second grant to SIP 1 fails closed.
  let (gSt6, rGrant0) := gSt5.step (.grantGpuDevice 0)
  let (gSt6Dup, rGrant1) := gSt6.step (.grantGpuDevice 1)
  check "grantGpuDevice unique: SIP 0 granted, second grantGpuDevice 1 rejected fail-closed"
    (rGrant0 == .ok && gSt6.gpuHolder == some 0 &&
     rGrant1 == .rejected "gpu device capability already held or sip not live" &&
     gSt6Dup == gSt6)

  -- SIP 1 pins slab 0 under job 42 -> `.gpuDma 1 4 42`, non-writable by SIP 1, SIP 0, and SIP 2.
  let (gSt7, rPin0) := gSt6.step (.pinSlabForGpu 1 0 42)
  let (gSt7Free, rFreePinned) := gSt7.step (.freeSlab 1 0)
  let (gSt7Rogue, rRogueUnpin) := gSt7.step (.unpinSlabFromGpu 2 0 42)
  let (gSt7BadJob, rBadJobUnpin) := gSt7.step (.unpinSlabFromGpu 0 0 99)
  check "pinSlabForGpu -> .gpuDma 1 4 42 (non-writable by CPU); rogue & wrong-job unpins rejected"
    (rPin0 == .ok &&
     (gSt7.mem.findSlab? 0).map (·.owner) == some (.gpuDma 1 4 42) &&
     (gSt7.mem.findSlab? 0).map (·.writableBy 1) == some false &&
     (gSt7.mem.findSlab? 0).map (·.writableBy 0) == some false &&
     (gSt7.mem.findSlab? 0).map (·.writableBy 2) == some false &&
     rFreePinned == .rejected "slab not empty or not owned by sip" && gSt7Free == gSt7 &&
     rRogueUnpin == .rejected "caller does not hold gpu device capability" && gSt7Rogue == gSt7 &&
     rBadJobUnpin == .rejected "gpu dma job mismatch" && gSt7BadJob == gSt7)

  -- Zero-DMA-UAF: kill SIP 1 while slab 0 is `.gpuDma 1 4 42` -> slab 0 MUST stay `.gpuDma 1 4 42`!
  let (gSt8, rKill1) := gSt7.step (.killSip 1 .monitorKill)
  check "killSip 1 preserves in-flight .gpuDma 1 4 42 slab (NOT .free; zero DMA UAF)"
    (rKill1 == .ok && !gSt8.isLiveSip 1 &&
     (gSt8.mem.findSlab? 0).map (·.owner) == some (.gpuDma 1 4 42) &&
     (gSt8.mem.findSlab? 0).map (·.writableBy 0) == some false &&
     (gSt8.mem.findSlab? 0).map (·.writableBy 1) == some false)

  -- While slab 0 is still pinned by dead SIP 1, SIP 2 allocating gets slab 1 (never recycling slab 0!).
  let (gSt9, rAlloc1) := gSt8.step (.allocSlab 2 6)
  -- Driver calls `unpinSlabFromGpu 0 0 42` -> dead owner SIP 1 => slab 0 transitions straight to `.free`!
  let (gSt10, rUnpin0) := gSt9.step (.unpinSlabFromGpu 0 0 42)
  check "allocSlab 2 avoids pinned slab 0 (gets slab 1); driver unpin reclaims dead owner's slab 0 to .free"
    (rAlloc1 == .slabAllocated 1 &&
     rUnpin0 == .ok &&
     (gSt10.mem.findSlab? 0).map (·.owner) == some .free)

  -- SIP 2 pins slab 1 under job 77; verify live-owner unpin restores `.sipPrivate 2 6`, re-pin,
  -- then driver exits (`exitSip 0 0`) -> `gpuHolder = none` AND slab 1 automatically returns to `.free`!
  let (gSt11, rPin1a) := gSt10.step (.pinSlabForGpu 2 1 77)
  let (gSt12, rUnpin1Live) := gSt11.step (.unpinSlabFromGpu 0 1 77)
  let (gSt13, rPin1b) := gSt12.step (.pinSlabForGpu 2 1 77)
  let (gSt14, rExitDrv) := gSt13.step (.exitSip 0 0)
  check "driver exitSip revokes gpuHolder=none and reclaims SIP 2's pinned slab 1 to .free (100% conservation)"
    (rPin1a == .ok && (gSt11.mem.findSlab? 1).map (·.owner) == some (.gpuDma 2 6 77) &&
     rUnpin1Live == .ok && (gSt12.mem.findSlab? 1).map (·.owner) == some (.sipPrivate 2 6) &&
     rPin1b == .ok && (gSt13.mem.findSlab? 1).map (·.owner) == some (.gpuDma 2 6 77) &&
     rExitDrv == .ok && gSt14.gpuHolder == none &&
     (gSt14.mem.findSlab? 1).map (·.owner) == some .free &&
     gSt14.mem.freeSlabCount == totalSlabs && gSt14.mem.slabs.length == totalSlabs &&
     gSt14.mem.arenas.isEmpty)

  -- Also exercise `gpuDevice_revoked_on_kill`: re-grant to SIP 2, kill SIP 2 -> revoked + 100% slabs free.
  let (gSt15, rGrant2) := gSt14.step (.grantGpuDevice 2)
  let (gSt16, rKill2) := gSt15.step (.killSip 2 .monitorKill)
  check "killSip on gpuHolder revokes gpuHolder=none with 100% slab conservation"
    (rGrant2 == .ok && gSt15.gpuHolder == some 2 &&
     rKill2 == .ok && gSt16.gpuHolder == none &&
     gSt16.mem.freeSlabCount == totalSlabs && gSt16.mem.slabs.length == totalSlabs)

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

  -- Mint attenuated sub-contexts, verify escalation refusal (quota overflow & flag superset),
  -- and verify cross-context `freeBuf` & `submitBatch` refusal.
  let (q5QuotaOvf, qrQuotaOvf) := q5.step (.mintSubCtx 0 4000 3)
  let (q5FlagSup, qrFlagSup) := q5.step (.mintSubCtx 0 1024 15)
  let (q6, qrSub1) := q5.step (.mintSubCtx 0 1024 (GpuQueue.ctxFlagCompute + GpuQueue.ctxFlagAlloc))
  let (q7, qrSub2) := q6.step (.mintSubCtx 0 512 (GpuQueue.ctxFlagAlloc + GpuQueue.ctxFlagMint))
  let (q7Sub1Mint, qrSub1Mint) := q7.step (.mintSubCtx 1 256 3)
  let (q7Sub2Esc, qrSub2Esc) := q7.step (.mintSubCtx 2 256 GpuQueue.ctxFlagsAll)
  let (q7XFree, qrXFree) := q7.step (.freeBuf 1 0)
  let (q7XSub, qrXSub) := q7.step (.submitBatch 1 [.fillBuf 1 0 64 0x42])
  check "GpuQueue sub-context attenuation, escalation refusal (quota/flags), and cross-context isolation"
    (qrQuotaOvf == .rejected "sub-context quota exceeds parent remaining quota" && q5QuotaOvf == q5 &&
     qrFlagSup == .rejected "sub-context flag amplification refused" && q5FlagSup == q5 &&
     qrSub1 == .okCtx 1 &&
     (q6.findCtx? 1).map (fun c =>
       c.quotaBytes == 1024 && c.flags == 3 && GpuQueue.flagsSubset c.flags 7) == some true &&
     qrSub2 == .okCtx 2 &&
     qrSub1Mint == .rejected "missing mint flag" && q7Sub1Mint == q7 &&
     qrSub2Esc == .rejected "sub-context flag amplification refused" && q7Sub2Esc == q7 &&
     qrXFree == .rejected "buffer not owned by context" && q7XFree == q7 &&
     qrXSub == .rejected "invalid command in batch" && q7XSub == q7)

  -- Sub-context 1 executes its own batch -> strictly monotonic timeline seqVal = 2.
  let (q8, qrSubBuf) := q7.step (.allocBuf 1 128 false)
  let (q9, qrF1) := q8.step (.submitBatch 1 [.fillBuf 3 0 128 0x55AA55AA])
  let (q10, qrRetF1) := q9.step (.retireFence 1 true)
  let (q11, qrFreeSub) := q10.step (.freeBuf 1 3)
  check "GpuQueue sub-context batch yields strictly monotonic seqVal = 2 and unpins on retireFence"
    (qrSubBuf == .okBuf 3 && qrF1 == .okFence 1 2 && q9.timelineSeq == 2 &&
     qrRetF1 == .ok && (q10.findFence? 1).map (·.state) == some .signaled &&
     qrFreeSub == .ok && (q11.findCtx? 1).map (·.usedBytes) == some 0)

  -- Allocate unpinned buf 4 on ctx 0, revoke ctx 0 while fence 0 is pending -> pinned bufs 0..2
  -- stay allocated (unpinned buf 4 freed immediately); retiring fence 0 frees revoked ctx 0's
  -- buffers via deferred reclamation back to usedBytes = 0.
  let (q12, qrB4) := q11.step (.allocBuf 0 128 false)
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

end IxOSTests

def main : IO Unit := do
  IxOSTests.runAll
  IxOSTests.runFsTests
  IxOSTests.runGpuTests
  IxOSTests.runGpuStage2Tests

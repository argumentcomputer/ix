import IxCCArgument.AlignedRead

/-!
# Axiom fence for the aligned reading and Bridge V3 (`IxCCArgument.AlignedFence`)

Every headline theorem in `IxCCArgument.AlignedRead` is pinned with `#guard_msgs in #print axioms`
to depend strictly on a subset of the three standard Lean axioms `[propext, Classical.choice,
Quot.sound]`.
-/

/-- info: 'IxCC.Argument.zetaReduceFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.zetaReduceFast_eq

/-- info: 'IxCC.Argument.applyBinderPlan_eq_zetaReduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.applyBinderPlan_eq_zetaReduce

/-- info: 'IxCC.Argument.alignRecRules_eq_sumRules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.alignRecRules_eq_sumRules

/-- info: 'IxCC.Argument.alignCI_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.alignCI_name

/-- info: 'IxCC.Argument.readClosed_of_alignedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readClosed_of_alignedB

/-- info: 'IxCC.Argument.readAlignedCore_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readAlignedCore_closed

/-- info: 'IxCC.Argument.readAligned_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readAligned_closed

/-- info: 'IxCC.Argument.readAlignedWithModeled_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readAlignedWithModeled_closed

/-- info: 'IxCC.Argument.findCompat_of_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.findCompat_of_sub

/-- info: 'IxCC.Argument.denotes_compat_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.denotes_compat_fwd

/-- info: 'IxCC.Argument.denotes_compat_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.denotes_compat_bwd

/-- info: 'IxCC.Argument.restrictLitCompat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.restrictLitCompat

/-- info: 'IxCC.Argument.hasModel_of_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.hasModel_of_compat

/-- info: 'IxCC.Argument.storeOver_agrees_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.storeOver_agrees_bytes

/-- info: 'IxCC.Argument.blobOver_agrees_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.blobOver_agrees_bytes

/-- info: 'IxCC.Argument.alignRecRules_compat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.alignRecRules_compat_eq

/-- info: 'IxCC.Argument.alignCI_sameReading_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.alignCI_sameReading_compat

/-- info: 'IxCC.Argument.readsIn_name_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readsIn_name_eq

/-- info: 'IxCC.Argument.pinnedBasis_claimed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.pinnedBasis_claimed

/-- info: 'IxCC.Argument.claimedEnv_find?_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.claimedEnv_find?_of_mem

/-- info: 'IxCC.Argument.aligned_lookup_of_keptExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_lookup_of_keptExact

/-- info: 'IxCC.Argument.constCompat_of_alignedTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.constCompat_of_alignedTable

/-- info: 'IxCC.Argument.aligned_nonDep_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_nonDep_compat

/-- info: 'IxCC.Argument.aligned_ind_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_ind_mem

/-- info: 'IxCC.Argument.aligned_rec_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_rec_mem

/-- info: 'IxCC.Argument.aligned_proj_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_proj_compat

/-- info: 'IxCC.Argument.aligned_all_compat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_all_compat

/-- info: 'IxCC.Argument.aligned_bridge_of_keptExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_bridge_of_keptExact

/-- info: 'IxCC.Argument.aligned_bridge_of_keptExact_readAligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_bridge_of_keptExact_readAligned

/-- info: 'IxCC.Argument.aligned_bridge_of_keptExact_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_bridge_of_keptExact_view

/-- info: 'IxCC.Argument.aligned_seed_lookup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_seed_lookup_eq

/-- info: 'IxCC.Argument.aligned_restricts_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_restricts_of_exact

/-- info: 'IxCC.Argument.aligned_bridge_via_restrictLit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.aligned_bridge_via_restrictLit

/-- info: 'IxCC.Argument.ixvmReadsAligned_of_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.ixvmReadsAligned_of_provenance

/-- info: 'IxCC.Argument.admitsAligned_of_ixvm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.admitsAligned_of_ixvm

/-- info: 'IxCC.Argument.admitsAligned_of_ixvm_selfHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.admitsAligned_of_ixvm_selfHashed

/-- info: 'IxCC.Argument.ixonEnvOf_consts_get?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.ixonEnvOf_consts_get?

/-- info: 'IxCC.Argument.ixonEnvOf_blobs_get?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.ixonEnvOf_blobs_get?

/-- info: 'IxCC.Argument.recordMap_getElem?_of_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.recordMap_getElem?_of_nodup

/-- info: 'IxCC.Argument.streamContext_store_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.streamContext_store_eq

/-- info: 'IxCC.Argument.readStream_mem_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readStream_mem_silent

/-- info: 'IxCC.Argument.readRecordsBare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readRecordsBare_spec

/-- info: 'IxCC.Argument.readRecordsBare_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readRecordsBare_nodup

/-- info: 'IxCC.Argument.readStreamBare_mem_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Argument.readStreamBare_mem_silent

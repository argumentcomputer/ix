import Aiur.Mutable

/-!
# Frozen Axiom Audit for `Aiur.Mutable`

This module audits the exact Lean axiom footprints of all headline theorems
across `Aiur.Mutable`: wire encoding roundtrips, static effect checking,
reference evaluator and big-step semantics, telescoping timestamp call-tree
reconstruction, global `noMemoize` cycle-free pure derivations, offline-checked
RAM soundness and completeness, safe width-bucketed `MutSlice<T>` bounds and
`<SLICE_INIT:w>` bulk initialization, circuit compilation and function lowering,
end-to-end circuit soundness and completeness, Multi-STARK lowering and
Goldilocks bridge, and bytecode/export wire-format preservation.

Every audited theorem depends strictly on a subset of the standard Lean
foundational axioms `[propext, Classical.choice, Quot.sound]`, with zero
`sorryAx`, zero custom axioms, and zero compiler-trust axioms.
-/

namespace Aiur.Mutable.Audit

/-! ### 1. AST & Wire Encoding -/

/-- info: 'Aiur.Mutable.encode_decode_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.encode_decode_roundtrip

/-- info: 'Aiur.Mutable.decode_encode_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.decode_encode_roundtrip

/-! ### 2. Type & Effect Checker -/

/-- info: 'Aiur.Mutable.inferType_pure_no_mut_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.inferType_pure_no_mut_ops

/-- info: 'Aiur.Mutable.inferType_pure_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.inferType_pure_safe

/-! ### 3. Reference Evaluator & Big-Step Semantics -/

/-- info: 'Aiur.Mutable.evalExprWith_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.evalExprWith_sound

/-- info: 'Aiur.Mutable.exactEvalFn_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.exactEvalFn_complete

/-- info: 'Aiur.Mutable.evalFn_preserves_wellTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.evalFn_preserves_wellTyped

/-- info: 'Aiur.Mutable.pure_preserves_ram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.pure_preserves_ram

/-! ### 4. Telescoping Timestamps & Call-Tree Reconstruction -/

/-- info: 'Aiur.Mutable.Circuit.Telescoping.no_detached_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Telescoping.no_detached_component

/-- info: 'Aiur.Mutable.Circuit.Telescoping.rooted_tree_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Telescoping.rooted_tree_unique

/-- info: 'Aiur.Mutable.Circuit.Telescoping.tree_nat_timestamps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Telescoping.tree_nat_timestamps

/-- info: 'Aiur.Mutable.Circuit.Telescoping.goldilocks_telescoping_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Telescoping.goldilocks_telescoping_bound

/-- info: 'Aiur.Mutable.Circuit.Telescoping.goldilocks_telescoping_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Telescoping.goldilocks_telescoping_nonvacuity

/-! ### 4b. Global `no_memoize` Cycle-Free Pure Derivations -/

/-- info: 'Aiur.Mutable.Circuit.NoMemoize.noMemoize_pureTree_of_natBalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.NoMemoize.noMemoize_pureTree_of_natBalance

/-- info: 'Aiur.Mutable.Circuit.NoMemoize.noMemoize_pureTree_of_fieldLedger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.NoMemoize.noMemoize_pureTree_of_fieldLedger

/-- info: 'Aiur.Mutable.Circuit.NoMemoize.noMemoize_pureTree_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.NoMemoize.noMemoize_pureTree_goldilocks

/-- info: 'Aiur.Mutable.Circuit.NoMemoize.noMemoize_pureTree_goldilocks_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.NoMemoize.noMemoize_pureTree_goldilocks_nonvacuity

/-! ### 5. Offline-Checked Mutable RAM -/

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.prevTs_lt_curTs_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.OfflineRam.prevTs_lt_curTs_nat

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.alloc_unique_per_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.OfflineRam.alloc_unique_per_addr

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.ram_chain_pigeonhole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.OfflineRam.ram_chain_pigeonhole

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.ram_replay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.OfflineRam.ram_replay_sound

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.goldilocks_ram_replay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.OfflineRam.goldilocks_ram_replay_sound

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.ram_replay_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.OfflineRam.ram_replay_complete

/-! ### 5b. Safe Width-Bucketed Mutable Slices (`MutSlice<T>`) -/

/-- info: 'Aiur.Mutable.Circuit.Slice.boundsCheck_nat_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Slice.boundsCheck_nat_lt

/-- info: 'Aiur.Mutable.Circuit.Slice.boundsCheck_zero_len_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Slice.boundsCheck_zero_len_impossible

/-- info: 'Aiur.Mutable.Circuit.Slice.subSliceBounds_nat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Slice.subSliceBounds_nat_le

/-- info: 'Aiur.Mutable.Circuit.Slice.sliceInit_segments_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Slice.sliceInit_segments_sound

/-- info: 'Aiur.Mutable.Circuit.Slice.sliceInit_disjoint_from_allocs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Slice.sliceInit_disjoint_from_allocs

/-- info: 'Aiur.Mutable.Circuit.Slice.sliceInit_sound_goldilocks_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.Slice.sliceInit_sound_goldilocks_nonvacuity

/-! ### 6. Circuit Compilation & Function Lowering -/

/-- info: 'Aiur.Mutable.Circuit.compile_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.compile_wellFormed

/-- info: 'Aiur.Mutable.Circuit.compile_enables_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.compile_enables_boolean

/-- info: 'Aiur.Mutable.Circuit.compile_mutable_validTiming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.compile_mutable_validTiming

/-- info: 'Aiur.Mutable.Circuit.compile_pure_no_ram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.compile_pure_no_ram

/-- info: 'Aiur.Mutable.Circuit.lowerFunction_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.lowerFunction_sound

/-- info: 'Aiur.Mutable.Circuit.lowerFunction_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.lowerFunction_complete

/-! ### 7. End-to-End Circuit Soundness -/

/-- info: 'Aiur.Mutable.Circuit.pureDerives_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.pureDerives_sound

/-- info: 'Aiur.Mutable.Circuit.noMemoize_pureDerives_of_fieldLedger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.noMemoize_pureDerives_of_fieldLedger

/-- info: 'Aiur.Mutable.Circuit.AcceptedMutTrace.ofNoMemoizeFieldLedgers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.AcceptedMutTrace.ofNoMemoizeFieldLedgers

/-- info: 'Aiur.Mutable.Circuit.acceptedMutTrace_tree_and_ram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.acceptedMutTrace_tree_and_ram

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_sound

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_sound_pure_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_sound_pure_entry

/-- info: 'Aiur.Mutable.Circuit.noMemoize_pure_circuit_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.noMemoize_pure_circuit_sound_goldilocks

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks_nonvacuity

/-- info: 'Aiur.Mutable.Circuit.noMemoize_pure_circuit_sound_goldilocks_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.noMemoize_pure_circuit_sound_goldilocks_nonvacuity

/-- info: 'Aiur.Mutable.Circuit.mutable_slice_circuit_sound_goldilocks_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_slice_circuit_sound_goldilocks_nonvacuity

/-! ### 8. End-to-End Circuit Completeness -/

/-- info: 'Aiur.Mutable.Circuit.mutable_call_balanced_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_call_balanced_complete

/-- info: 'Aiur.Mutable.Circuit.mutable_ram_balanced_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_ram_balanced_complete

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_complete

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_complete_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_complete_consecutive

/-- info: 'Aiur.Mutable.Circuit.mutable_run_complete_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_run_complete_finite

/-- info: 'Aiur.Mutable.Circuit.mutable_run_complete_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mutable_run_complete_goldilocks

/-! ### 9. Multi-STARK Lowering & Goldilocks Bridge -/

/-- info: 'Aiur.Mutable.MultiStark.lowerAllocChip_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerAllocChip_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerRamFinalChip_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerRamFinalChip_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerRange16Chip_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerRange16Chip_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerSliceInitChip_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerSliceInitChip_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerSliceInitChip_sound_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerSliceInitChip_sound_compiled

/-- info: 'Aiur.Mutable.MultiStark.lowerSliceInitChip_sound_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerSliceInitChip_sound_nonvacuity

/-- info: 'Aiur.Mutable.MultiStark.lowerMutChip_row_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerMutChip_row_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerMutSystem_ledgers_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerMutSystem_ledgers_partition

/-- info: 'Aiur.Mutable.MultiStark.lowerMutSystem_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerMutSystem_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerMutSystem_goldilocks_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerMutSystem_goldilocks_bridge

/-- info: 'Aiur.Mutable.MultiStark.lowerMutSystemCompiled_goldilocks_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerMutSystemCompiled_goldilocks_bridge

/-- info: 'Aiur.Mutable.MultiStark.lowerMutSystem_goldilocks_bridge_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.MultiStark.lowerMutSystem_goldilocks_bridge_nonvacuity

/-! ### 10. Execution Bytecode & Binary/JSON Wire Export -/

/-- info: 'Aiur.Mutable.compileBytecode_preserves_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.compileBytecode_preserves_flags

/-- info: 'Aiur.Mutable.compileBytecode_preserves_noMemoize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.compileBytecode_preserves_noMemoize

/-- info: 'Aiur.Mutable.mutBytecodeVersion_eq_three_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.mutBytecodeVersion_eq_three_iff

/-- info: 'Aiur.Mutable.mutFunctionFlags_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.mutFunctionFlags_cases

/-! ### 11. Certified AIR Column-Sharing & Mutually Exclusive Lookup Merging (`Circuit.Optimize`) -/

/-- info: 'Aiur.Mutable.Circuit.ArithExpr.eval_subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.ArithExpr.eval_subst

/-- info: 'Aiur.Mutable.Circuit.checkMergedLookupGroup_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.checkMergedLookupGroup_sound

/-- info: 'Aiur.Mutable.Circuit.mergedLookup_ledger_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.mergedLookup_ledger_eq

/-- info: 'Aiur.Mutable.Circuit.MutChip.rowLedgers_eq_lowerMutChip_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.MutChip.rowLedgers_eq_lowerMutChip_active

/-- info: 'Aiur.Mutable.Circuit.MutEvent.active_eq_filter_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.MutEvent.active_eq_filter_leaves

/-- info: 'Aiur.Mutable.Circuit.checkMutChipOpt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.checkMutChipOpt_sound

/-- info: 'Aiur.Mutable.Circuit.checkMutSystemOpt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.checkMutSystemOpt_sound

/-- info: 'Aiur.Mutable.Circuit.optimized_mutable_circuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.optimized_mutable_circuit_sound

/-- info: 'Aiur.Mutable.Circuit.optimized_mutable_circuit_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.optimized_mutable_circuit_sound_goldilocks

/-- info: 'Aiur.Mutable.Circuit.optimized_mutable_circuit_sound_goldilocks_optBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.optimized_mutable_circuit_sound_goldilocks_optBound

/-- info: 'Aiur.Mutable.Circuit.optimized_mutable_circuit_sound_goldilocks_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.optimized_mutable_circuit_sound_goldilocks_nonvacuity

/-! ### 12. Offloaded Sorted `<MEM_TRACE:w>` RAM Checking (`Circuit.SortedRam`) -/

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sortedMemTable_onehot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sortedMemTable_onehot

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sortedMemTable_active_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sortedMemTable_active_prefix

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sortedMemTable_addr_eq_allocCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sortedMemTable_addr_eq_allocCount

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sortedMemTable_addr_strict_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sortedMemTable_addr_strict_blocks

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sortedMemTable_unique_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sortedMemTable_unique_alloc

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sortedMemTable_ts_strict_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sortedMemTable_ts_strict_mono

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sortedMemTable_read_continuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sortedMemTable_read_continuity

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sorted_alloc_unique_per_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sorted_alloc_unique_per_addr

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sorted_sliceInit_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sorted_sliceInit_disjoint

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sorted_ram_replay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sorted_ram_replay_sound

/-- info: 'Aiur.Mutable.Circuit.SortedRam.goldilocks_sorted_ram_replay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.goldilocks_sorted_ram_replay_sound

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sorted_ram_replay_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sorted_ram_replay_complete

/-- info: 'Aiur.Mutable.Circuit.SortedRam.lowerSortedMemChip_degree_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.lowerSortedMemChip_degree_le_three

/-- info: 'Aiur.Mutable.Circuit.SortedRam.lowerSortedMemChip_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.lowerSortedMemChip_sound

/-- info: 'Aiur.Mutable.Circuit.SortedRam.lowerSortedMemChip_sound_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.lowerSortedMemChip_sound_compiled

/-- info: 'Aiur.Mutable.Circuit.SortedRam.lowerSortedSliceInitChip_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.lowerSortedSliceInitChip_sound

/-- info: 'Aiur.Mutable.Circuit.SortedRam.lowerSortedSliceInitChip_sound_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.lowerSortedSliceInitChip_sound_compiled

/-- info: 'Aiur.Mutable.Circuit.SortedRam.lowerSortedMutSystem_ledgers_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.lowerSortedMutSystem_ledgers_partition

/-- info: 'Aiur.Mutable.Circuit.SortedRam.lowerSortedMutSystem_goldilocks_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.lowerSortedMutSystem_goldilocks_bridge

/-- info: 'Aiur.Mutable.Circuit.SortedRam.lowerSortedMutSystemCompiled_goldilocks_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.lowerSortedMutSystemCompiled_goldilocks_bridge

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sorted_mutable_circuit_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sorted_mutable_circuit_sound_goldilocks

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sorted_mutable_circuit_sound_goldilocks_toField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sorted_mutable_circuit_sound_goldilocks_toField

/-- info: 'Aiur.Mutable.Circuit.SortedRam.sorted_mutable_circuit_sound_goldilocks_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Mutable.Circuit.SortedRam.sorted_mutable_circuit_sound_goldilocks_nonvacuity

end Aiur.Mutable.Audit

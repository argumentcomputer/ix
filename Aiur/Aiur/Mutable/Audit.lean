import Aiur.Mutable

/-!
# Frozen Axiom Audit for `Aiur.Mutable`

This module audits the exact Lean axiom footprints of all headline theorems
across `Aiur.Mutable`: wire encoding roundtrips, static effect checking,
reference evaluator and big-step semantics, telescoping timestamp call-tree
reconstruction, offline-checked RAM soundness and completeness, circuit
compilation and function lowering, end-to-end circuit soundness and
completeness, Multi-STARK lowering and Goldilocks bridge, and bytecode/export
wire-format preservation.

Every audited theorem depends strictly on a subset of the standard Lean
foundational axioms `[propext, Classical.choice, Quot.sound]`, with zero
`sorryAx`, zero custom axioms, and zero compiler-trust axioms.
-/

namespace Aiur.Mutable.Audit

/-! ### 1. AST & Wire Encoding -/

/-- info: 'Aiur.Mutable.encode_decode_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.encode_decode_roundtrip

/-- info: 'Aiur.Mutable.decode_encode_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.decode_encode_roundtrip

/-! ### 2. Type & Effect Checker -/

/-- info: 'Aiur.Mutable.inferType_pure_no_mut_ops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.inferType_pure_no_mut_ops

/-- info: 'Aiur.Mutable.inferType_pure_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.inferType_pure_safe

/-! ### 3. Reference Evaluator & Big-Step Semantics -/

/-- info: 'Aiur.Mutable.evalExprWith_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.evalExprWith_sound

/-- info: 'Aiur.Mutable.exactEvalFn_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.exactEvalFn_complete

/-- info: 'Aiur.Mutable.evalFn_preserves_wellTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.evalFn_preserves_wellTyped

/-- info: 'Aiur.Mutable.pure_preserves_ram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.pure_preserves_ram

/-! ### 4. Telescoping Timestamps & Call-Tree Reconstruction -/

/-- info: 'Aiur.Mutable.Circuit.Telescoping.no_detached_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.Telescoping.no_detached_component

/-- info: 'Aiur.Mutable.Circuit.Telescoping.rooted_tree_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.Telescoping.rooted_tree_unique

/-- info: 'Aiur.Mutable.Circuit.Telescoping.tree_nat_timestamps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.Telescoping.tree_nat_timestamps

/--
info: 'Aiur.Mutable.Circuit.Telescoping.goldilocks_telescoping_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.Telescoping.goldilocks_telescoping_bound

/--
info: 'Aiur.Mutable.Circuit.Telescoping.goldilocks_telescoping_nonvacuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.Telescoping.goldilocks_telescoping_nonvacuity

/-! ### 5. Offline-Checked Mutable RAM -/

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.prevTs_lt_curTs_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.OfflineRam.prevTs_lt_curTs_nat

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.alloc_unique_per_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.OfflineRam.alloc_unique_per_addr

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.ram_chain_pigeonhole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.OfflineRam.ram_chain_pigeonhole

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.ram_replay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.OfflineRam.ram_replay_sound

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.goldilocks_ram_replay_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.OfflineRam.goldilocks_ram_replay_sound

/-- info: 'Aiur.Mutable.Circuit.OfflineRam.ram_replay_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.OfflineRam.ram_replay_complete

/-! ### 6. Circuit Compilation & Function Lowering -/

/-- info: 'Aiur.Mutable.Circuit.compile_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.compile_wellFormed

/-- info: 'Aiur.Mutable.Circuit.compile_enables_boolean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.compile_enables_boolean

/-- info: 'Aiur.Mutable.Circuit.compile_mutable_validTiming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.compile_mutable_validTiming

/-- info: 'Aiur.Mutable.Circuit.compile_pure_no_ram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.compile_pure_no_ram

/-- info: 'Aiur.Mutable.Circuit.lowerFunction_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.lowerFunction_sound

/-- info: 'Aiur.Mutable.Circuit.lowerFunction_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.lowerFunction_complete

/-! ### 7. End-to-End Circuit Soundness -/

/-- info: 'Aiur.Mutable.Circuit.pureDerives_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.pureDerives_sound

/-- info: 'Aiur.Mutable.Circuit.acceptedMutTrace_tree_and_ram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.acceptedMutTrace_tree_and_ram

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_sound

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_sound_pure_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_sound_pure_entry

/--
info: 'Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks_nonvacuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks_nonvacuity

/-! ### 8. End-to-End Circuit Completeness -/

/-- info: 'Aiur.Mutable.Circuit.mutable_call_balanced_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.mutable_call_balanced_complete

/-- info: 'Aiur.Mutable.Circuit.mutable_ram_balanced_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.mutable_ram_balanced_complete

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_complete

/-- info: 'Aiur.Mutable.Circuit.mutable_circuit_complete_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.mutable_circuit_complete_consecutive

/-- info: 'Aiur.Mutable.Circuit.mutable_run_complete_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.Circuit.mutable_run_complete_goldilocks

/-! ### 9. Multi-STARK Lowering & Goldilocks Bridge -/

/-- info: 'Aiur.Mutable.MultiStark.lowerAllocChip_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.MultiStark.lowerAllocChip_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerRamFinalChip_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.MultiStark.lowerRamFinalChip_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerRange16Chip_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.MultiStark.lowerRange16Chip_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerMutChip_row_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.MultiStark.lowerMutChip_row_sound

/-- info: 'Aiur.Mutable.MultiStark.lowerMutSystem_ledgers_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.MultiStark.lowerMutSystem_ledgers_partition

/-- info: 'Aiur.Mutable.MultiStark.lowerMutSystem_goldilocks_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.MultiStark.lowerMutSystem_goldilocks_bridge

/--
info: 'Aiur.Mutable.MultiStark.lowerMutSystemCompiled_goldilocks_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Aiur.Mutable.MultiStark.lowerMutSystemCompiled_goldilocks_bridge

/--
info: 'Aiur.Mutable.MultiStark.lowerMutSystem_goldilocks_bridge_nonvacuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Aiur.Mutable.MultiStark.lowerMutSystem_goldilocks_bridge_nonvacuity

/-! ### 10. Execution Bytecode & Binary/JSON Wire Export -/

/-- info: 'Aiur.Mutable.compileBytecode_preserves_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Aiur.Mutable.compileBytecode_preserves_flags

/-- info: 'Aiur.Mutable.mutBytecodeVersion_eq_three_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Aiur.Mutable.mutBytecodeVersion_eq_three_iff

/-- info: 'Aiur.Mutable.mutFunctionFlags_cases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Aiur.Mutable.mutFunctionFlags_cases

end Aiur.Mutable.Audit

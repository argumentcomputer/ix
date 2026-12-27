import IxCCAiur.Mutable

set_option autoImplicit false

/-!
# Frozen Axiom Audit for `IxCCAiur.Mutable`

This module audits the exact Lean axiom footprints of the headline theorems
across all ten `IxCCAiur.Mutable.*` modules: Full-RC leaking heap & slice
representation validity (`Rep`), dead pure-primitive elimination (`Pass`),
STARK-friendly FIR optimizer (`StarkFirOpt`), pure global-`no_memoize` 64-bit
`Nat` and Stage-W1 word primitives (`PrimSpec`), Full-RC leaking Perceus &
`MutSlice<Val>` array runtime invariants (`Runtime`), fail-closed
`IxCC.Fir → Aiur.Mutable` lowering (`Lower`), physical Full-RC leaking + `ArrOp`
RAM simulation (`HeapModel`), big-step runtime and `ArrOp` helper specifications
(`RuntimeSpecs`), end-to-end backward and Goldilocks STARK soundness with
non-vacuity (`Backward`), and FBIP list/array/word benchmarks and bytecode
invariants (`Examples`).

Every audited theorem depends strictly on a subset of the standard Lean
foundational axioms `[propext, Classical.choice, Quot.sound]`, with zero
`sorryAx`, zero custom axioms, and zero compiler-trust axioms.
-/

namespace IxCCAiur.Mutable.Audit

/-! ### 1. Value, Slice & Heap Cell Representation (`Rep`) -/

/-- info: 'IxCCAiur.Mutable.repEnums_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.repEnums_valid

/-- info: 'IxCCAiur.Mutable.bodyCtorName_ne_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.bodyCtorName_ne_arr

/-- info: 'IxCCAiur.Mutable.arityCtorName_ne_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.arityCtorName_ne_arr

/-! ### 1b. Certified Dead Pure-Primitive Elimination (`Pass`) -/

/-- info: 'IxCCAiur.Mutable.dcePurePrimFir_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.dcePurePrimFir_evalCall_eq

/-- info: 'IxCCAiur.Mutable.dcePurePrimFir_evalCall_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.dcePurePrimFir_evalCall_backward

/-- info: 'IxCCAiur.Mutable.dcePurePrimFir_evalCall_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.dcePurePrimFir_evalCall_forward

/-! ### 1c. Certified STARK-Friendly FIR Optimizer (`StarkFirOpt`) -/

/-- info: 'IxCCAiur.Mutable.copyPropFir_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.copyPropFir_evalCall_eq

/-- info: 'IxCCAiur.Mutable.sinkTotalCtorFir_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.sinkTotalCtorFir_evalCall_eq

/-- info: 'IxCCAiur.Mutable.alphaRename_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.alphaRename_evalCall_eq

/-- info: 'IxCCAiur.Mutable.starkFirOpt_evalCall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.starkFirOpt_evalCall_eq

/-- info: 'IxCCAiur.Mutable.starkFirOpt_evalCall_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.starkFirOpt_evalCall_backward

/-- info: 'IxCCAiur.Mutable.starkFirOpt_firRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.starkFirOpt_firRun_eq

/-! ### 2. Pure Global-`no_memoize` 64-Bit & Word Primitives (`PrimSpec`) -/

/-- info: 'IxCCAiur.Mutable.PrimSpec.goldilocks_smallCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.goldilocks_smallCast

/-- info: 'IxCCAiur.Mutable.PrimSpec.primProgram_noMemoize' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.primProgram_noMemoize

/-- info: 'IxCCAiur.Mutable.PrimSpec.primFunctions_allPure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.primFunctions_allPure

/-- info: 'IxCCAiur.Mutable.PrimSpec.primProgram_goldilocks_typecheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.primProgram_goldilocks_typecheck

/-- info: 'IxCCAiur.Mutable.PrimSpec.range31_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.range31_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.range32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.range32_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_add_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_add_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_sub_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_sub_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_mul_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_mul_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_pred_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_pred_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_beq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_beq_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_ble_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_ble_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_blt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_blt_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_div_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_div_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_mod_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_mod_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_land_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_land_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_lor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_lor_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_xor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_xor_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_shl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_shl_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_shr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_shr_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_u64_add_wrap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_u64_add_wrap_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_u64_mul_wrap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_u64_mul_wrap_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_u64_shl_wrap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_u64_shl_wrap_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_u64_shr_wrap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_u64_shr_wrap_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_land32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_land32_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_lor32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_lor32_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_xor32_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_xor32_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_u64_shr_k_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_u64_shr_k_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.p_u64_shl_k_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.p_u64_shl_k_sound

/-- info: 'IxCCAiur.Mutable.PrimSpec.primTables_check_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.primTables_check_eq

/-- info: 'IxCCAiur.Mutable.PrimSpec.primHints_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.PrimSpec.primHints_valid

/-! ### 3. Perceus/FBIP & `MutSlice<Val>` Runtime Helpers (`Runtime`) -/

/-- info: 'IxCCAiur.Mutable.runtimeFunctions_allMutable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.runtimeFunctions_allMutable

/-- info: 'IxCCAiur.Mutable.runtimeFunctions_noImmutablePtrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.runtimeFunctions_noImmutablePtrs

/-- info: 'IxCCAiur.Mutable.defaultPrimFns_allPure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.defaultPrimFns_allPure

/-- info: 'IxCCAiur.Mutable.defaultPrimFns_noImmutablePtrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.defaultPrimFns_noImmutablePtrs

/-! ### 4. Perceus/FBIP Lowering (`Lower`) -/

/-- info: 'IxCCAiur.Mutable.lowerOwnPlain_noMemoize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.lowerOwnPlain_noMemoize

/-- info: 'IxCCAiur.Mutable.lowerOwnPlain_default_noImmutablePtrs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.lowerOwnPlain_default_noImmutablePtrs

/-- info: 'IxCCAiur.Mutable.lowerOwnPlain_enums_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.lowerOwnPlain_enums_valid

/-- info: 'IxCCAiur.Mutable.lowerOwnPlain_hasPrims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.lowerOwnPlain_hasPrims

/-- info: 'IxCCAiur.Mutable.lowerOwnPlain_ctors_no_arr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.lowerOwnPlain_ctors_no_arr

/-- info: 'IxCCAiur.Mutable.compileFirToMutable_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.compileFirToMutable_checked

/-! ### 5. Physical Full-RC Leaking & `ArrOp` Heap Model (`HeapModel`) -/

/-- info: 'IxCCAiur.Mutable.HeapModel.SimHeap.empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.SimHeap.empty

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_alloc

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_inc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_inc

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_incList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_incList

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_reuseInPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_reuseInPlace

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_dropAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_dropAll

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_reset_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_reset_backward

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_reuseSlot_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_reuseSlot_backward

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_dropSlot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_dropSlot

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_ensureUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_ensureUnique

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_placeInPlace_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_placeInPlace_backward

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_set_cow_writeFirst_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_set_cow_writeFirst_backward

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_push_cow_writeFirst_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_push_cow_writeFirst_backward

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_pop_cow_writeFirst_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_pop_cow_writeFirst_backward

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_evalArr_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_evalArr_backward

/-- info: 'IxCCAiur.Mutable.HeapModel.simHeap_goldilocks_rc_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.HeapModel.simHeap_goldilocks_rc_no_wrap

/-! ### 6. Big-Step Runtime & `ArrOp` Helper Specifications (`RuntimeSpecs`) -/

/-- info: 'IxCCAiur.Mutable.RuntimeEnv.of_lowerOwnPlain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.RuntimeEnv.of_lowerOwnPlain

/-- info: 'IxCCAiur.Mutable.p_gcd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.p_gcd_sound

/-- info: 'IxCCAiur.Mutable.p_pow_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.p_pow_sound

/-- info: 'IxCCAiur.Mutable.rt_rc_inc_s_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_rc_inc_s_spec

/-- info: 'IxCCAiur.Mutable.rt_rc_inc_m_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_rc_inc_m_spec

/-- info: 'IxCCAiur.Mutable.rt_rc_inc_l_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_rc_inc_l_spec

/-- info: 'IxCCAiur.Mutable.rt_rc_inc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_rc_inc_spec

/-- info: 'IxCCAiur.Mutable.rt_rc_dec_s_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_rc_dec_s_spec

/-- info: 'IxCCAiur.Mutable.rt_rc_dec_m_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_rc_dec_m_spec

/-- info: 'IxCCAiur.Mutable.rt_rc_dec_l_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_rc_dec_l_spec

/-- info: 'IxCCAiur.Mutable.rt_rc_dec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_rc_dec_spec

/-- info: 'IxCCAiur.Mutable.rt_ensure_unique_s_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_ensure_unique_s_spec

/-- info: 'IxCCAiur.Mutable.rt_ensure_unique_m_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_ensure_unique_m_spec

/-- info: 'IxCCAiur.Mutable.rt_ensure_unique_l_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_ensure_unique_l_spec

/-- info: 'IxCCAiur.Mutable.rt_ensure_unique_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_ensure_unique_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_op_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_op_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_empty_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_replicate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_replicate_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_size_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_size_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_get_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_get_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_set_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_set_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_push_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_push_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_pop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_pop_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_append_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_append_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_extract_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_extract_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_copy_slice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_copy_slice_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_of_list_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_of_list_spec

/-- info: 'IxCCAiur.Mutable.rt_arr_to_list_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.rt_arr_to_list_spec

/-! ### 7. Backward & Goldilocks STARK Soundness (`Backward`) -/

/-- info: 'IxCCAiur.Mutable.lowerOwnPlain_call_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.lowerOwnPlain_call_backward

/-- info: 'IxCCAiur.Mutable.compileFirToMutable_entry_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.compileFirToMutable_entry_backward

/-- info: 'IxCCAiur.Mutable.compileFirToMutable_stark_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.compileFirToMutable_stark_sound_goldilocks

/-- info: 'IxCCAiur.Mutable.compileFirToMutable_stark_sound_goldilocks_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.compileFirToMutable_stark_sound_goldilocks_general

/-- info: 'IxCCAiur.Mutable.compileFirToMutable_opt_stark_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.compileFirToMutable_opt_stark_sound_goldilocks

/-- info: 'IxCCAiur.Mutable.compileFirToMutable_opt_stark_sound_goldilocks_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.compileFirToMutable_opt_stark_sound_goldilocks_general

/-- info: 'IxCCAiur.Mutable.compileFirToMutable_entry_backward_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.compileFirToMutable_entry_backward_nonvacuity

/-! ### 8. Benchmarks & Bytecode Invariants (`Examples`) -/

/-- info: 'IxCCAiur.Mutable.Examples.compileFirToMutable_default_noMemoize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Examples.compileFirToMutable_default_noMemoize

/-- info: 'IxCCAiur.Mutable.Examples.compileFirToMutable_default_noImmutablePtrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Examples.compileFirToMutable_default_noImmutablePtrs

/-- info: 'IxCCAiur.Mutable.Examples.compileFirToMutable_bytecode_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Examples.compileFirToMutable_bytecode_invariants

/-- info: 'IxCCAiur.Mutable.Examples.fbipList_compiled_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Examples.fbipList_compiled_invariants

/-- info: 'IxCCAiur.Mutable.Examples.sharedReuse_compiled_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Examples.sharedReuse_compiled_invariants

/-- info: 'IxCCAiur.Mutable.Examples.fib_compiled_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Examples.fib_compiled_invariants

/-- info: 'IxCCAiur.Mutable.Examples.fbipArray_compiled_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Examples.fbipArray_compiled_invariants

/-- info: 'IxCCAiur.Mutable.Examples.sizeClassDceJp_compiled_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Mutable.Examples.sizeClassDceJp_compiled_invariants

end IxCCAiur.Mutable.Audit

import IxMP

/-! Exact axiom fences for IxMP's specification, word layer and bridges (171 theorems):
`IxMP.Spec` (limb readings, the operation table, the result checks, limb arithmetic, the limb
functions' meanings: 94), `IxMP.Word` (the limb functions and the pin equation of `mulWideHi`: 41) and `IxMP.Bridge` (the compiler's
readings, primitives and limb operations equal IxMP's: 36). Every theorem depends strictly on a
subset of `[propext, Classical.choice, Quot.sound]`: no `sorryAx`, no `Lean.ofReduceBool` or
`Lean.trustCompiler`, no other axiom. Expected messages are preserved verbatim. The structural
guards (import closures) are `IxCCTests.Fences.IxMPGuards`. -/

/-! ### `IxMP.Bridge.LimbOps` (20 fences) -/

/-- info: 'IxMP.Bridge.carryOf_toNat_bne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.carryOf_toNat_bne

/-- info: 'IxMP.Bridge.carryOf_eq_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.carryOf_eq_beq

/-- info: 'IxMP.Bridge.addCarryLo_eq_limbOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.addCarryLo_eq_limbOps

/-- info: 'IxMP.Bridge.addCarryOut_eq_limbOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.addCarryOut_eq_limbOps

/-- info: 'IxMP.Bridge.subBorrowLo_eq_limbOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.subBorrowLo_eq_limbOps

/-- info: 'IxMP.Bridge.subBorrowOut_eq_limbOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.subBorrowOut_eq_limbOps

/-- info: 'IxMP.Bridge.mulWideLo_eq_limbOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.mulWideLo_eq_limbOps

/-- info: 'IxMP.Bridge.mulWideHi_eq_limbOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.mulWideHi_eq_limbOps

/-- info: 'IxMP.Bridge.divWideQ_eq_limbOps' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Bridge.divWideQ_eq_limbOps

/-- info: 'IxMP.Bridge.divWideR_eq_limbOps' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Bridge.divWideR_eq_limbOps

/-- info: 'IxMP.Bridge.clz_eq_limbOps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.clz_eq_limbOps

/-- info: 'IxMP.Bridge.addCarryLo_eval3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.addCarryLo_eval3

/-- info: 'IxMP.Bridge.addCarryOut_eval3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.addCarryOut_eval3

/-- info: 'IxMP.Bridge.subBorrowLo_eval3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.subBorrowLo_eval3

/-- info: 'IxMP.Bridge.subBorrowOut_eval3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.subBorrowOut_eval3

/-- info: 'IxMP.Bridge.mulWideLo_eval' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Bridge.mulWideLo_eval

/-- info: 'IxMP.Bridge.mulWideHi_eval' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Bridge.mulWideHi_eval

/-- info: 'IxMP.Bridge.divWideQ_eval3' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Bridge.divWideQ_eval3

/-- info: 'IxMP.Bridge.divWideR_eval3' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Bridge.divWideR_eval3

/-- info: 'IxMP.Bridge.clz_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.clz_eval

/-! ### `IxMP.Bridge.Prim` (7 fences) -/

/-- info: 'IxMP.Bridge.div_eq_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.div_eq_eval

/-- info: 'IxMP.Bridge.mod_eq_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.mod_eq_eval

/-- info: 'IxMP.Bridge.shiftRight_eq_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Bridge.shiftRight_eq_eval

/-- info: 'IxMP.Bridge.shiftLeft_eq_eval' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Bridge.shiftLeft_eq_eval

/-- info: 'IxMP.Bridge.sem_eq_lamPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.sem_eq_lamPrim

/-- info: 'IxMP.Bridge.sem_eq_srcPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.sem_eq_srcPrim

/-- info: 'IxMP.Bridge.lamPrim?_onto' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Bridge.lamPrim?_onto

/-! ### `IxMP.Bridge.X86` (9 fences) -/

/-- info: 'IxMP.Bridge.natOfLimbs_eq_natRep' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Bridge.natOfLimbs_eq_natRep

/-- info: 'IxMP.Bridge.canonical_iff_natRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.canonical_iff_natRep

/-- info: 'IxMP.Bridge.limbsOf_eq_natRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.limbsOf_eq_natRep

/-- info: 'IxMP.Bridge.toLimbs_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.toLimbs_toList

/-- info: 'IxMP.Bridge.ofLimbs_eq_natOfLimbs' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Bridge.ofLimbs_eq_natOfLimbs

/-- info: 'IxMP.Bridge.getLimb_eq_limbAt' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Bridge.getLimb_eq_limbAt

/-- info: 'IxMP.Bridge.toNatPrefix_eq_natOfWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.toNatPrefix_eq_natOfWindow

/-- info: 'IxMP.Bridge.toNat_eq_natOfLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.toNat_eq_natOfLimbs

/-- info: 'IxMP.Bridge.wf_iff_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Bridge.wf_iff_canonical

/-! ### `IxMP.Spec.Arith` (11 fences) -/

/-- info: 'IxMP.Spec.add_carry_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.add_carry_step

/-- info: 'IxMP.Spec.sub_borrow_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.sub_borrow_step

/-- info: 'IxMP.Spec.addMul_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.addMul_step

/-- info: 'IxMP.Spec.subMul_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.subMul_step

/-- info: 'IxMP.Spec.divRem_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.divRem_step

/-- info: 'IxMP.Spec.mul_lt_base_mul_base' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.mul_lt_base_mul_base

/-- info: 'IxMP.Spec.mul_add_add_lt_base_mul_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.mul_add_add_lt_base_mul_base

/-- info: 'IxMP.Spec.mul_div_base_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.mul_div_base_lt

/-- info: 'IxMP.Spec.mod_add_div_base' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.mod_add_div_base

/-- info: 'IxMP.Spec.div_wide_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.div_wide_lt

/-- info: 'IxMP.Spec.div_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.div_wide_spec

/-! ### `IxMP.Spec.Check` (4 fences) -/

/-- info: 'IxMP.Spec.divModOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.divModOk_iff

/-- info: 'IxMP.Spec.divModOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.divModOk_sound

/-- info: 'IxMP.Spec.divModOk_div_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.divModOk_div_mod

/-- info: 'IxMP.Spec.gcdOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.gcdOk_sound

/-! ### `IxMP.Spec.Limbs` (42 fences) -/

/-- info: 'IxMP.Spec.uint64_toNat_ofNat' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.uint64_toNat_ofNat

/-- info: 'IxMP.Spec.uint64_toNat_lt' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.uint64_toNat_lt

/-- info: 'IxMP.Spec.natOfLimbs_nil' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.natOfLimbs_nil

/-- info: 'IxMP.Spec.natOfLimbs_cons' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.natOfLimbs_cons

/-- info: 'IxMP.Spec.canonical_nil' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.canonical_nil

/-- info: 'IxMP.Spec.canonical_tail' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.canonical_tail

/-- info: 'IxMP.Spec.natOfLimbs_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfLimbs_lt

/-- info: 'IxMP.Spec.natOfLimbs_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfLimbs_pos

/-- info: 'IxMP.Spec.le_natOfLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.le_natOfLimbs

/-- info: 'IxMP.Spec.natOfLimbs_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.natOfLimbs_append

/-- info: 'IxMP.Spec.limbsOfFuel_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.limbsOfFuel_zero

/-- info: 'IxMP.Spec.limbsOfFuel_succ' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.limbsOfFuel_succ

/-- info: 'IxMP.Spec.limbsOfFuel_zero_right' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.limbsOfFuel_zero_right

/-- info: 'IxMP.Spec.limbsOfFuel_succ_of_ne' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.limbsOfFuel_succ_of_ne

/-- info: 'IxMP.Spec.div_base_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.div_base_le

/-- info: 'IxMP.Spec.natOfLimbs_limbsOfFuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfLimbs_limbsOfFuel

/-- info: 'IxMP.Spec.limbsOfFuel_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.limbsOfFuel_ne_nil

/-- info: 'IxMP.Spec.canonical_limbsOfFuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.canonical_limbsOfFuel

/-- info: 'IxMP.Spec.natOfLimbs_limbsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfLimbs_limbsOf

/-- info: 'IxMP.Spec.canonical_limbsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.canonical_limbsOf

/-- info: 'IxMP.Spec.limbsOfFuel_natOfLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.limbsOfFuel_natOfLimbs

/-- info: 'IxMP.Spec.limbsOf_natOfLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.limbsOf_natOfLimbs

/-- info: 'IxMP.Spec.natOfLimbs_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfLimbs_inj

/-- info: 'IxMP.Spec.limbsOfFuel_eq_limbsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.limbsOfFuel_eq_limbsOf

/-- info: 'IxMP.Spec.limbsOf_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.limbsOf_zero

/-- info: 'IxMP.Spec.limbsOf_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.limbsOf_of_ne

/-- info: 'IxMP.Spec.length_limbsOf_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.length_limbsOf_le_iff

/-- info: 'IxMP.Spec.limbAt_of_lt' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.limbAt_of_lt

/-- info: 'IxMP.Spec.limbAt_of_le' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.limbAt_of_le

/-- info: 'IxMP.Spec.limbAt_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.limbAt_set

/-- info: 'IxMP.Spec.limbAt_setIfInBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.limbAt_setIfInBounds

/-- info: 'IxMP.Spec.limbAt_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.limbAt_push

/-- info: 'IxMP.Spec.natOfWindow_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.natOfWindow_zero

/-- info: 'IxMP.Spec.natOfWindow_succ' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.natOfWindow_succ

/-- info: 'IxMP.Spec.natOfWindow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfWindow_add

/-- info: 'IxMP.Spec.natOfWindow_succ_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfWindow_succ_high

/-- info: 'IxMP.Spec.natOfWindow_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfWindow_lt

/-- info: 'IxMP.Spec.natOfWindow_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfWindow_congr

/-- info: 'IxMP.Spec.natOfWindow_of_size_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.natOfWindow_of_size_le

/-- info: 'IxMP.Spec.natOfWindow_eq_natOfLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfWindow_eq_natOfLimbs

/-- info: 'IxMP.Spec.natOfLimbs_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.natOfLimbs_toList

/-- info: 'IxMP.Spec.canonical_toList_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.canonical_toList_iff

/-! ### `IxMP.Spec.Ops` (32 fences) -/

/-- info: 'IxMP.Spec.NatOp.sem_isSome' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_isSome

/-- info: 'IxMP.Spec.NatOp.mem_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.mem_all

/-- info: 'IxMP.Spec.NatOp.sem_div_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_div_zero

/-- info: 'IxMP.Spec.NatOp.sem_mod_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_mod_zero

/-- info: 'IxMP.Spec.NatOp.sem_sub_of_le' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_sub_of_le

/-- info: 'IxMP.Spec.NatOp.sem_pred_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_pred_zero

/-- info: 'IxMP.Spec.NatOp.sem_pred' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_pred

/-- info: 'IxMP.Spec.NatOp.sem_log2_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_log2_zero

/-- info: 'IxMP.Spec.NatOp.sem_pow_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_pow_zero

/-- info: 'IxMP.Spec.NatOp.sem_gcd_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_gcd_zero_left

/-- info: 'IxMP.Spec.NatOp.sem_shiftLeft' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_shiftLeft

/-- info: 'IxMP.Spec.NatOp.sem_shiftRight' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_shiftRight

/-- info: 'IxMP.Spec.NatOp.beq_eq_natBeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.beq_eq_natBeq

/-- info: 'IxMP.Spec.NatOp.decide_le_eq_natBle' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.decide_le_eq_natBle

/-- info: 'IxMP.Spec.NatOp.decide_lt_eq_natBlt' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.decide_lt_eq_natBlt

/-- info: 'IxMP.Spec.NatOp.sem_eq_add' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_add

/-- info: 'IxMP.Spec.NatOp.sem_eq_sub' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_sub

/-- info: 'IxMP.Spec.NatOp.sem_eq_pred' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_pred

/-- info: 'IxMP.Spec.NatOp.sem_eq_mul' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_mul

/-- info: 'IxMP.Spec.NatOp.sem_eq_div' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_div

/-- info: 'IxMP.Spec.NatOp.sem_eq_mod' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_mod

/-- info: 'IxMP.Spec.NatOp.sem_eq_pow' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_pow

/-- info: 'IxMP.Spec.NatOp.sem_eq_gcd' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_gcd

/-- info: 'IxMP.Spec.NatOp.sem_eq_land' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_land

/-- info: 'IxMP.Spec.NatOp.sem_eq_lor' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_lor

/-- info: 'IxMP.Spec.NatOp.sem_eq_xor' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_xor

/-- info: 'IxMP.Spec.NatOp.sem_eq_shiftLeft' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_shiftLeft

/-- info: 'IxMP.Spec.NatOp.sem_eq_shiftRight' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_shiftRight

/-- info: 'IxMP.Spec.NatOp.sem_eq_log2' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_log2

/-- info: 'IxMP.Spec.NatOp.sem_eq_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_beq

/-- info: 'IxMP.Spec.NatOp.sem_eq_ble' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_ble

/-- info: 'IxMP.Spec.NatOp.sem_eq_blt' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.NatOp.sem_eq_blt

/-! ### `IxMP.Spec.Word` (5 fences) -/

/-- info: 'IxMP.Spec.carryOf_le_one' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.carryOf_le_one

/-- info: 'IxMP.Spec.carryOf_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.carryOf_of_le_one

/-- info: 'IxMP.Spec.addCarry_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.addCarry_sem

/-- info: 'IxMP.Spec.subBorrow_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.subBorrow_sem

/-- info: 'IxMP.Spec.mulWide_sem' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.mulWide_sem

/-! ### `IxMP.Word` (41 fences) -/

/-- info: 'IxMP.Word.toNat_shr' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.toNat_shr

/-- info: 'IxMP.Word.toNat_shl' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.toNat_shl

/-- info: 'IxMP.Word.sel_lt_pos' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Word.sel_lt_pos

/-- info: 'IxMP.Word.sel_lt_neg' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Word.sel_lt_neg

/-- info: 'IxMP.Word.sel_le_pos' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Word.sel_le_pos

/-- info: 'IxMP.Word.sel_le_neg' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Word.sel_le_neg

/-- info: 'IxMP.Word.carryBit_toNat' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Word.carryBit_toNat

/-- info: 'IxMP.Word.addCarry_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.addCarry_spec

/-- info: 'IxMP.Word.addCarryOut_le_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.addCarryOut_le_one

/-- info: 'IxMP.Word.addCarryLo_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.addCarryLo_toNat

/-- info: 'IxMP.Word.addCarryOut_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.addCarryOut_toNat

/-- info: 'IxMP.Word.addCarryLo_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.addCarryLo_sem

/-- info: 'IxMP.Word.addCarryOut_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.addCarryOut_sem

/-- info: 'IxMP.Word.subBorrow_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.subBorrow_spec

/-- info: 'IxMP.Word.subBorrowOut_toNat' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.subBorrowOut_toNat

/-- info: 'IxMP.Word.subBorrowLo_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.subBorrowLo_toNat

/-- info: 'IxMP.Word.subBorrowLo_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.subBorrowLo_sem

/-- info: 'IxMP.Word.subBorrowOut_sem' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.subBorrowOut_sem

/-- info: 'IxMP.Word.hi32_toNat' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.hi32_toNat

/-- info: 'IxMP.Word.lo32_toNat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.lo32_toNat

/-- info: 'IxMP.Word.toNat_mul_half' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.toNat_mul_half

/-- info: 'IxMP.Word.mul_expand' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.mul_expand

/-- info: 'IxMP.Word.mulWideLo_toNat' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Word.mulWideLo_toNat

/-- info: 'IxMP.Word.mulWideHi_toNat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.mulWideHi_toNat

/-- info: 'IxMP.Word.mulWideHi_eqn' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.mulWideHi_eqn

/-! The carry components' pin equations (added by lane W, stage W-b). -/

/-- info: 'IxMP.Word.addCarryLo_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.addCarryLo_eqn

/-- info: 'IxMP.Word.addCarryOut_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.addCarryOut_eqn

/-- info: 'IxMP.Word.subBorrowLo_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.subBorrowLo_eqn

/-- info: 'IxMP.Word.subBorrowOut_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.subBorrowOut_eqn

/-- info: 'IxMP.Word.mulWide_spec' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.mulWide_spec

/-- info: 'IxMP.Word.mulWideLo_sem' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.mulWideLo_sem

/-- info: 'IxMP.Word.mulWideHi_sem' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.mulWideHi_sem

/-- info: 'IxMP.Word.divStep_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.divStep_spec

/-- info: 'IxMP.Word.bit_toNat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.bit_toNat

/-- info: 'IxMP.Word.divLoop_alg' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Word.divLoop_alg

/-- info: 'IxMP.Word.divWideLoop_spec' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.divWideLoop_spec

/-- info: 'IxMP.Word.divWide_spec' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.divWide_spec

/-- info: 'IxMP.Word.divWideQ_toNat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.divWideQ_toNat

/-- info: 'IxMP.Word.divWideR_toNat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.divWideR_toNat

/-- info: 'IxMP.Word.divWideQ_sem' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.divWideQ_sem

/-- info: 'IxMP.Word.divWideR_sem' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Word.divWideR_sem

/-- info: 'IxMP.Word.clz_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.clz_step

/-- info: 'IxMP.Word.clz_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Word.clz_zero

/-- info: 'IxMP.Word.clz_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.clz_toNat

/-- info: 'IxMP.Word.clz_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Word.clz_sem

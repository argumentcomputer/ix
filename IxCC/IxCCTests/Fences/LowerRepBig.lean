import IxCC.Rt.BigNat.LowerRepBigBlockProof
import IxCC.Rt.BigNat.LowerRepBigFrameProof
import IxCC.Rt.BigNat.LowerRepBigInstrProof
import IxCC.Rt.BigNat.LowerRepBigNatProof
import IxCC.Rt.BigNat.LowerRepBigOpProof
import IxCC.Rt.BigNat.LowerRepBigPrimProof
import IxCC.Rt.BigNat.LowerRepBigPrimRepProof
import IxCC.Rt.BigNat.LowerRepBigProgProof
import IxCC.Rt.BigNat.LowerRepBigProof

/-! Required axiom fences for the BigNat representation lowering (`IxCC.Rt.BigNat.LowerRepBig*Proof`).
None of these is linked end to end: every executable theorem assumes `isBigNat = false`.

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Rt.BigNat.chunksRepBig_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.chunksRepBig_spec

/-- info: 'IxCC.Rt.BigNat.fusedSwitchRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.fusedSwitchRepBig_sim

/-- info: 'IxCC.Rt.BigNat.pureOperandAtRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.pureOperandAtRepBig_sim

/-- info: 'IxCC.Rt.BigNat.pureOperandBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.pureOperandBig_sim

/-- info: 'IxCC.Rt.BigNat.pureOperandsAtRepsBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.pureOperandsAtRepsBig_sim

/-- info: 'IxCC.Rt.BigNat.switchRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.switchRepBig_sim

/-- info: 'IxCC.Rt.BigNat.allocRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.allocRepBig_sim

/-- info: 'IxCC.Rt.BigNat.emitLimbPairBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.emitLimbPairBig_sim

/-- info: 'IxCC.Rt.BigNat.projRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.projRepBig_sim

/-- info: 'IxCC.Rt.BigNat.natAddBig_safe_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natAddBig_safe_sim

/-- info: 'IxCC.Rt.BigNat.natMulBig_safe_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natMulBig_safe_sim

/-- info: 'IxCC.Rt.BigNat.natPredBig_safe_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natPredBig_safe_sim

/-- info: 'IxCC.Rt.BigNat.natShlBig_safe_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natShlBig_safe_sim

/-- info: 'IxCC.Rt.BigNat.natSubBig_safe_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natSubBig_safe_sim

/-- info: 'IxCC.Rt.BigNat.natSuccPeelBig_safe_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natSuccPeelBig_safe_sim

/-- info: 'IxCC.Rt.BigNat.primitiveBig_safe_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.primitiveBig_safe_sim

/-- info: 'IxCC.Rt.BigNat.operandAtRepBig_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandAtRepBig_full_sim

/-- info: 'IxCC.Rt.BigNat.operandBig_safe_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandBig_safe_sim

/-- info: 'IxCC.Rt.BigNat.operandNarrowRepBig_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandNarrowRepBig_full_sim

/-- info: 'IxCC.Rt.BigNat.operandNatValBig_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandNatValBig_full_sim

/-- info: 'IxCC.Rt.BigNat.operandRaw64Big_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandRaw64Big_full_sim

/-- info: 'IxCC.Rt.BigNat.operandsAtRepsBig_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandsAtRepsBig_full_sim

/-- info: 'IxCC.Rt.BigNat.operandsNarrowRepBig_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandsNarrowRepBig_full_sim

/-- info: 'IxCC.Rt.BigNat.operandsNatValBig_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandsNatValBig_full_sim

/-- info: 'IxCC.Rt.BigNat.operandsRaw64Big_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandsRaw64Big_full_sim

/-- info: 'IxCC.Rt.BigNat.box64_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.box64_full_sim

/-- info: 'IxCC.Rt.BigNat.finishRaw64Big_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.finishRaw64Big_full_sim

/-- info: 'IxCC.Rt.BigNat.natValLow64_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natValLow64_full_sim

/-- info: 'IxCC.Rt.BigNat.objToNatVal_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.objToNatVal_full_sim

/-- info: 'IxCC.Rt.BigNat.promoteRaw64ToNatVal_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.promoteRaw64ToNatVal_full_sim

/-- info: 'IxCC.Rt.BigNat.unbox64OrBigNat_full_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.unbox64OrBigNat_full_sim

/-- info: 'IxCC.Rt.BigNat.primitiveRepBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.primitiveRepBig_sim

/-- info: 'IxCC.Rt.BigNat.wordBig_narrow_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.wordBig_narrow_sim

/-- info: 'IxCC.Rt.BigNat.functionRepBig_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.functionRepBig_spec

/-- info: 'IxCC.Rt.BigNat.functionsRepBig_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.functionsRepBig_spec

/-- info: 'IxCC.Rt.BigNat.lowerRepBig_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.lowerRepBig_sound

/-- info: 'IxCC.Rt.BigNat.lowerRepBig_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.lowerRepBig_spec

/-- info: 'IxCC.Rt.BigNat.cmpIsStrictWord64_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.cmpIsStrictWord64_sound

/-- info: 'IxCC.Rt.BigNat.emitLimbPairBig_word_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.emitLimbPairBig_word_sim

/-- info: 'IxCC.Rt.BigNat.finishRaw64Big_tobj_small_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.finishRaw64Big_tobj_small_sim

/-- info: 'IxCC.Rt.BigNat.finishRaw64Big_word_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.finishRaw64Big_word_sim

/-- info: 'IxCC.Rt.BigNat.mod1Sweep_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.mod1Sweep_sound

/-- info: 'IxCC.Rt.BigNat.mul1Sweep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.mul1Sweep_sound

/-- info: 'IxCC.Rt.BigNat.natValLow64_var_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natValLow64_var_sim

/-- info: 'IxCC.Rt.BigNat.natValSaturate64_var_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.natValSaturate64_var_sim

/-- info: 'IxCC.Rt.BigNat.objToNatVal_natVal_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.objToNatVal_natVal_sim

/-- info: 'IxCC.Rt.BigNat.operandNatValBig_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandNatValBig_sim

/-- info: 'IxCC.Rt.BigNat.operandRaw64Big_natVal_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.operandRaw64Big_natVal_sim

/-- info: 'IxCC.Rt.BigNat.primitiveRepBig_cmp_strict_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.primitiveRepBig_cmp_strict_sim

/-- info: 'IxCC.Rt.BigNat.primitiveRepBig_word64_bin_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.primitiveRepBig_word64_bin_sim

/-- info: 'IxCC.Rt.BigNat.primitiveRepBig_word64_id_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.primitiveRepBig_word64_id_sim

/-- info: 'IxCC.Rt.BigNat.promoteRaw64ToNatVal_small_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.promoteRaw64ToNatVal_small_sim

/-- info: 'IxCC.Rt.BigNat.toRawIndexBig_natVal_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.toRawIndexBig_natVal_sim

/-- info: 'IxCC.Rt.BigNat.toRawWordParamBig_natVal_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.toRawWordParamBig_natVal_sim

/-- info: 'IxCC.Rt.BigNat.unbox64OrBigNat_natVal_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.unbox64OrBigNat_natVal_sim

/-- info: 'IxCC.Rt.BigNat.unbox64OrSaturateBigNat_natVal_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.BigNat.unbox64OrSaturateBigNat_natVal_sim

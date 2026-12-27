import IxMP.Mpn.Proof.Work
import IxMP.Mpn.Proof.Karatsuba
import IxMP.Mpn.Proof.Sqr
import IxMP.Mpn.Proof.WorkShift
import IxMP.Mpn.Proof.Toom3
import IxMP.Mpn.Proof.NttFast
import IxMP.Mpn.Proof.NttMul
import IxMP.Nat.Proof.MulFast

/-! Exact axiom fences for IxMP's subquadratic multiplication (lane A): the work-buffer kernels
(`IxMP.Mpn.Work`: `copyW`, `addW`, `subW`, `addCW`, `subCW`, `incW`, `decW`, `addInW`, `subInW`,
`isZeroW`, `ltUnW`, `absDiffW`, `mulRowW`, `addMulRowW`, `addRowsW`, `mulBaseW`), Karatsuba in one work
buffer (`IxMP.Mpn.mulKW_spec`, every threshold), Toom-3 (`IxMP.Mpn.mulTW_spec`, every pair of
thresholds, with the shifts and the exact division by 3 of `IxMP.Mpn.WorkShift`), squaring
(`IxMP.Mpn.sqrKW_spec`, `sqrBaseW_spec`) and the explicit natural's `mulFast`, `sqrFast`
(`IxMP.Natural.toNat_mulFast`, `toNat_mulFastWith`, `toNat_mulFastWith3`, `toNat_sqrFast`,
`toNat_sqrFastWith`, no side condition). Every theorem depends on a subset of `[propext,
Classical.choice, Quot.sound]`: no `sorryAx`, no `Lean.ofReduceBool` / `Lean.trustCompiler`, no custom
axiom. Expected messages are verbatim. -/

/-- info: 'IxMP.Natural.limbAt_appendFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.limbAt_appendFrom

/-- info: 'IxMP.Natural.natOfWindow_appendFrom_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfWindow_appendFrom_low

/-- info: 'IxMP.Natural.natOfWindow_appendFrom_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfWindow_appendFrom_high

/-- info: 'IxMP.Natural.size_appendFrom0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.size_appendFrom0

/-- info: 'IxMP.Natural.size_workBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.size_workBuffer

/-- info: 'IxMP.Natural.workBuffer_operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.workBuffer_operands

/-- info: 'IxMP.Natural.popTo_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.popTo_spec

/-- info: 'IxMP.Natural.natOfLimbs_popTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_popTo

/-- info: 'IxMP.Natural.natOfLimbs_mulFastLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_mulFastLimbs

/-- info: 'IxMP.Natural.toNat_mulFastWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_mulFastWith

/-- info: 'IxMP.Natural.toNat_mulFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_mulFast

/-- info: 'IxMP.Mpn.natOfWindow_eq_of_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_eq_of_agree

/-- info: 'IxMP.Mpn.natOfWindow_set_of_le_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_set_of_le_or

/-- info: 'IxMP.Mpn.copyW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.copyW_step

/-- info: 'IxMP.Mpn.copyW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.copyW_spec

/-- info: 'IxMP.Mpn.addW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addW_step

/-- info: 'IxMP.Mpn.addW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addW_spec

/-- info: 'IxMP.Mpn.subW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subW_step

/-- info: 'IxMP.Mpn.subW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subW_spec

/-- info: 'IxMP.Mpn.addCW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addCW_step

/-- info: 'IxMP.Mpn.addCW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addCW_spec

/-- info: 'IxMP.Mpn.subCW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subCW_step

/-- info: 'IxMP.Mpn.subCW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subCW_spec

/-- info: 'IxMP.Mpn.incW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.incW_step

/-- info: 'IxMP.Mpn.incW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.incW_spec

/-- info: 'IxMP.Mpn.decW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.decW_step

/-- info: 'IxMP.Mpn.decW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.decW_spec

/-- info: 'IxMP.Mpn.addInW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addInW_step

/-- info: 'IxMP.Mpn.addInW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addInW_spec

/-- info: 'IxMP.Mpn.natOfWindow_addInW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_addInW

/-- info: 'IxMP.Mpn.subInW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subInW_step

/-- info: 'IxMP.Mpn.subInW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subInW_spec

/-- info: 'IxMP.Mpn.natOfWindow_subInW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_subInW

/-- info: 'IxMP.Mpn.isZeroW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.isZeroW_step

/-- info: 'IxMP.Mpn.isZeroW_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.isZeroW_iff

/-- info: 'IxMP.Mpn.ltUnW_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.ltUnW_iff

/-- info: 'IxMP.Mpn.absDiffHiW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.absDiffHiW_spec

/-- info: 'IxMP.Mpn.absDiffW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.absDiffW_spec

/-- info: 'IxMP.Mpn.mulRowW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulRowW_step

/-- info: 'IxMP.Mpn.mulRowW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulRowW_spec

/-- info: 'IxMP.Mpn.addMulRowW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMulRowW_step

/-- info: 'IxMP.Mpn.addMulRowW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMulRowW_spec

/-- info: 'IxMP.Mpn.addRowsW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addRowsW_step

/-- info: 'IxMP.Mpn.row_step_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.row_step_arith

/-- info: 'IxMP.Mpn.addRowsW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addRowsW_spec

/-- info: 'IxMP.Mpn.mulBaseW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulBaseW_spec

/-- info: 'IxMP.Mpn.kara_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.kara_ident

/-- info: 'IxMP.Mpn.kara_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.kara_expand

/-- info: 'IxMP.Mpn.add_two_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.add_two_parts

/-- info: 'IxMP.Mpn.mul_lt_pow' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Mpn.mul_lt_pow

/-- info: 'IxMP.Mpn.natOfWindow_low_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_low_of_lt

/-- info: 'IxMP.Mpn.mulBaseW_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulBaseW_post

/-- info: 'IxMP.Mpn.karaDiffs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.karaDiffs_spec

/-- info: 'IxMP.Mpn.kara_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.kara_tail

/-- info: 'IxMP.Mpn.karaCombine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.karaCombine_spec

/-- info: 'IxMP.Mpn.blockCombine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.blockCombine_spec

/-- info: 'IxMP.Mpn.mulKW_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulKW_post

/-- info: 'IxMP.Mpn.mulKW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulKW_spec

/-- info: 'IxMP.Mpn.sq_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sq_decomp

/-- info: 'IxMP.Mpn.sqOff_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqOff_congr

/-- info: 'IxMP.Mpn.diagSq_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.diagSq_congr

/-- info: 'IxMP.Mpn.sqOff_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqOff_lt

/-- info: 'IxMP.Mpn.sqrRowsW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqrRowsW_step

/-- info: 'IxMP.Mpn.sqrRowsW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqrRowsW_spec

/-- info: 'IxMP.Mpn.addDiagW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addDiagW_step

/-- info: 'IxMP.Mpn.addDiagW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addDiagW_spec

/-- info: 'IxMP.Mpn.sqrBaseW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqrBaseW_spec

/-- info: 'IxMP.Mpn.sqrBaseW_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqrBaseW_post

/-- info: 'IxMP.Mpn.sqrKW_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqrKW_post

/-- info: 'IxMP.Mpn.sqrKW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sqrKW_spec

/-- info: 'IxMP.Natural.natOfLimbs_sqrFastLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_sqrFastLimbs

/-- info: 'IxMP.Natural.toNat_sqrFastWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_sqrFastWith

/-- info: 'IxMP.Natural.toNat_sqrFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_sqrFast

/-- info: 'IxMP.Mpn.addInW_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addInW_exact

/-- info: 'IxMP.Mpn.subInW_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subInW_exact

/-- info: 'IxMP.Mpn.lshW_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lshW_exact

/-- info: 'IxMP.Mpn.toom_ident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toom_ident

/-- info: 'IxMP.Mpn.toomEval_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toomEval_spec

/-- info: 'IxMP.Mpn.toomInterp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toomInterp_spec

/-- info: 'IxMP.Mpn.toomCombine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toomCombine_spec

/-- info: 'IxMP.Mpn.toomEval_spec'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toomEval_spec'

/-- info: 'IxMP.Mpn.natOfWindow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_three

/-- info: 'IxMP.Mpn.lt_nine' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Mpn.lt_nine

/-- info: 'IxMP.Mpn.toomNode_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toomNode_post

/-- info: 'IxMP.Mpn.mulTW_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulTW_post

/-- info: 'IxMP.Mpn.mulTW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulTW_spec

/-- info: 'IxMP.Mpn.lshW_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lshW_step

/-- info: 'IxMP.Mpn.lshW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lshW_spec

/-- info: 'IxMP.Mpn.rshInLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.rshInLoop_step

/-- info: 'IxMP.Mpn.rshInLoop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.rshInLoop_spec

/-- info: 'IxMP.Mpn.rshInW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.rshInW_spec

/-- info: 'IxMP.Mpn.divExact3Loop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divExact3Loop_step

/-- info: 'IxMP.Mpn.divExact3_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divExact3_limb

/-- info: 'IxMP.Mpn.divExact3Loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divExact3Loop_spec

/-- info: 'IxMP.Mpn.pow_base_mod_three' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Mpn.pow_base_mod_three

/-- info: 'IxMP.Mpn.divExact3InW_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divExact3InW_spec

/-- info: 'IxMP.Natural.size_toomBuffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.size_toomBuffer

/-- info: 'IxMP.Natural.toomBuffer_operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toomBuffer_operands

/-- info: 'IxMP.Natural.natOfLimbs_mulFastLimbs3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_mulFastLimbs3

/-- info: 'IxMP.Natural.toNat_mulFastWith3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_mulFastWith3

/-- info: 'IxMP.Mpn.mul_lt_sq' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Mpn.mul_lt_sq

/-- info: 'IxMP.Mpn.inv3_mul_three' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Mpn.inv3_mul_three

/-- info: 'IxMP.Mpn.NttFast.garner3Q_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.garner3Q_exact

/-- info: 'IxMP.Mpn.NttFast.nttFastMulLimbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttFastMulLimbs_spec

/-- info: 'IxMP.Mpn.NttFast.nttFastSqrLimbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttFastSqrLimbs_spec

/-- info: 'IxMP.Mpn.NttFast.nttMulFwdWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttMulFwdWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.nttMulFwdConsumeWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttMulFwdConsumeWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.nttMulFwdHiConsumeWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttMulFwdHiConsumeWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.nttCyclicModBnm1ConsumeWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttCyclicModBnm1ConsumeWithCtx_spec

/-- info: 'IxMP.Mpn.nttMulLimbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.nttMulLimbs_spec

/-- info: 'IxMP.Mpn.nttSqrLimbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.nttSqrLimbs_spec

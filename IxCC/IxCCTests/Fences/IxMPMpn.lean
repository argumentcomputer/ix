import IxMP.Mpn.Proof.Add
import IxMP.Mpn.Proof.Sub
import IxMP.Mpn.Proof.Cmp
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Mpn.Proof.Mul
import IxMP.Nat.Proof.Mul
import IxMP.Nat.Proof.MulFast
import IxMP.Mpn.Proof.WordCarry
import IxMP.Mpn.Proof.Row
import IxMP.Mpn.Proof.Div
import IxMP.Mpn.Proof.Push
import IxMP.Mpn.Proof.Shift
import IxMP.Nat.Proof.Decimal
import IxMP.Nat.Proof.DivLimb
import IxMP.Nat.Proof.Bits
import IxMP.Nat.Proof.Logic
import IxMP.Mpn.Proof.DivRow
import IxMP.Mpn.Proof.DivN
import IxMP.Nat.Proof.Div
import IxMP.Nat.Proof.Div22
import IxMP.Nat.Proof.DivSmall
import IxMP.Nat.Proof.Lehmer
import IxMP.Nat.Proof.Gcd
import IxMP.Nat.Proof.Pow
import IxMP.Nat.Proof.Small

/-! Exact axiom fences for IxMP's kernel layer (`IxMP.Mpn`: the windowed value theorems of `addN`,
`addNIn`, `subN`, `subNIn`, `cmpN`, `mul1`, `addMul1`, `subMul1`, the rows `mulRow`, `addMulRow`,
`addPush`, `subPush`, `lshiftPush`, `rshiftPush`, `divRem1N`, the long division `divLoop` with its rows,
estimate and add-back, and the one-limb lemmas) and for the explicit natural `IxMP.Natural`
(`normalize`, `ofLimbs`, `ofNat`, `add`, `addIn`, `sub`, `subIn`, `mul`, `cmp`, `beq`, `blt`, `ble`,
`toDecimal`, `divLimb`, `modLimb`, `shiftLeft`, `shiftRight`, `pred`, `log2`, `land`, `lor`, `xor`, `div`,
`mod`, `gcd` (with the pieces of its Lehmer step: `wordGcd`, `gcdLimb`, `mulLimbN`, `matOk`, the unimodular
step), `pow`, the straight-line `add11`, `sub11`, `sub22`, `sub21`, `mul11`, `divW`, `modW`). Every theorem depends
on a subset of
`[propext, Classical.choice, Quot.sound]`: no `sorryAx`, no `Lean.ofReduceBool` /
`Lean.trustCompiler`, no custom axiom. Expected messages are verbatim. -/

/-- info: 'IxMP.Mpn.addHi_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addHi_spec

/-- info: 'IxMP.Mpn.subHi_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subHi_spec

/-- info: 'IxMP.Mpn.addN_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addN_spec

/-- info: 'IxMP.Mpn.natOfWindow_addN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_addN

/-- info: 'IxMP.Mpn.addNIn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addNIn_spec

/-- info: 'IxMP.Mpn.natOfWindow_addNIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_addNIn

/-- info: 'IxMP.Mpn.subN_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subN_spec

/-- info: 'IxMP.Mpn.natOfWindow_subN_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_subN_of_le

/-- info: 'IxMP.Mpn.subNIn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subNIn_spec

/-- info: 'IxMP.Mpn.natOfWindow_subNIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_subNIn

/-- info: 'IxMP.Mpn.cmpN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.cmpN_eq

/-- info: 'IxMP.Natural.natOfLimbs_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_normalize

/-- info: 'IxMP.Natural.canonical_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.canonical_normalize

/-- info: 'IxMP.Natural.toNat_ofLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_ofLimbs

/-- info: 'IxMP.Natural.natOfLimbs_addLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addLimbs

/-- info: 'IxMP.Natural.toNat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_add

/-- info: 'IxMP.Natural.natOfLimbs_subLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_subLimbs

/-- info: 'IxMP.Natural.toNat_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_sub

/-- info: 'IxMP.Natural.cmpLimbs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.cmpLimbs_eq

/-- info: 'IxMP.Natural.cmp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.cmp_eq

/-- info: 'IxMP.Natural.beq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.beq_eq

/-- info: 'IxMP.Natural.blt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.blt_eq

/-- info: 'IxMP.Natural.ble_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.ble_eq

/-- info: 'IxMP.Mpn.mul_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mul_limb

/-- info: 'IxMP.Mpn.addMul_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMul_limb

/-- info: 'IxMP.Mpn.subMul_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMul_limb

/-- info: 'IxMP.Mpn.mul1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mul1_spec

/-- info: 'IxMP.Mpn.addMul1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMul1_spec

/-- info: 'IxMP.Mpn.subMul1_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMul1_spec

/-- info: 'IxMP.Natural.mulRows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.mulRows_spec

/-- info: 'IxMP.Natural.natOfLimbs_mulLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_mulLimbs

/-- info: 'IxMP.Natural.toNat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_mul

/-- info: 'IxMP.Natural.toNat_hMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_hMul

/-- info: 'IxMP.Mpn.carryBit_of_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.carryBit_of_le_one

/-- info: 'IxMP.Mpn.addCarryLo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addCarryLo_eq

/-- info: 'IxMP.Mpn.addCarryOut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addCarryOut_eq

/-- info: 'IxMP.Mpn.subBorrowLo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subBorrowLo_eq

/-- info: 'IxMP.Mpn.subBorrowOut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subBorrowOut_eq

/-- info: 'IxMP.Mpn.mulRow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulRow_spec

/-- info: 'IxMP.Mpn.addMulRow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMulRow_spec

/-- info: 'IxMP.Mpn.addCarry_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addCarry_limb

/-- info: 'IxMP.Mpn.subBorrow_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subBorrow_limb

/-- info: 'IxMP.Mpn.recip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.recip_spec

/-- info: 'IxMP.Mpn.div_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.div_limb

/-- info: 'IxMP.Mpn.divRem1N_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divRem1N_spec

/-- info: 'IxMP.Mpn.addPush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addPush_spec

/-- info: 'IxMP.Mpn.subPush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subPush_spec

/-- info: 'IxMP.Natural.natOfLimbs_addLimbsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addLimbsIn

/-- info: 'IxMP.Natural.toNat_addIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_addIn

/-- info: 'IxMP.Natural.natOfLimbs_subLimbsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_subLimbsIn

/-- info: 'IxMP.Natural.toNat_subIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_subIn

/-- info: 'IxMP.Natural.toDecimalChars_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toDecimalChars_eq

/-- info: 'IxMP.Natural.toDecimal_eq_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toDecimal_eq_repr

/-- info: 'IxMP.Mpn.lshiftPush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lshiftPush_spec

/-- info: 'IxMP.Mpn.rshiftPush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.rshiftPush_spec

/-- info: 'IxMP.Natural.divLimb_modLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.divLimb_modLimb

/-- info: 'IxMP.Natural.toNat_divLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_divLimb

/-- info: 'IxMP.Natural.toNat_modLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_modLimb

/-- info: 'IxMP.Natural.natOfLimbs_addLimbsPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addLimbsPush

/-- info: 'IxMP.Natural.natOfLimbs_subLimbsPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_subLimbsPush

/-- info: 'IxMP.Natural.toNat_shiftLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_shiftLeft

/-- info: 'IxMP.Natural.toNat_shiftRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_shiftRight

/-- info: 'IxMP.Natural.toNat_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_pred

/-- info: 'IxMP.Natural.toNat_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_ofNat

/-- info: 'IxMP.Natural.toNat_log2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_log2

/-- info: 'IxMP.Natural.toNat_land' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_land

/-- info: 'IxMP.Natural.toNat_lor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_lor

/-- info: 'IxMP.Natural.toNat_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_xor

/-- info: 'IxMP.Mpn.subMulRow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMulRow_spec

/-- info: 'IxMP.Mpn.addRow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addRow_spec

/-- info: 'IxMP.Mpn.sel_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sel_toNat

/-- info: 'IxMP.Mpn.borrow2_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.borrow2_spec

/-- info: 'IxMP.Mpn.qhat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.qhat_spec

/-- info: 'IxMP.Mpn.natOfWindow_top3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_top3

/-- info: 'IxMP.Mpn.natOfWindow_top2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_top2

/-- info: 'IxMP.Mpn.addBackLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addBackLoop_post

/-- info: 'IxMP.Mpn.divLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divLoop_post

/-- info: 'IxMP.Natural.limbAt_lshiftPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.limbAt_lshiftPush

/-- info: 'IxMP.Natural.popTo_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.popTo_spec

/-- info: 'IxMP.Natural.divModCore_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.divModCore_spec

/-- info: 'IxMP.Natural.div_mod_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.div_mod_ok

/-- info: 'IxMP.Natural.toNat_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_div

/-- info: 'IxMP.Natural.toNat_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_mod

/-- info: 'IxMP.Natural.toNat_hDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_hDiv

/-- info: 'IxMP.Natural.toNat_hMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_hMod

/-- info: 'IxMP.Natural.toNat_gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_gcd

/-- info: 'IxMP.Natural.toNat_powLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_powLoop

/-- info: 'IxMP.Natural.toNat_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_pow

/-- info: 'IxMP.Natural.toNat_hPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_hPow

/-- info: 'IxMP.Natural.mask_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.mask_toNat

/-- info: 'IxMP.Natural.natOfLimbs_add11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_add11

/-- info: 'IxMP.Natural.natOfLimbs_sub11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_sub11

/-- info: 'IxMP.Natural.natOfLimbs_sub22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_sub22

/-- info: 'IxMP.Natural.natOfLimbs_mul11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_mul11

/-- info: 'IxMP.Natural.natOfLimbs_sub21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_sub21

/-- info: 'IxMP.Natural.sub2_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.sub2_words

/-- info: 'IxMP.Mpn.recipSlow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.recipSlow_spec

/-- info: 'IxMP.Mpn.recipOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.recipOk_spec

/-- info: 'IxMP.Natural.toNat_wordGcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_wordGcd

/-- info: 'IxMP.Natural.toNat_push1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_push1

/-- info: 'IxMP.Natural.toNat_limb0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_limb0

/-- info: 'IxMP.Natural.size_le_one_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.size_le_one_of_lt

/-- info: 'IxMP.Natural.toNat_gcdLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_gcdLimb

/-- info: 'IxMP.Natural.toNat_mulLimbN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_mulLimbN

/-- info: 'IxMP.Natural.matOk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.matOk_spec

/-- info: 'IxMP.Natural.gcd_unimodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.gcd_unimodular

/-- info: 'IxMP.Natural.gcd_lehmer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.gcd_lehmer

/-- info: 'IxMP.Natural.lt_of_blt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.lt_of_blt

/-- info: 'IxMP.Natural.mod_lt_of_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.mod_lt_of_size

/-! ## The helper lemmas of the kernel and natural proofs (every theorem of `IxMP/Mpn/**` and
`IxMP/Nat/**` lane M wrote; I1: a fence for every theorem). -/

/-- info: 'IxMP.Mpn.addBack_done_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addBack_done_post

/-- info: 'IxMP.Mpn.addBackLoop_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addBackLoop_done

/-- info: 'IxMP.Mpn.addBackLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addBackLoop_step

/-- info: 'IxMP.Mpn.add_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.add_limb

/-- info: 'IxMP.Mpn.addMul1Loop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMul1Loop_post

/-- info: 'IxMP.Mpn.addMul1Loop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMul1Loop_step

/-- info: 'IxMP.Mpn.add_mul_base' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Mpn.add_mul_base

/-- info: 'IxMP.Mpn.addMulRowLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMulRowLoop_post

/-- info: 'IxMP.Mpn.addMulRowLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMulRowLoop_step

/-- info: 'IxMP.Mpn.addNInLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addNInLoop_post

/-- info: 'IxMP.Mpn.addNInLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addNInLoop_step

/-- info: 'IxMP.Mpn.addNLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addNLoop_post

/-- info: 'IxMP.Mpn.addNLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addNLoop_step

/-- info: 'IxMP.Mpn.addPushLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addPushLoop_post

/-- info: 'IxMP.Mpn.addPushLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addPushLoop_step

/-- info: 'IxMP.Mpn.addRowLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addRowLoop_post

/-- info: 'IxMP.Mpn.addRowLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addRowLoop_step

/-- info: 'IxMP.Mpn.add_succ_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Mpn.add_succ_eq

/-- info: 'IxMP.Mpn.bool_toNat_le' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Mpn.bool_toNat_le

/-- info: 'IxMP.Mpn.borrowPushLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.borrowPushLoop_post

/-- info: 'IxMP.Mpn.borrowPushLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.borrowPushLoop_step

/-- info: 'IxMP.Mpn.carryOf_zero_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.carryOf_zero_word

/-- info: 'IxMP.Mpn.carryPushLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.carryPushLoop_post

/-- info: 'IxMP.Mpn.carryPushLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.carryPushLoop_step

/-- info: 'IxMP.Mpn.cmpNLoop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.cmpNLoop_eq

/-- info: 'IxMP.Mpn.compare_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.compare_add_right

/-- info: 'IxMP.Mpn.dec_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.dec_limb

/-- info: 'IxMP.Mpn.decLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.decLoop_post

/-- info: 'IxMP.Mpn.decLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.decLoop_step

/-- info: 'IxMP.Mpn.divLoop_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divLoop_succ

/-- info: 'IxMP.Mpn.divRem1NLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divRem1NLoop_post

/-- info: 'IxMP.Mpn.divRem1NLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divRem1NLoop_step

/-- info: 'IxMP.Mpn.est_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.est_a

/-- info: 'IxMP.Mpn.est_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.est_b

/-- info: 'IxMP.Mpn.est_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.est_scale

/-- info: 'IxMP.Mpn.inc_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.inc_limb

/-- info: 'IxMP.Mpn.incLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.incLoop_post

/-- info: 'IxMP.Mpn.incLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.incLoop_step

/-- info: 'IxMP.Mpn.limbAt_set_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.limbAt_set_ne

/-- info: 'IxMP.Mpn.limbAt_set_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.limbAt_set_self

/-- info: 'IxMP.Mpn.lshift_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lshift_limb

/-- info: 'IxMP.Mpn.lshiftLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lshiftLoop_post

/-- info: 'IxMP.Mpn.lshiftLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lshiftLoop_step

/-- info: 'IxMP.Mpn.lt_base_of_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lt_base_of_mul_le

/-- info: 'IxMP.Mpn.mg_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mg_bounds

/-- info: 'IxMP.Mpn.mod_mul_mod'' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Mpn.mod_mul_mod'

/-- info: 'IxMP.Mpn.mul1Loop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mul1Loop_post

/-- info: 'IxMP.Mpn.mul1Loop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mul1Loop_step

/-- info: 'IxMP.Mpn.mul_pow_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Mpn.mul_pow_succ

/-- info: 'IxMP.Mpn.mulRowLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulRowLoop_post

/-- info: 'IxMP.Mpn.mulRowLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulRowLoop_step

/-- info: 'IxMP.Mpn.mulWide_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulWide_le

/-- info: 'IxMP.Mpn.natOfWindow_set_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_set_outside

/-- info: 'IxMP.Mpn.pow_split' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Mpn.pow_split

/-- info: 'IxMP.Mpn.qhat_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Mpn.qhat_eq

/-- info: 'IxMP.Mpn.rshift_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.rshift_limb

/-- info: 'IxMP.Mpn.rshiftLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.rshiftLoop_post

/-- info: 'IxMP.Mpn.rshiftLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.rshiftLoop_step

/-- info: 'IxMP.Mpn.size_emptyWithCapacity' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Mpn.size_emptyWithCapacity

/-- info: 'IxMP.Mpn.sub_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sub_limb

/-- info: 'IxMP.Mpn.subMul1Loop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMul1Loop_post

/-- info: 'IxMP.Mpn.subMul1Loop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMul1Loop_step

/-- info: 'IxMP.Mpn.subMulRowLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMulRowLoop_post

/-- info: 'IxMP.Mpn.subMulRowLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMulRowLoop_step

/-- info: 'IxMP.Mpn.subNInLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subNInLoop_post

/-- info: 'IxMP.Mpn.subNInLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subNInLoop_step

/-- info: 'IxMP.Mpn.subNLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subNLoop_post

/-- info: 'IxMP.Mpn.subNLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subNLoop_step

/-- info: 'IxMP.Mpn.subPushLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subPushLoop_post

/-- info: 'IxMP.Mpn.subPushLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subPushLoop_step

/-- info: 'IxMP.Mpn.toNat_63_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toNat_63_sub

/-- info: 'IxMP.Mpn.toNat_add01' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toNat_add01

/-- info: 'IxMP.Mpn.toNat_bool01' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Mpn.toNat_bool01

/-- info: 'IxMP.Mpn.toNat_ite01' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Mpn.toNat_ite01

/-- info: 'IxMP.Mpn.toNat_shlOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toNat_shlOut

/-- info: 'IxMP.Mpn.toNat_shrIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toNat_shrIn

/-- info: 'IxMP.Mpn.u64_toNat_lt' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Mpn.u64_toNat_lt

/-- info: 'IxMP.Mpn.u64_toNat_sub' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Mpn.u64_toNat_sub

/-- info: 'IxMP.Natural.andList_nil_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.andList_nil_right

/-- info: 'IxMP.Natural.andLoop_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.andLoop_toList

/-- info: 'IxMP.Natural.base_le_natOfWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.base_le_natOfWindow

/-- info: 'IxMP.Natural.chunk_toNat' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.chunk_toNat

/-- info: 'IxMP.Natural.decLoop_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.decLoop_decreasing

/-- info: 'IxMP.Natural.decLoop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.decLoop_eq

/-- info: 'IxMP.Natural.divLimbCore_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.divLimbCore_spec

/-- info: 'IxMP.Natural.div_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.div_scaled

/-- info: 'IxMP.Natural.drop_cons' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.drop_cons

/-- info: 'IxMP.Natural.drop_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.drop_nil

/-- info: 'IxMP.Natural.land_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.land_limb

/-- info: 'IxMP.Natural.le_natOfLimbs_of_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.le_natOfLimbs_of_canonical

/-- info: 'IxMP.Natural.limbAt_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.limbAt_pop

/-- info: 'IxMP.Natural.lor_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.lor_limb

/-- info: 'IxMP.Natural.lshiftLoop_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.lshiftLoop_limbs

/-- info: 'IxMP.Natural.natOfLimbs_addCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addCore

/-- info: 'IxMP.Natural.natOfLimbs_addPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addPush

/-- info: 'IxMP.Natural.natOfLimbs_andList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_andList

/-- info: 'IxMP.Natural.natOfLimbs_divLimbsN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_divLimbsN

/-- info: 'IxMP.Natural.natOfLimbs_drop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_drop_eq

/-- info: 'IxMP.Natural.natOfLimbs_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_drop

/-- info: 'IxMP.Natural.natOfLimbs_empty' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_empty

/-- info: 'IxMP.Natural.natOfLimbs_lt_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_lt_size

/-- info: 'IxMP.Natural.natOfLimbs_modLimbsN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_modLimbsN

/-- info: 'IxMP.Natural.natOfLimbs_natLimbsPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_natLimbsPush

/-- info: 'IxMP.Natural.natOfLimbs_of_size_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_of_size_zero

/-- info: 'IxMP.Natural.natOfLimbs_orList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_orList

/-- info: 'IxMP.Natural.natOfLimbs_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_pop

/-- info: 'IxMP.Natural.natOfLimbs_replicate_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_replicate_zero

/-- info: 'IxMP.Natural.natOfLimbs_size1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_size1

/-- info: 'IxMP.Natural.natOfLimbs_size2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_size2

/-- info: 'IxMP.Natural.natOfLimbs_subCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_subCore

/-- info: 'IxMP.Natural.natOfLimbs_subPush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_subPush

/-- info: 'IxMP.Natural.natOfLimbs_xorList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_xorList

/-- info: 'IxMP.Natural.natOfWindow_push_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfWindow_push_zero

/-- info: 'IxMP.Natural.normalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.normalize_spec

/-- info: 'IxMP.Natural.orList_nil_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.orList_nil_right

/-- info: 'IxMP.Natural.orLoop_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.orLoop_toList

/-- info: 'IxMP.Natural.padDigits_eq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Natural.padDigits_eq

/-- info: 'IxMP.Natural.pow_split_k' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Natural.pow_split_k

/-- info: 'IxMP.Natural.size_appendFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.size_appendFrom

/-- info: 'IxMP.Natural.toDigits_mul_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toDigits_mul_pow_add

/-- info: 'IxMP.Natural.toList_appendFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toList_appendFrom

/-- info: 'IxMP.Natural.toList_emptyWithCapacity' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.toList_emptyWithCapacity

/-- info: 'IxMP.Natural.toList_push1' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.toList_push1

/-- info: 'IxMP.Natural.toList_push2' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.toList_push2

/-- info: 'IxMP.Natural.toList_push_empty' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.toList_push_empty

/-- info: 'IxMP.Natural.toList_zeroPush' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Natural.toList_zeroPush

/-- info: 'IxMP.Natural.toNat_eq_zero_of_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_eq_zero_of_size

/-- info: 'IxMP.Natural.toNat_hAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_hAdd

/-- info: 'IxMP.Natural.toNat_hSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_hSub

/-- info: 'IxMP.Natural.toNat_limbOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_limbOf

/-- info: 'IxMP.Natural.toNat_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_lt

/-- info: 'IxMP.Natural.toNat_ofNat_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_ofNat_mod

/-- info: 'IxMP.Natural.toNat_of_size_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_of_size_one

/-- info: 'IxMP.Natural.toNat_pos_of_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_pos_of_size

/-- info: 'IxMP.Natural.toNat_ten' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.toNat_ten

/-- info: 'IxMP.Natural.toNat_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_zero

/-- info: 'IxMP.Natural.toNat_zeroOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_zeroOf

/-- info: 'IxMP.Natural.trimLen_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.trimLen_spec

/-- info: 'IxMP.Natural.wordDigits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.wordDigits_eq

/-- info: 'IxMP.Natural.xor_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.xor_limb

/-- info: 'IxMP.Natural.xorList_nil_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.xorList_nil_right

/-- info: 'IxMP.Natural.xorLoop_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.xorLoop_toList

/-! ## Straight-line division by a limb (`IxMP.Nat.DivSmall`) -/

/-- info: 'IxMP.Natural.clz_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.clz_norm

/-- info: 'IxMP.Natural.div21_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.div21_arith

/-- info: 'IxMP.Natural.div2_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.div2_arith

/-- info: 'IxMP.Natural.div21_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.div21_step

/-- info: 'IxMP.Natural.divW_modW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.divW_modW

/-- info: 'IxMP.Natural.toNat_divW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_divW

/-- info: 'IxMP.Natural.toNat_modW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_modW

/-! ## Two limbs by two limbs (`IxMP.Nat.Div`: `div22`, `mod22`; `IxMP.Nat.Proof.Div22`) -/

/-- info: 'IxMP.Natural.zero_word_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.zero_word_le_one

/-- info: 'IxMP.Natural.check22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.check22

/-- info: 'IxMP.Natural.lt22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.lt22

/-- info: 'IxMP.Natural.carry22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.carry22

/-- info: 'IxMP.Natural.divMod_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.divMod_of_check

/-- info: 'IxMP.Natural.divMod_of_check1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.divMod_of_check1

/-- info: 'IxMP.Natural.toNat_word_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_word_sub_one

/-- info: 'IxMP.Natural.divN_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.divN_ok

/-- info: 'IxMP.Natural.toNat_limbs2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_limbs2

/-- info: 'IxMP.Natural.toNat_push2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_push2

/-- info: 'IxMP.Natural.toNat_div22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_div22

/-- info: 'IxMP.Natural.toNat_mod22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_mod22

/-! ## Quotient and remainder from one long division (`IxMP.Natural.divMod`) -/

/-- info: 'IxMP.Natural.divMod_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.divMod_ok

/-- info: 'IxMP.Natural.toNat_divMod_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_divMod_fst

/-- info: 'IxMP.Natural.toNat_divMod_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_divMod_snd

/-! ## Divide-and-conquer decimal printing (`IxMP.Nat.Decimal`: `decTop`, `decPad`, `padLoop`, `chunkPow`) -/

/-- info: 'IxMP.Natural.window_push_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.window_push_zero

/-- info: 'IxMP.Natural.padDigitsNat_succ' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.padDigitsNat_succ

/-- info: 'IxMP.Natural.padDigitsNat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.padDigitsNat_add

/-- info: 'IxMP.Natural.padLoop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.padLoop_eq

/-- info: 'IxMP.Natural.chunkCount_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Natural.chunkCount_eq

/-- info: 'IxMP.Natural.toNat_chunkPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_chunkPow

/-- info: 'IxMP.Natural.decPad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.decPad_eq

/-- info: 'IxMP.Natural.decTop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.decTop_eq

/-! ## Rule R15: `decLoop` by a step bound -/

/-- info: 'IxMP.Natural.decLoopF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.decLoopF_eq

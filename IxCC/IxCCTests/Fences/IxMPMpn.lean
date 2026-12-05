import IxMP.Mpn.Proof.Add
import IxMP.Mpn.Proof.Sub
import IxMP.Mpn.Proof.Cmp
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Mpn.Proof.Mul
import IxMP.Nat.Proof.Mul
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
step), `pow`, the straight-line `add11`, `sub11`, `sub22`, `sub21`, `mul11`). Every theorem depends on a subset of
`[propext, Classical.choice, Quot.sound]`: no `sorryAx`, no `Lean.ofReduceBool` /
`Lean.trustCompiler`, no custom axiom. Expected messages are verbatim. -/

/-- info: 'IxMP.Mpn.addHi_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addHi_spec

/-- info: 'IxMP.Mpn.subHi_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subHi_spec

/-- info: 'IxMP.Mpn.addN_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addN_spec

/-- info: 'IxMP.Mpn.natOfWindow_addN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_addN

/-- info: 'IxMP.Mpn.addNIn_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addNIn_spec

/-- info: 'IxMP.Mpn.natOfWindow_addNIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_addNIn

/-- info: 'IxMP.Mpn.subN_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subN_spec

/-- info: 'IxMP.Mpn.natOfWindow_subN_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_subN_of_le

/-- info: 'IxMP.Mpn.subNIn_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subNIn_spec

/-- info: 'IxMP.Mpn.natOfWindow_subNIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_subNIn

/-- info: 'IxMP.Mpn.cmpN_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.cmpN_eq

/-- info: 'IxMP.Natural.natOfLimbs_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_normalize

/-- info: 'IxMP.Natural.canonical_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.canonical_normalize

/-- info: 'IxMP.Natural.toNat_ofLimbs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_ofLimbs

/-- info: 'IxMP.Natural.natOfLimbs_addLimbs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addLimbs

/-- info: 'IxMP.Natural.toNat_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_add

/-- info: 'IxMP.Natural.natOfLimbs_subLimbs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_subLimbs

/-- info: 'IxMP.Natural.toNat_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_sub

/-- info: 'IxMP.Natural.cmpLimbs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.cmpLimbs_eq

/-- info: 'IxMP.Natural.cmp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.cmp_eq

/-- info: 'IxMP.Natural.beq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.beq_eq

/-- info: 'IxMP.Natural.blt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.blt_eq

/-- info: 'IxMP.Natural.ble_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.ble_eq

/-- info: 'IxMP.Mpn.mul_limb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mul_limb

/-- info: 'IxMP.Mpn.addMul_limb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMul_limb

/-- info: 'IxMP.Mpn.subMul_limb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMul_limb

/-- info: 'IxMP.Mpn.mul1_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mul1_spec

/-- info: 'IxMP.Mpn.addMul1_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMul1_spec

/-- info: 'IxMP.Mpn.subMul1_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMul1_spec

/-- info: 'IxMP.Natural.mulRows_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.mulRows_spec

/-- info: 'IxMP.Natural.natOfLimbs_mulLimbs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_mulLimbs

/-- info: 'IxMP.Natural.toNat_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_mul

/-- info: 'IxMP.Natural.toNat_hMul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_hMul

/-- info: 'IxMP.Mpn.carryBit_of_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.carryBit_of_le_one

/-- info: 'IxMP.Mpn.addCarryLo_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addCarryLo_eq

/-- info: 'IxMP.Mpn.addCarryOut_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addCarryOut_eq

/-- info: 'IxMP.Mpn.subBorrowLo_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subBorrowLo_eq

/-- info: 'IxMP.Mpn.subBorrowOut_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subBorrowOut_eq

/-- info: 'IxMP.Mpn.mulRow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulRow_spec

/-- info: 'IxMP.Mpn.addMulRow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMulRow_spec

/-- info: 'IxMP.Mpn.addCarry_limb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addCarry_limb

/-- info: 'IxMP.Mpn.subBorrow_limb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subBorrow_limb

/-- info: 'IxMP.Mpn.recip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.recip_spec

/-- info: 'IxMP.Mpn.div_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.div_limb

/-- info: 'IxMP.Mpn.divRem1N_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divRem1N_spec

/-- info: 'IxMP.Mpn.addPush_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addPush_spec

/-- info: 'IxMP.Mpn.subPush_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subPush_spec

/-- info: 'IxMP.Natural.natOfLimbs_addLimbsIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addLimbsIn

/-- info: 'IxMP.Natural.toNat_addIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_addIn

/-- info: 'IxMP.Natural.natOfLimbs_subLimbsIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_subLimbsIn

/-- info: 'IxMP.Natural.toNat_subIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_subIn

/-- info: 'IxMP.Natural.toDecimalChars_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toDecimalChars_eq

/-- info: 'IxMP.Natural.toDecimal_eq_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toDecimal_eq_repr

/-- info: 'IxMP.Mpn.lshiftPush_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lshiftPush_spec

/-- info: 'IxMP.Mpn.rshiftPush_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.rshiftPush_spec

/-- info: 'IxMP.Natural.divLimb_modLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.divLimb_modLimb

/-- info: 'IxMP.Natural.toNat_divLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_divLimb

/-- info: 'IxMP.Natural.toNat_modLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_modLimb

/-- info: 'IxMP.Natural.natOfLimbs_addLimbsPush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addLimbsPush

/-- info: 'IxMP.Natural.natOfLimbs_subLimbsPush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_subLimbsPush

/-- info: 'IxMP.Natural.toNat_shiftLeft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_shiftLeft

/-- info: 'IxMP.Natural.toNat_shiftRight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_shiftRight

/-- info: 'IxMP.Natural.toNat_pred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_pred

/-- info: 'IxMP.Natural.toNat_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_ofNat

/-- info: 'IxMP.Natural.toNat_log2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_log2

/-- info: 'IxMP.Natural.toNat_land' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_land

/-- info: 'IxMP.Natural.toNat_lor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_lor

/-- info: 'IxMP.Natural.toNat_xor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_xor

/-- info: 'IxMP.Mpn.subMulRow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMulRow_spec

/-- info: 'IxMP.Mpn.addRow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addRow_spec

/-- info: 'IxMP.Mpn.sel_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.sel_toNat

/-- info: 'IxMP.Mpn.borrow2_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.borrow2_spec

/-- info: 'IxMP.Mpn.qhat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.qhat_spec

/-- info: 'IxMP.Mpn.natOfWindow_top3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_top3

/-- info: 'IxMP.Mpn.natOfWindow_top2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_top2

/-- info: 'IxMP.Mpn.addBackLoop_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addBackLoop_post

/-- info: 'IxMP.Mpn.divLoop_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divLoop_post

/-- info: 'IxMP.Natural.limbAt_lshiftPush' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.limbAt_lshiftPush

/-- info: 'IxMP.Natural.popTo_spec' depends on axioms: [propext, Quot.sound] -/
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

/-- info: 'IxMP.Natural.toNat_powLoop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_powLoop

/-- info: 'IxMP.Natural.toNat_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_pow

/-- info: 'IxMP.Natural.toNat_hPow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_hPow

/-- info: 'IxMP.Natural.mask_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.mask_toNat

/-- info: 'IxMP.Natural.natOfLimbs_add11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_add11

/-- info: 'IxMP.Natural.natOfLimbs_sub11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_sub11

/-- info: 'IxMP.Natural.natOfLimbs_sub22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_sub22

/-- info: 'IxMP.Natural.natOfLimbs_mul11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_mul11

/-- info: 'IxMP.Natural.natOfLimbs_sub21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_sub21

/-- info: 'IxMP.Natural.sub2_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.sub2_words

/-- info: 'IxMP.Mpn.recipSlow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.recipSlow_spec

/-- info: 'IxMP.Mpn.recipOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.recipOk_spec

/-- info: 'IxMP.Natural.toNat_wordGcd_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_wordGcd_lt

/-- info: 'IxMP.Natural.toNat_wordGcd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_wordGcd

/-- info: 'IxMP.Natural.toNat_push1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_push1

/-- info: 'IxMP.Natural.toNat_limb0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_limb0

/-- info: 'IxMP.Natural.size_le_one_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.size_le_one_of_lt

/-- info: 'IxMP.Natural.toNat_gcdLimb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_gcdLimb

/-- info: 'IxMP.Natural.toNat_mulLimbN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_mulLimbN

/-- info: 'IxMP.Natural.matOk_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.matOk_spec

/-- info: 'IxMP.Natural.gcd_unimodular' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.gcd_unimodular

/-- info: 'IxMP.Natural.gcd_lehmer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.gcd_lehmer

/-- info: 'IxMP.Natural.lt_of_blt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.lt_of_blt

/-- info: 'IxMP.Natural.mod_lt_of_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.mod_lt_of_size

/-- info: 'IxMP.Natural.toNat_gcd_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_gcd_lt

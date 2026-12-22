import IxMP.Spec.Int
import IxMP.Int.Proof.Ops
import IxMP.Int.Proof.Pow
import IxMP.Int.Proof.Div
import IxMP.Int.Proof.More

/-! Exact axiom fences for IxMP's integers (lane A): the `Int` operation table and its edge cases
(`IxMP.Spec.IntOp`: Lean's `Int` functions, the four division conventions), and `IxMP.Integer`
(sign and magnitude over `IxMP.Natural`): its value and round trips (`toInt_mk'`, `toInt_inj`,
`toInt_ofInt`, `ofInt_toInt`) and the operations, each equal to Lean's with no side condition
(`toInt_neg`, `toNat_natAbs`, `toInt_ofNat`, `toInt_negSucc`, `toNat_toNatural`, `toInt_add`,
`toInt_sub`, `toInt_mul` with the one-limb fast path, `cmp_eq`, `beq_eq`, `blt_eq`, `ble_eq`,
`nonneg_eq`, `toInt_pow`), and the four division conventions over any natural division with Lean's
meaning (`NatDivModOk`: `toInt_edivWith`, `toInt_emodWith`, `toInt_tdivWith`, `toInt_tmodWith`,
`toInt_fdivWith`, `toInt_fmodWith`, `toInt_bdivWith`, `toInt_bmodWith`) and on lane M's `Natural.div`/`mod`
(`toInt_ediv` … `toInt_bmod`, `toInt_hDiv`, `toInt_hMod`), and the rest of the table (`toInt_sign`, `toInt_not`,
`toInt_shiftRight`, `toInt_shiftLeft`, `toNat_gcd`, `toNat_lcm`, `toNat?_eq`, `toDecimal_eq_repr`,
`toInt_divExact`), the pairs of one division (`toInt_tdivTmod`, `toInt_edivEmod`, `toInt_fdivFmod`,
`toInt_bdivBmod`, with `…_eq` to the single operations). Every theorem depends on a
subset of `[propext, Classical.choice, Quot.sound]`: no
`sorryAx`, no `Lean.ofReduceBool` / `Lean.trustCompiler`, no custom axiom. Expected messages are
verbatim. -/

/-- info: 'IxMP.Spec.IntOp.mem_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.mem_all

/-- info: 'IxMP.Spec.IntOp.sem_negSucc' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_negSucc

/-- info: 'IxMP.Spec.IntOp.sem_neg_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_neg_zero

/-- info: 'IxMP.Spec.IntOp.sem_natAbs_neg' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_natAbs_neg

/-- info: 'IxMP.Spec.IntOp.sem_toNat_of_nonpos' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_toNat_of_nonpos

/-- info: 'IxMP.Spec.IntOp.sem_pow_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_pow_zero

/-- info: 'IxMP.Spec.IntOp.natAbs_pow' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.natAbs_pow

/-- info: 'IxMP.Spec.IntOp.sem_ediv_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_ediv_zero

/-- info: 'IxMP.Spec.IntOp.sem_emod_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_emod_zero

/-- info: 'IxMP.Spec.IntOp.ediv_emod' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.ediv_emod

/-- info: 'IxMP.Spec.IntOp.emod_nonneg' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.emod_nonneg

/-- info: 'IxMP.Spec.IntOp.emod_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.emod_lt

/-- info: 'IxMP.Spec.IntOp.ediv_neg' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.ediv_neg

/-- info: 'IxMP.Spec.IntOp.emod_neg' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.emod_neg

/-- info: 'IxMP.Spec.IntOp.sem_tdiv_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_tdiv_zero

/-- info: 'IxMP.Spec.IntOp.sem_tmod_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_tmod_zero

/-- info: 'IxMP.Spec.IntOp.tdiv_tmod' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.tdiv_tmod

/-- info: 'IxMP.Spec.IntOp.natAbs_tmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.natAbs_tmod

/-- info: 'IxMP.Spec.IntOp.tmod_nonneg' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.tmod_nonneg

/-- info: 'IxMP.Spec.IntOp.sem_fdiv_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_fdiv_zero

/-- info: 'IxMP.Spec.IntOp.sem_fmod_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_fmod_zero

/-- info: 'IxMP.Spec.IntOp.fdiv_fmod' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.fdiv_fmod

/-- info: 'IxMP.Spec.IntOp.fmod_nonneg_of_pos' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.fmod_nonneg_of_pos

/-- info: 'IxMP.Spec.IntOp.fmod_lt_of_pos' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.fmod_lt_of_pos

/-- info: 'IxMP.Spec.IntOp.sem_bdiv_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_bdiv_zero

/-- info: 'IxMP.Spec.IntOp.sem_bmod_zero' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sem_bmod_zero

/-- info: 'IxMP.Spec.IntOp.bdiv_bmod' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.bdiv_bmod

/-- info: 'IxMP.Spec.IntOp.le_bmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.le_bmod

/-- info: 'IxMP.Spec.IntOp.bmod_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.bmod_lt

/-- info: 'IxMP.Spec.IntOp.divExact_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.divExact_eq

/-- info: 'IxMP.Integer.natural_toNat_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.natural_toNat_eq_zero_iff

/-- info: 'IxMP.Integer.natural_eq_of_toNat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.natural_eq_of_toNat_eq

/-- info: 'IxMP.Integer.natural_toNat_of_size_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.natural_toNat_of_size_one

/-- info: 'IxMP.Integer.signed_false' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.signed_false

/-- info: 'IxMP.Integer.signed_true' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.signed_true

/-- info: 'IxMP.Integer.toInt_def' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.toInt_def

/-- info: 'IxMP.Integer.toInt_mk'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_mk'

/-- info: 'IxMP.Integer.mag_mk'' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.mag_mk'

/-- info: 'IxMP.Integer.toInt_ofNatural' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.toInt_ofNatural

/-- info: 'IxMP.Integer.natAbs_toInt' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.natAbs_toInt

/-- info: 'IxMP.Integer.pos_of_isNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.pos_of_isNeg

/-- info: 'IxMP.Integer.isNeg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.isNeg_iff

/-- info: 'IxMP.Integer.ext' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.ext

/-- info: 'IxMP.Integer.toInt_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_inj

/-- info: 'IxMP.Integer.toInt_ofInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_ofInt

/-- info: 'IxMP.Integer.ofInt_toInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.ofInt_toInt

/-- info: 'IxMP.Integer.toInt_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_neg

/-- info: 'IxMP.Integer.toNat_natAbs' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.toNat_natAbs

/-- info: 'IxMP.Integer.toInt_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_ofNat

/-- info: 'IxMP.Integer.toInt_negSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_negSucc

/-- info: 'IxMP.Integer.toNat_toNatural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat_toNatural

/-- info: 'IxMP.Integer.toInt_addGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_addGen

/-- info: 'IxMP.Integer.toInt_subGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_subGen

/-- info: 'IxMP.Integer.toInt_mulGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_mulGen

/-- info: 'IxMP.Integer.toNat_ofLimbs_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat_ofLimbs_one

/-- info: 'IxMP.Integer.toNat_ofLimbs_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat_ofLimbs_two

/-- info: 'IxMP.Integer.add_two_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.add_two_limbs

/-- info: 'IxMP.Integer.mul_two_limbs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxMP.Integer.mul_two_limbs

/-- info: 'IxMP.Integer.flipIf_false' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.flipIf_false

/-- info: 'IxMP.Integer.flipIf_true' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.flipIf_true

/-- info: 'IxMP.Integer.signed_bne' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.signed_bne

/-- info: 'IxMP.Integer.toInt_addOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_addOne

/-- info: 'IxMP.Integer.toInt_mulOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_mulOne

/-- info: 'IxMP.Integer.toInt_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_add

/-- info: 'IxMP.Integer.toInt_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_sub

/-- info: 'IxMP.Integer.toInt_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_mul

/-- info: 'IxMP.Integer.cmp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.cmp_eq

/-- info: 'IxMP.Integer.beq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.beq_eq

/-- info: 'IxMP.Integer.blt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.blt_eq

/-- info: 'IxMP.Integer.ble_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.ble_eq

/-- info: 'IxMP.Integer.nonneg_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.nonneg_eq

/-- info: 'IxMP.Integer.toInt_hNeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_hNeg

/-- info: 'IxMP.Integer.toInt_hAdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_hAdd

/-- info: 'IxMP.Integer.toInt_hSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_hSub

/-- info: 'IxMP.Integer.toInt_hMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_hMul

/-- info: 'IxMP.Integer.toNat_div_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat_div_of_ok

/-- info: 'IxMP.Integer.toNat_mod_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat_mod_of_ok

/-- info: 'IxMP.Integer.toNat_succN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat_succN

/-- info: 'IxMP.Integer.signed_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.signed_zero

/-- info: 'IxMP.Integer.toInt_of_size_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_of_size_zero

/-- info: 'IxMP.Integer.pos_of_size_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.pos_of_size_ne

/-- info: 'IxMP.Integer.neg_ediv_emod_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.neg_ediv_emod_nat

/-- info: 'IxMP.Integer.toInt_edivWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_edivWith

/-- info: 'IxMP.Integer.toInt_emodWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_emodWith

/-- info: 'IxMP.Integer.toInt_tdivWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_tdivWith

/-- info: 'IxMP.Integer.toInt_tmodWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_tmodWith

/-- info: 'IxMP.Integer.toInt_fdivWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_fdivWith

/-- info: 'IxMP.Integer.toInt_fmodWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_fmodWith

/-- info: 'IxMP.Integer.emodWith_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.emodWith_nat

/-- info: 'IxMP.Integer.toInt_bmodWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_bmodWith

/-- info: 'IxMP.Integer.toInt_bdivWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_bdivWith

/-- info: 'IxMP.Integer.toNat_powLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat_powLoop

/-- info: 'IxMP.Integer.toInt_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_pow

/-- info: 'IxMP.Integer.natDivModOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.natDivModOk

/-- info: 'IxMP.Integer.toInt_ediv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_ediv

/-- info: 'IxMP.Integer.toInt_emod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_emod

/-- info: 'IxMP.Integer.toInt_tdiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_tdiv

/-- info: 'IxMP.Integer.toInt_tmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_tmod

/-- info: 'IxMP.Integer.toInt_fdiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_fdiv

/-- info: 'IxMP.Integer.toInt_fmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_fmod

/-- info: 'IxMP.Integer.toInt_bdiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_bdiv

/-- info: 'IxMP.Integer.toInt_bmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_bmod

/-- info: 'IxMP.Integer.toInt_hDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_hDiv

/-- info: 'IxMP.Integer.toInt_hMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_hMod

/-- info: 'IxMP.Integer.ediv_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.ediv_eq_with

/-- info: 'IxMP.Integer.emod_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.emod_eq_with

/-- info: 'IxMP.Integer.tdiv_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.tdiv_eq_with

/-- info: 'IxMP.Integer.tmod_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.tmod_eq_with

/-- info: 'IxMP.Integer.fdiv_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.fdiv_eq_with

/-- info: 'IxMP.Integer.fmod_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.fmod_eq_with

/-- info: 'IxMP.Integer.bmod_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.bmod_eq_with

/-- info: 'IxMP.Integer.bdiv_eq_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.bdiv_eq_with

/-- info: 'IxMP.Integer.divMod_fst_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.divMod_fst_eq

/-- info: 'IxMP.Integer.divMod_snd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.divMod_snd_eq

/-- info: 'IxMP.Integer.edivEmod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.edivEmod_eq

/-- info: 'IxMP.Integer.tdivTmod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.tdivTmod_eq

/-- info: 'IxMP.Integer.fdivFmod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.fdivFmod_eq

/-- info: 'IxMP.Integer.bdivBmod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.bdivBmod_eq

/-- info: 'IxMP.Integer.toInt_tdivTmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_tdivTmod

/-- info: 'IxMP.Integer.toInt_edivEmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_edivEmod

/-- info: 'IxMP.Integer.toInt_fdivFmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_fdivFmod

/-- info: 'IxMP.Integer.toInt_bdivBmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_bdivBmod

/-- info: 'IxMP.Spec.IntOp.not_ofNat' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.not_ofNat

/-- info: 'IxMP.Spec.IntOp.not_negSucc' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.not_negSucc

/-- info: 'IxMP.Spec.IntOp.shiftRight_ofNat' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.shiftRight_ofNat

/-- info: 'IxMP.Spec.IntOp.shiftRight_negSucc' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.shiftRight_negSucc

/-- info: 'IxMP.Spec.IntOp.shiftLeft_ofNat' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.shiftLeft_ofNat

/-- info: 'IxMP.Spec.IntOp.shiftLeft_negSucc' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.shiftLeft_negSucc

/-- info: 'IxMP.Spec.IntOp.gcd_def' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.gcd_def

/-- info: 'IxMP.Spec.IntOp.lcm_def' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.lcm_def

/-- info: 'IxMP.Spec.IntOp.sign_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sign_zero

/-- info: 'IxMP.Spec.IntOp.sign_negSucc' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sign_negSucc

/-- info: 'IxMP.Spec.IntOp.sign_succ' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.sign_succ

/-- info: 'IxMP.Spec.IntOp.toNat?_negSucc' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.toNat?_negSucc

/-- info: 'IxMP.Spec.IntOp.toNat?_ofNat' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.toNat?_ofNat

/-- info: 'IxMP.Spec.IntOp.repr_ofNat' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.repr_ofNat

/-- info: 'IxMP.Spec.IntOp.repr_negSucc' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Spec.IntOp.repr_negSucc

/-- info: 'IxMP.Integer.exists_succ_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.exists_succ_of_pos

/-- info: 'IxMP.Integer.neg_natCast_succ' does not depend on any axioms -/
#guard_msgs in #print axioms IxMP.Integer.neg_natCast_succ

/-- info: 'IxMP.Integer.toInt_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_sign

/-- info: 'IxMP.Integer.toInt_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_not

/-- info: 'IxMP.Integer.toInt_shiftRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_shiftRight

/-- info: 'IxMP.Integer.toInt_shiftLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_shiftLeft

/-- info: 'IxMP.Integer.toNat_gcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat_gcd

/-- info: 'IxMP.Integer.toNat_lcm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat_lcm

/-- info: 'IxMP.Integer.toNat?_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toNat?_eq

/-- info: 'IxMP.Integer.toDecimalChars_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toDecimalChars_eq

/-- info: 'IxMP.Integer.toDecimal_eq_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toDecimal_eq_repr

/-- info: 'IxMP.Integer.toInt_divExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.toInt_divExact

/-- info: 'IxMP.Integer.beq_mulFast_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.beq_mulFast_div

/-- info: 'IxMP.Integer.beq_mulFast_div_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Integer.beq_mulFast_div_iff

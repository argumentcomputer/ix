import IxCC.Nat.Proof.Basic
import IxCC.Nat.Rep
import IxCC.Nat.Proof.Entry
import IxCC.Nat.Proof.Prim
import IxCC.Nat.Bootstrap
import IxCC.Rt.NatCells.Cell
import IxCC.Rt.Readback

/-! Exact Layer-1 axiom fences for the pure-Lean formally verified `IxCC.NatLib`
adapters (24 theorems across `LimbOps` and `Basic`), for the two representation
primitives of
arbitrary-precision `Nat` (`IxCC.Nat.Rep`, 54 theorems: the specification over limb lists,
`limbsBijection`, `toLimbs`, `ofLimbs` and their canonical equations), for the library's
entries over `Nat` (`IxCC.Nat.Proof.Entry`, 38 theorems: the adapter layer, one
equation per entry, `spec`), for the contract indexed by the evaluators' primitives
(`IxCC.Nat.Proof.Prim`, 7 theorems), for the five `LimbOps` word equations
(`IxCC.NatLib.Bootstrap`), and for the runtime `NatVal` representation, its `.rodata` encoders
and arbitrary-precision readback (`IxCC.Rt.NatCells.Cell`, `IxCC.Rt.Readback`).
Every theorem depends strictly on subsets of
`[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero
`Lean.ofReduceBool` / `Lean.trustCompiler`, zero custom axioms.
Expected messages are preserved verbatim. -/

/-! ### LimbOps (10 fences) -/

/-- info: 'IxCC.NatLib.addCarry64_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatLib.addCarry64_spec

/-- info: 'IxCC.NatLib.subBorrow64_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatLib.subBorrow64_spec

/-- info: 'IxCC.NatLib.mulWide64_spec' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.NatLib.mulWide64_spec

/-- info: 'IxCC.NatLib.divWide64_fst' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.NatLib.divWide64_fst

/-- info: 'IxCC.NatLib.divWide64_snd' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.NatLib.divWide64_snd

/-- info: 'IxCC.NatLib.divWide64_spec' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.NatLib.divWide64_spec

/-- info: 'IxCC.NatLib.clz64_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatLib.clz64_zero

/-- info: 'IxCC.NatLib.clz64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.clz64_spec

/-- info: 'IxCC.NatLib.clz64_shift_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.clz64_shift_norm

/-- info: 'IxCC.NatLib.mulAddCarry64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.mulAddCarry64_spec

/-! ### Basic (14 fences) -/

/-- info: 'IxCC.NatLib.wf_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatLib.wf_zero

/-- info: 'IxCC.NatLib.wf_one' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatLib.wf_one

/-- info: 'IxCC.NatLib.toNat_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.toNat_inj

/-- info: 'IxCC.NatLib.wf_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.wf_normalize

/-- info: 'IxCC.NatLib.toNat_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.toNat_normalize

/-- info: 'IxCC.NatLib.normalize_of_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.normalize_of_wf

/-- info: 'IxCC.NatLib.wf_ofUInt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.wf_ofUInt64

/-- info: 'IxCC.NatLib.toNat_ofUInt64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.toNat_ofUInt64

/-- info: 'IxCC.NatLib.wf_ofSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.wf_ofSmall

/-- info: 'IxCC.NatLib.toNat_ofSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.toNat_ofSmall

/-- info: 'IxCC.NatLib.wf_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.wf_ofNat

/-- info: 'IxCC.NatLib.toNat_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.toNat_ofNat

/-- info: 'IxCC.NatLib.toSmall?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.toSmall?_spec

/-- info: 'IxCC.NatLib.testBit_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.testBit_toNat

/-! ### Representation primitives `toLimbs` / `ofLimbs` (`IxCC.Nat.Rep`, 54 fences) -/

/-- info: 'IxCC.NatRep.limbBase_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.limbBase_eq

/-- info: 'IxCC.NatRep.limbBase_pos' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.limbBase_pos

/-- info: 'IxCC.NatRep.one_lt_limbBase' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.one_lt_limbBase

/-- info: 'IxCC.NatRep.natOfLimbs_nil' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.natOfLimbs_nil

/-- info: 'IxCC.NatRep.natOfLimbs_cons' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.natOfLimbs_cons

/-- info: 'IxCC.NatRep.limbsFuel_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.limbsFuel_zero

/-- info: 'IxCC.NatRep.limbsFuel_succ' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.limbsFuel_succ

/-- info: 'IxCC.NatRep.limbsFuel_zero_right' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.limbsFuel_zero_right

/-- info: 'IxCC.NatRep.limbsFuel_succ_of_ne' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.limbsFuel_succ_of_ne

/-- info: 'IxCC.NatRep.div_limbBase_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.div_limbBase_le

/-- info: 'IxCC.NatRep.natOfLimbs_limbsFuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.natOfLimbs_limbsFuel

/-- info: 'IxCC.NatRep.limbsFuel_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatRep.limbsFuel_lt

/-- info: 'IxCC.NatRep.limbsFuel_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.limbsFuel_ne_nil

/-- info: 'IxCC.NatRep.limbsFuel_getLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.limbsFuel_getLast

/-- info: 'IxCC.NatRep.canonical_limbsFuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.canonical_limbsFuel

/-- info: 'IxCC.NatRep.natOfLimbs_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.natOfLimbs_pos

/-- info: 'IxCC.NatRep.canonical_tail' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatRep.canonical_tail

/-- info: 'IxCC.NatRep.limbsFuel_natOfLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.limbsFuel_natOfLimbs

/-- info: 'IxCC.NatRep.limbsBijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.limbsBijection

/-- info: 'IxCC.NatRep.natOfLimbs_limbsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.natOfLimbs_limbsOf

/-- info: 'IxCC.NatRep.canonical_limbsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.canonical_limbsOf

/-- info: 'IxCC.NatRep.limbsOf_natOfLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.limbsOf_natOfLimbs

/-- info: 'IxCC.NatRep.limbsFuel_eq_limbsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.limbsFuel_eq_limbsOf

/-- info: 'IxCC.NatRep.limbsOf_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.limbsOf_zero

/-- info: 'IxCC.NatRep.limbsOf_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.limbsOf_of_ne

/-- info: 'IxCC.NatRep.natOfLimbs_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.natOfLimbs_inj

/-- info: 'IxCC.NatRep.natOfLimbs_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.natOfLimbs_lt

/-- info: 'IxCC.NatRep.le_natOfLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.le_natOfLimbs

/-- info: 'IxCC.NatRep.toLimbsFuel_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.toLimbsFuel_zero

/-- info: 'IxCC.NatRep.toLimbsFuel_succ' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.toLimbsFuel_succ

/-- info: 'IxCC.NatRep.ofNat_mod_limbBase' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatRep.ofNat_mod_limbBase

/-- info: 'IxCC.NatRep.toNat_ofNat_of_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatRep.toNat_ofNat_of_lt

/-- info: 'IxCC.NatRep.toList_toLimbsFuel' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatRep.toList_toLimbsFuel

/-- info: 'IxCC.NatRep.toList_toLimbs' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatRep.toList_toLimbs

/-- info: 'IxCC.NatRep.map_toNat_map_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.map_toNat_map_ofNat

/-- info: 'IxCC.NatRep.map_ofNat_map_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.map_ofNat_map_toNat

/-- info: 'IxCC.NatRep.toLimbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.toLimbs_spec

/-- info: 'IxCC.NatRep.ofLimbs_mk_nil' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.ofLimbs_mk_nil

/-- info: 'IxCC.NatRep.ofLimbs_mk_cons' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.ofLimbs_mk_cons

/-- info: 'IxCC.NatRep.foldr_eq_natOfLimbs' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.foldr_eq_natOfLimbs

/-- info: 'IxCC.NatRep.ofLimbs_spec' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.ofLimbs_spec

/-- info: 'IxCC.NatRep.limbs_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.limbs_lt

/-- info: 'IxCC.NatRep.canonical_toLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.canonical_toLimbs

/-- info: 'IxCC.NatRep.ofLimbs_toLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.ofLimbs_toLimbs

/-- info: 'IxCC.NatRep.toLimbs_ofLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.toLimbs_ofLimbs

/-- info: 'IxCC.NatRep.toLimbs_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.toLimbs_inj

/-- info: 'IxCC.NatRep.toLimbs_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.toLimbs_zero

/-- info: 'IxCC.NatRep.toList_toLimbs_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.toList_toLimbs_of_ne

/-- info: 'IxCC.NatRep.lt_pow_size_toLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.lt_pow_size_toLimbs

/-- info: 'IxCC.NatRep.pow_size_toLimbs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.pow_size_toLimbs_le

/-- info: 'IxCC.NatRep.size_toLimbs_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.size_toLimbs_le_iff

/-- info: 'IxCC.NatRep.toLimbs_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.toLimbs_eqn

/-- info: 'IxCC.NatRep.ofLimbs_nil_eqn' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.NatRep.ofLimbs_nil_eqn

/-- info: 'IxCC.NatRep.ofLimbs_cons_eqn' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatRep.ofLimbs_cons_eqn

/-! ### Entries over `Nat` (`IxCC.Nat.Proof.Entry`, 38 fences) -/

/-- info: 'IxCC.NatEntry.getLimb_mk_cons_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatEntry.getLimb_mk_cons_zero

/-- info: 'IxCC.NatEntry.getLimb_mk_cons_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.getLimb_mk_cons_succ

/-- info: 'IxCC.NatEntry.toNatPrefix_mk_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.toNatPrefix_mk_cons

/-- info: 'IxCC.NatEntry.toNat_mk_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.toNat_mk_cons

/-- info: 'IxCC.NatEntry.ofLimbs_eq_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.ofLimbs_eq_toNat

/-- info: 'IxCC.NatEntry.toLimbsFuel_eq_ofNatLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.toLimbsFuel_eq_ofNatLoop

/-- info: 'IxCC.NatEntry.toLimbs_eq_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.toLimbs_eq_ofNat

/-- info: 'IxCC.NatEntry.wf_toLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.wf_toLimbs

/-- info: 'IxCC.NatEntry.toNat_toLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.toNat_toLimbs

/-- info: 'IxCC.NatEntry.toLimbs_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.toLimbs_toNat

/-- info: 'IxCC.NatEntry.toLimbs_ofLimbs_eq_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.toLimbs_ofLimbs_eq_normalize

/-- info: 'IxCC.NatEntry.canonical_of_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.canonical_of_wf

/-- info: 'IxCC.NatEntry.wf_of_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.wf_of_canonical

/-- info: 'IxCC.NatEntry.wf_iff_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.wf_iff_canonical

/-- info: 'IxCC.NatEntry.add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.add_eq

/-- info: 'IxCC.NatEntry.sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.sub_eq

/-- info: 'IxCC.NatEntry.pred_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.pred_eq

/-- info: 'IxCC.NatEntry.mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.mul_eq

/-- info: 'IxCC.NatEntry.div_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.div_eq

/-- info: 'IxCC.NatEntry.mod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.mod_eq

/-- info: 'IxCC.NatEntry.pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.pow_eq

/-- info: 'IxCC.NatEntry.gcd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.gcd_eq

/-- info: 'IxCC.NatEntry.cmp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.cmp_eq

/-- info: 'IxCC.NatEntry.beq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.beq_eq

/-- info: 'IxCC.NatEntry.ble_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.ble_eq

/-- info: 'IxCC.NatEntry.blt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.blt_eq

/-- info: 'IxCC.NatEntry.land_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.land_eq

/-- info: 'IxCC.NatEntry.lor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.lor_eq

/-- info: 'IxCC.NatEntry.xor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.xor_eq

/-- info: 'IxCC.NatEntry.shiftLeft_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.shiftLeft_eq

/-- info: 'IxCC.NatEntry.shiftLeft_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.shiftLeft_eq_mul

/-- info: 'IxCC.NatEntry.shiftRight_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.shiftRight_eq

/-- info: 'IxCC.NatEntry.shiftRight_eq_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.shiftRight_eq_div

/-- info: 'IxCC.NatEntry.log2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.log2_eq

/-- info: 'IxCC.NatEntry.toDecimal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.toDecimal_eq

/-- info: 'IxCC.NatEntry.ofDecimal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.ofDecimal_eq

/-- info: 'IxCC.NatEntry.ofDecimal_toDecimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.ofDecimal_toDecimal

/-- info: 'IxCC.NatEntry.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.spec

/-! ### The contract indexed by the primitives (`IxCC.Nat.Proof.Prim`, 7 fences) -/

/-- info: 'IxCC.NatEntry.div_eq_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.div_eq_sem

/-- info: 'IxCC.NatEntry.mod_eq_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.mod_eq_sem

/-- info: 'IxCC.NatEntry.shiftRight_eq_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.shiftRight_eq_sem

/-- info: 'IxCC.NatEntry.primEntry_eq_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.primEntry_eq_sem

/-- info: 'IxCC.NatEntry.primEntry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.primEntry_spec

/-- info: 'IxCC.NatEntry.primEntry_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.primEntry_isSome

/-- info: 'IxCC.NatEntry.primEntryName_isSome' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.NatEntry.primEntryName_isSome

/-! ### `IxCC.NatLib.Bootstrap` `LimbOps` Word Equation Fences -/

/-- info: 'IxCC.NatLib.Bootstrap.clz64_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatLib.Bootstrap.clz64_eqn

/-- info: 'IxCC.NatLib.Bootstrap.mulWide64_eqn' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.NatLib.Bootstrap.mulWide64_eqn

/-- info: 'IxCC.NatLib.Bootstrap.divWide64_eqn' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.NatLib.Bootstrap.divWide64_eqn

/-- info: 'IxCC.NatLib.Bootstrap.addCarry64_eqn' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatLib.Bootstrap.addCarry64_eqn

/-- info: 'IxCC.NatLib.Bootstrap.subBorrow64_eqn' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatLib.Bootstrap.subBorrow64_eqn

/-! ### `IxCC.Rt.NatCells.Cell` Representation & `.rodata` Literal Fences -/

/-- info: 'IxCC.Rt.NatCells.NatVal.low_bit_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.low_bit_small

/-- info: 'IxCC.Rt.NatCells.NatVal.low_bit_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.low_bit_big

/-- info: 'IxCC.Rt.NatCells.NatVal.both_small_iff_and_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.both_small_iff_and_odd

/-- info: 'IxCC.Rt.NatCells.NatVal.and_tz_one_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.and_tz_one_false_iff

/-- info: 'IxCC.Rt.NatCells.NatVal.and_tz_one_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.and_tz_one_true_iff

/-- info: 'IxCC.Rt.NatCells.NatVal.readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.readback

/-- info: 'IxCC.Rt.NatCells.NatVal.unique_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.unique_val

/-- info: 'IxCC.Rt.NatCells.NatVal.eq_one_iff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.eq_one_iff_zero

/-- info: 'IxCC.Rt.NatCells.NatVal.ofRodataLiteral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.ofRodataLiteral


/-! ### `IxCC.Rt.Readback` Arbitrary-Precision `readbackBig` Fences -/

/-- info: 'IxCC.Rt.readbackNatWord_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readbackNatWord_small

/-- info: 'IxCC.Rt.readbackBig_nat_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readbackBig_nat_small

/-- info: 'IxCC.Rt.readbackBig_ctor0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readbackBig_ctor0

/-- info: 'IxCC.Rt.readbackBig_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readbackBig_cell

/-- info: 'IxCC.Rt.readbackBig_nat_eq_readback_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readbackBig_nat_eq_readback_of_odd

/-- info: 'IxCC.Rt.readWordsList_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readWordsList_congr

/-- info: 'IxCC.Rt.readbackNatWord_congr_read64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readbackNatWord_congr_read64

/-- info: 'IxCC.Rt.readbackBig_congr_read64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readbackBig_congr_read64

/-! ### `IxCC.Rt.NatCells.Cell` Kernel-Evaluable `.rodata` `*K` & Readback Equivalence Fences -/

/-- info: 'IxCC.Rt.NatCells.encodeStaticLimbArrayK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.encodeStaticLimbArrayK_eq

/-- info: 'IxCC.Rt.NatCells.encodeNatLibLiteralK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.encodeNatLibLiteralK_eq

/-- info: 'IxCC.Rt.NatCells.addNatLibLiteralK_toRodataTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.addNatLibLiteralK_toRodataTable

/-- info: 'IxCC.Rt.NatCells.readWordsList_eq_readWordsRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.readWordsList_eq_readWordsRange

/-- info: 'IxCC.Rt.NatCells.limbsToNatList_eq_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.limbsToNatList_eq_toNat

/-- info: 'IxCC.Rt.NatCells.isCanonicalLimbsList_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.isCanonicalLimbsList_iff

/-- info: 'IxCC.Rt.NatCells.isCanonicalLimbsList_eq_isCanonicalNatCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.isCanonicalLimbsList_eq_isCanonicalNatCell

/-- info: 'IxCC.Rt.NatCells.readbackNatWord_eq_readbackNatCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.readbackNatWord_eq_readbackNatCell

/-- info: 'IxCC.Rt.NatCells.NatVal.readbackBig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.NatCells.NatVal.readbackBig

/-- info: 'IxCC.Rt.readbackBig_arr_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readbackBig_arr_even

/-- info: 'IxCC.Rt.readbackBig_arr_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.readbackBig_arr_odd

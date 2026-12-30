import IxCC.Rt.Proof.Mono
import IxCC.Cfg.Rc.Proof.Owned.Admission
import IxCC.Cfg.Rc.Proof.Check
import IxCC.Cfg.Rc.Proof.Native.Outcome
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.Admission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.CtorAdmission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarRaw
import IxCC.Cfg.Rc.Proof.Physical.ConsumedMarkers
import IxCC.Cfg.Rc.Proof.Physical.FusedLexical
import IxCC.Cfg.Rc.Proof.Physical.Placement
import IxCC.Rt.Rc.Gen.Proof.AllocatorReady

/-! Required axiom fences for raw 64-bit words on the reference-counted route (lane
`rc-raw-words`, `plans/ONE-PIPELINE.md` sections 2.4 and 7.3): the lowering's operand and
instruction facts over raw positions (`Rt.Proof`), the layout's flow check
(`Cfg.Rc.Raw`, `Cfg.Rc.Native.Spec`), and the raw register relation the physical proofs
carry (`Cfg.Rc.Proof.Physical.Bridge.RawWords`, `RawSlots`). Expected messages are preserved
verbatim. -/

/-- info: 'IxCC.Rt.Proof.withOperandsAt_run' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.withOperandsAt_run

/-- info: 'IxCC.Rt.Proof.operandAt_false' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.operandAt_false

/-- info: 'IxCC.Rt.Proof.operandsAt_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.operandsAt_tagged

/-- info: 'IxCC.Rt.Proof.operandsAt_one' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.operandsAt_one

/-- info: 'IxCC.Rt.Proof.operandsAt_noRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.operandsAt_noRaw

/-- info: 'IxCC.Rt.Proof.operandAt_noRaw' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.operandAt_noRaw

/-- info: 'IxCC.Rt.Proof.noRaw_tables' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.noRaw_tables

/-- info: 'IxCC.Rt.Proof.NoRaw.tagged' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Proof.NoRaw.tagged

/-- info: 'IxCC.Rt.Proof.Tagged.operandsAt_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.Tagged.operandsAt_params

/-- info: 'IxCC.Rt.Proof.Tagged.operandsAt_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.Tagged.operandsAt_var

/-- info: 'IxCC.Rt.Proof.Tagged.operandAt_ret' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.Tagged.operandAt_ret

/-- info: 'IxCC.Rt.Proof.Tagged.rawPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.Tagged.rawPrim

/-- info: 'IxCC.Rt.Proof.Tagged.instr_prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.Tagged.instr_prim

/-- info: 'IxCC.Rt.Proof.rawPrim_noRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.rawPrim_noRaw

/-- info: 'IxCC.Rt.Proof.instr_prim_noRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.instr_prim_noRaw

/-- info: 'IxCC.Rt.Proof.instr_prim_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.instr_prim_tagged

/-- info: 'IxCC.Rt.Proof.instr_prim_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.instr_prim_raw

/-- info: 'IxCC.Rt.Proof.rawPrimCode_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.rawPrimCode_false

/-- info: 'IxCC.Rt.Proof.Mono.divModRaw64'' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.Mono.divModRaw64'

/-- info: 'IxCC.Rt.Proof.Mono.checked64'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.Mono.checked64'

/-- info: 'IxCC.Rt.Proof.Mono.wordRaw64'' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.Mono.wordRaw64'

/-- info: 'IxCC.Rt.Proof.Mono.untagAt'' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.Mono.untagAt'

/-- info: 'IxCC.Rt.Proof.withOperandsAt_mono' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.withOperandsAt_mono

/-- info: 'IxCC.Rt.Proof.rawPrimCode_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.rawPrimCode_mono

/-- info: 'IxCC.Cfg.Rc.generate_raw' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.generate_raw

/-- info: 'IxCC.Cfg.Rc.rawEq_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.rawEq_iff

/-- info: 'IxCC.Cfg.Rc.Raw.rawFnInstr_heap' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Raw.rawFnInstr_heap

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawVal.lit' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawVal.lit

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawVal.toNat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawVal.toNat

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.empty

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.of_noRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.of_noRaw

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.agree

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.restrict

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.insert_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.insert_tagged

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.insert_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.insert_raw

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.temp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.temp

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.insert_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords.insert_dead

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.omit_of_fused' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.omit_of_fused

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedWords.ofFused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedWords.ofFused

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedWords.toFused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedWords.toFused

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotVal.tagged' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotVal.tagged

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotVal.raw' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotVal.raw

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotsRel.length_eq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotsRel.length_eq

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotsRel.of_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotsRel.of_tagged

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotsRel.to_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.SlotsRel.to_tagged

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.slot_operand_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.slot_operand_word

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.slot_operands_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.slot_operands_words

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedWords.bind_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedWords.bind_raw

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.slots_bindParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.slots_bindParams

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.slots_boundParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.slots_boundParams

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.live_omit' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.live_omit

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.live_omit_of_noRaw' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.live_omit_of_noRaw

/-! The physical proofs over raw registers (session 3): the raw path of a 64-bit word operation and a raw copy (`Bridge.Scalar`), the flow check at a cursor, a runtime procedure, an entry and an edge (`Native.Spec`), and the candidate at its layout. -/

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawPrim_word' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawPrim_word

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.argsFit_rawFlag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.argsFit_rawFlag

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.slots_untag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.slots_untag

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.evalArgs_temp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.evalArgs_temp

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.untagAt_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.untagAt_run

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.checked64_run' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.checked64_run

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.fails_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.fails_back

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.omit_insert_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.omit_insert_frame

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawVal_of_toNat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawVal_of_toNat

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawWord_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawWord_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawCopy_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawCopy_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.raw_pure_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.raw_pure_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawPrim_of_noRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.rawPrim_of_noRaw

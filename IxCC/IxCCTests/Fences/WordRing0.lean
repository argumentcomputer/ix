import IxCC.Ring0.Proof.UpperHalf
import IxCC.Ring0.UpperHalf
import IxCC.Word.Ops
import IxCC.Word.Proof

/-! Required axiom fences for fixed-width words (`IxCC.Word.Proof`) and the upper-half Ring-0 layout
(`IxCC.Ring0.Proof.UpperHalf`).

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Ring0.byteEval_execute_accesses_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Ring0.byteEval_execute_accesses_confined

/-- info: 'IxCC.Ring0.runFuelBound_read_noninterference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Ring0.runFuelBound_read_noninterference

/-- info: 'IxCC.Ring0.runFuelBound_rw_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Ring0.runFuelBound_rw_confined

/-- info: 'IxCC.Word.addCarry32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.addCarry32_spec

/-- info: 'IxCC.Word.addCarry64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.addCarry64_spec

/-- info: 'IxCC.Word.clz32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.clz32_spec

/-- info: 'IxCC.Word.clz64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.clz64_spec

/-- info: 'IxCC.Word.ctz32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.ctz32_spec

/-- info: 'IxCC.Word.ctz64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.ctz64_spec

/-- info: 'IxCC.Word.mul128_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Word.mul128_spec

/-- info: 'IxCC.Word.mul64_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Word.mul64_spec

/-- info: 'IxCC.Word.mulHi32_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Word.mulHi32_spec

/-- info: 'IxCC.Word.mulHi64_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Word.mulHi64_spec

/-- info: 'IxCC.Word.saturatingAdd32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.saturatingAdd32_spec

/-- info: 'IxCC.Word.saturatingAdd64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.saturatingAdd64_spec

/-- info: 'IxCC.Word.saturatingSub32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.saturatingSub32_spec

/-- info: 'IxCC.Word.saturatingSub64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.saturatingSub64_spec

/-- info: 'IxCC.Word.sdiv32_srem32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.sdiv32_srem32_spec

/-- info: 'IxCC.Word.sdiv64_srem64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.sdiv64_srem64_spec

/-- info: 'IxCC.Word.subBorrow32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.subBorrow32_spec

/-- info: 'IxCC.Word.subBorrow64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Word.subBorrow64_spec

import IxCC.Xv.Select.Proof.CarryChainAdx
import IxCC.Xv.Select.Proof.Rules
import IxCC.Xv.Select.Proof.Target
import IxCC.Xv.Stacking.Proof.TailStack
import IxCC.Xv.Stacking.TailStack
import IxCC.Exe.Isa
import IxCC.X86.Exe.Bytes
import IxCC.X86.Exe.Machine

/-! Required axiom fences for target selection (`IxCC.Xv.Select.Proof.{Rules,CarryChainAdx,Target}`) and
the tail-call stack (`IxCC.Xv.Stacking.Proof.TailStack`).

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Xv.Select.Proof.CarryChainAdx.optAdxFunc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.CarryChainAdx.optAdxFunc_spec

/-- info: 'IxCC.Xv.Select.Proof.CarryChainAdx.optAdxProgram_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.CarryChainAdx.optAdxProgram_sim

/-- info: 'IxCC.Xv.Select.Proof.CarryChainAdx.optProgramWith_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.CarryChainAdx.optProgramWith_sim

/-- info: 'IxCC.Xv.Select.Proof.demoteMulxProgram_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.demoteMulxProgram_sim

/-- info: 'IxCC.Xv.Select.Proof.selectWith_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.selectWith_sim

/-- info: 'IxCC.Xv.Select.Proof.upgradeBmi2Program_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.upgradeBmi2Program_sim

/-- info: 'IxCC.Xv.Select.Proof.retargetOpt_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.retargetOpt_sim

/-- info: 'IxCC.Xv.Select.Proof.retarget_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.retarget_sim

/-- info: 'IxCC.Xv.Select.Proof.runFor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.runFor_spec

/-- info: 'IxCC.Xv.Select.Proof.selectFor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.Proof.selectFor_spec

/-- info: 'IxCC.Xv.Select.runFor_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.runFor_correct

/-- info: 'IxCC.Xv.Select.runFor_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.runFor_sim

/-- info: 'IxCC.Xv.Select.selectFor_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.selectFor_correct

/-- info: 'IxCC.Xv.Select.selectFor_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Select.selectFor_sim

/-- info: 'IxCC.Xv.Stacking.Proof.CheckSpec.sound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Xv.Stacking.Proof.CheckSpec.sound

/-- info: 'IxCC.Xv.Stacking.Proof.checkStackTailTransfer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Stacking.Proof.checkStackTailTransfer_spec

/-- info: 'IxCC.Xv.Stacking.Proof.emitStackTailTransfer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Stacking.Proof.emitStackTailTransfer_sound

/-- info: 'IxCC.Xv.Stacking.Proof.sourceValid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Stacking.Proof.sourceValid_spec

/-- info: 'IxCC.Exe.Cert.requiredIsaOf_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Exe.Cert.requiredIsaOf_within

/-- info: 'IxCC.X86.Exe.shell_allows_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.shell_allows_base

/-- info: 'IxCC.X86.Exe.Bytes.shell_allows_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Bytes.shell_allows_base

/-- info: 'IxCC.X86.Exe.Machine.shell_allows_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Machine.shell_allows_base

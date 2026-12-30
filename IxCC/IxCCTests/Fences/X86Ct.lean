import IxCC.Secret
import IxCC.X86.Ct.HwControl
import IxCC.X86.Ct.Proof
import IxCC.X86.Ct.ProofLinear
import IxCC.X86.Ct.ProofMem
import IxCC.X86.Ct.ProofSem
import IxCC.X86.Ct.Zeroize

/-! Required axiom fences for the constant-time checker (`IxCC.X86.Ct.Proof*`: `ctVerifyBytes_sound`
and the chain under it), exit zeroization (`IxCC.X86.Ct.Zeroize`), the hardware timing-control
startup probe (`IxCC.X86.Ct.HwControl`) and the `Secret` primitives.

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Secret.ctZeroizeWord_noninterf' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Secret.ctZeroizeWord_noninterf

/-- info: 'IxCC.Secret.ctZeroizeWord_zero' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Secret.ctZeroizeWord_zero

/-- info: 'IxCC.Secret.noninterf_const' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Secret.noninterf_const

/-- info: 'IxCC.ctSwap_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.ctSwap_spec

/-- info: 'IxCC.ctZeroize_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.ctZeroize_eq_zero

/-- info: 'IxCC.ctZeroize_noninterf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.ctZeroize_noninterf

/-- info: 'IxCC.ctZeroize_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.ctZeroize_zero

/-- info: 'IxCC.X86.Ct.HwTimingControl.runStartupProbe_failClosed_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.HwTimingControl.runStartupProbe_failClosed_sound

/-- info: 'IxCC.X86.Ct.checkInstr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkInstr_sound

/-- info: 'IxCC.X86.Ct.checkInvariants_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkInvariants_sound

/-- info: 'IxCC.X86.Ct.checkInvariants_trace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkInvariants_trace_sound

/-- info: 'IxCC.X86.Ct.ctCheckBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.ctCheckBytes_sound

/-- info: 'IxCC.X86.Ct.ctCheckProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.ctCheckProgram_sound

/-- info: 'IxCC.X86.Ct.ctCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.ctCheck_sound

/-- info: 'IxCC.X86.Ct.ctVerifyBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.ctVerifyBytes_sound

/-- info: 'IxCC.X86.Ct.checkLinearOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkLinearOp_sound

/-- info: 'IxCC.X86.Ct.op_inputs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.op_inputs_sound

/-- info: 'IxCC.X86.Ct.op_stage_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.op_stage_sound

/-- info: 'IxCC.X86.Ct.argStoreVec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.argStoreVec_sound

/-- info: 'IxCC.X86.Ct.argStore_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.argStore_sound

/-- info: 'IxCC.X86.Ct.memAddrConst_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.memAddrConst_sound

/-- info: 'IxCC.X86.Ct.memAddrStackOff_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.memAddrStackOff_sound

/-- info: 'IxCC.X86.Ct.readSlots_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.readSlots_sound

/-- info: 'IxCC.X86.Ct.readVecSlots_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.readVecSlots_sound

/-- info: 'IxCC.X86.Ct.writeGpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.writeGpr_sound

/-- info: 'IxCC.X86.Ct.writeImplicits_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.writeImplicits_sound

/-- info: 'IxCC.X86.Ct.writeMem_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.writeMem_sound

/-- info: 'IxCC.X86.Ct.writeSlots_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.writeSlots_sound

/-- info: 'IxCC.X86.Ct.writeVecSlots_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.writeVecSlots_sound

/-- info: 'IxCC.X86.Ct.writeXmm_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.writeXmm_sound

/-- info: 'IxCC.X86.Ct.applySpOffTracking_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.applySpOffTracking_sound

/-- info: 'IxCC.X86.Ct.sem_ct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.sem_ct_sound

/-- info: 'IxCC.X86.Ct.checkExitZeroizeProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkExitZeroizeProgram_sound

/-- info: 'IxCC.X86.Ct.checkExitZeroize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkExitZeroize_sound

/-- info: 'IxCC.X86.Ct.checkZeroInvariants_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.checkZeroInvariants_sound

/-- info: 'IxCC.X86.Ct.verifyExitZeroizeBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Ct.verifyExitZeroizeBytes_sound

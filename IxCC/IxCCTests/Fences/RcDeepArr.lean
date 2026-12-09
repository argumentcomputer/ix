import IxCC.Cfg.Rc.Proof.Deep.ArrActivation
import IxCC.Cfg.Rc.Proof.Deep.ArrBasicSteps
import IxCC.Cfg.Rc.Proof.Deep.ArrControlSteps
import IxCC.Cfg.Rc.Proof.Deep.ArrRhsSteps
import IxCC.Cfg.Rc.Proof.Deep.ArrSound
import IxCC.Cfg.Rc.Proof.Deep.ArrStageSim
import IxCC.Cfg.Rc.Proof.Deep.ArrStaticFree
import IxCC.Cfg.Rc.Proof.Deep.ArrTransport
import IxCC.Rt.Rc.Gen.Proof.FreeDeepArr
import IxCC.Rt.Rc.Proof.SpaceBound
import IxCC.Rt.Rc.SpaceBound

/-! Required axiom fences for the deep-array RC proofs (`IxCC.Cfg.Rc.Proof.Deep.Arr*`,
`IxCC.Rt.Rc.Gen.Proof.FreeDeepArr`) and the RC space bound (`IxCC.Rt.Rc.Proof.SpaceBound`).

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_object_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_object_call_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_public_drop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_public_drop_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_public_entry_eval_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_public_entry_eval_refines

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.sim_rawDeepArr_to_inlinedDeepArr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.sim_rawDeepArr_to_inlinedDeepArr

/-- info: 'IxCC.Cfg.Rc.StaticFree.inlineArrProgram_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.StaticFree.inlineArrProgram_sim

/-- info: 'IxCC.Cfg.Rc.StaticFree.inlineArrProgram_sim_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.StaticFree.inlineArrProgram_sim_clock

/-- info: 'IxCC.Rt.Rc.SpaceBound.arenaSync_cxInit_trace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.arenaSync_cxInit_trace_sound

/-- info: 'IxCC.Rt.Rc.SpaceBound.arenaSync_step_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.arenaSync_step_sound

/-- info: 'IxCC.Rt.Rc.SpaceBound.arenaSync_trace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.arenaSync_trace_sound

/-- info: 'IxCC.Rt.Rc.SpaceBound.immortal_runOps_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.immortal_runOps_spec

/-- info: 'IxCC.Rt.Rc.SpaceBound.immortal_runSteps_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.immortal_runSteps_spec

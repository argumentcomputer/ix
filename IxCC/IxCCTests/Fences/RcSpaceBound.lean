import IxCC.Rt.Rc.Proof.SpaceBound
import IxCC.Rt.Rc.SpaceBound

/-! Required axiom fences for the RC space bound (`IxCC.Rt.Rc.Proof.SpaceBound`).

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Rt.Rc.SpaceBound.arenaSync_cxInit_trace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.arenaSync_cxInit_trace_sound

/-- info: 'IxCC.Rt.Rc.SpaceBound.arenaSync_step_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.arenaSync_step_sound

/-- info: 'IxCC.Rt.Rc.SpaceBound.arenaSync_trace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.arenaSync_trace_sound

/-- info: 'IxCC.Rt.Rc.SpaceBound.immortal_runOps_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.immortal_runOps_spec

/-- info: 'IxCC.Rt.Rc.SpaceBound.immortal_runSteps_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.SpaceBound.immortal_runSteps_spec

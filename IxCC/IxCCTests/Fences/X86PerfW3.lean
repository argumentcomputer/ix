import IxCC.Recheck.OptReplay
import IxCC.Xv.Slots
import IxCC.Xv.XlSemantics
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Frame
import IxCC.Xv.Stacking.Proof.TailMatch

/-! Required axiom fences for certified `--opt` replay (`IxCC.Recheck.OptReplay`)
and `rbp` reclaim (`Xv.Slots`, `Xv.Xl`, `Xv.Validate`, `Xv.Stacking`).
Every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-! ## `rbp` reclaim (14 allocatable GPRs) -/

/-- info: 'IxCC.Xv.scratch_length' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Xv.scratch_length

/-- info: 'IxCC.Xv.rbp_mem_scratch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.rbp_mem_scratch

/-- info: 'IxCC.Xv.Xl.reserved_rbp' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Xv.Xl.reserved_rbp

/-- info: 'IxCC.Xv.Xl.reserved_rsp' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Xv.Xl.reserved_rsp

/-- info: 'IxCC.Xv.Xl.reserved_r15' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Xv.Xl.reserved_r15

/-- info: 'IxCC.Xv.Validate.allocatableIn_withRbp' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Xv.Validate.allocatableIn_withRbp

/-- info: 'IxCC.Xv.Validate.allocatableIn_rsp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Validate.allocatableIn_rsp

/-- info: 'IxCC.Xv.Validate.allocatableIn_r15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Validate.allocatableIn_r15

/-- info: 'IxCC.Xv.Validate.reserved_false_of_allocatableIn' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Xv.Validate.reserved_false_of_allocatableIn

/-- info: 'IxCC.Xv.Stacking.mem_calleeSaved_rbp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Xv.Stacking.mem_calleeSaved_rbp

/-- info: 'IxCC.Xv.Stacking.Proof.saved_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Xv.Stacking.Proof.saved_mem

/-! ## Certified `--opt` replay (`IxCC.Recheck.OptReplay`) -/

/-- info: 'IxCC.Recheck.OptReplay.checkProgramWithPlan_withMain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.checkProgramWithPlan_withMain

/-- info: 'IxCC.Recheck.OptReplay.checkProgramWithPlan_func_iface' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.checkProgramWithPlan_func_iface

/-- info: 'IxCC.Recheck.OptReplay.checkOptCert_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.checkOptCert_spec

/-- info: 'IxCC.Recheck.OptReplay.checkOptCert_sim_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.checkOptCert_sim_at

/-- info: 'IxCC.Recheck.OptReplay.call_sim_export_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.call_sim_export_opt

/-- info: 'IxCC.Lir.Opt.run_sameIface' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.run_sameIface

/-- info: 'IxCC.Lir.Opt.run_withMain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.run_withMain

/-- info: 'IxCC.Lir.Opt.run_sim_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.run_sim_at

/-- info: 'IxCC.Recheck.OptReplay.checkOptCert_run_sim_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.checkOptCert_run_sim_at

/-- info: 'IxCC.Recheck.OptReplay.call_sim_export_opt_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.call_sim_export_opt_run

/-- info: 'IxCC.Recheck.OptReplay.runOpt_driver_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_driver_exists

/-- info: 'IxCC.Recheck.OptReplay.runOpt_back_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_back_refines

/-- info: 'IxCC.Recheck.OptReplay.runOpt_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_refines

/-- info: 'IxCC.Recheck.OptReplay.runOpt_behaviour_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_behaviour_refines

/-- info: 'IxCC.Recheck.OptReplay.runOpt_refines_traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_refines_traced

/-- info: 'IxCC.Recheck.OptReplay.runOpt_refines_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_refines_at

/-- info: 'IxCC.Recheck.OptReplay.runOpt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_sound

/-- info: 'IxCC.Recheck.OptReplay.runOpt_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_sound_at

/-- info: 'IxCC.Recheck.OptReplay.runOpt_sound_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_sound_bytes

/-- info: 'IxCC.Recheck.OptReplay.runOpt_sound_of_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_sound_of_eval

/-- info: 'IxCC.Recheck.OptReplay.runOptWithBackend_refines_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOptWithBackend_refines_main

/-- info: 'IxCC.Recheck.OptReplay.runOptRc_driver_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOptRc_driver_exists

/-- info: 'IxCC.Recheck.OptReplay.runOptRc_back_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOptRc_back_refines

/-- info: 'IxCC.Recheck.OptReplay.runOpt_rc_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_rc_refines

/-- info: 'IxCC.Recheck.OptReplay.runOpt_rc_behaviour_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_rc_behaviour_refines

/-- info: 'IxCC.Recheck.OptReplay.runOpt_rc_refines_traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_rc_refines_traced

/-- info: 'IxCC.Recheck.OptReplay.runOpt_rc_refines_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_rc_refines_at

/-- info: 'IxCC.Recheck.OptReplay.runOpt_rc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_rc_sound

/-- info: 'IxCC.Recheck.OptReplay.runOpt_rc_sound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_rc_sound_at

/-- info: 'IxCC.Recheck.OptReplay.runOpt_rc_sound_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOpt_rc_sound_bytes

/-- info: 'IxCC.Recheck.OptReplay.runOptRcWithBackend_refines_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.runOptRcWithBackend_refines_main

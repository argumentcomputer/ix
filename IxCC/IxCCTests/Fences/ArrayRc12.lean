import IxCC.Fir.Proof.ArrayLower
import IxCC.Rt.Rc.Array.Proof.UnifiedListOps
import IxCC.Cfg.Rc.Proof.Array.Sound
import IxCC.Recheck.Rc.Proof.UnifiedSound

/-! Exact axiom fences for 12/12 certified reference-counted array operations (`ofList` & `toList`),
unified plain-RC replay (`RcReplay.soundUnified`), and `Anf → Fir.lowerArr` array lowering soundness:
* Unified-heap boxed list conversion specifications (`wrapOfList_boxed_unified`,
  `wrapToList_boxed_unified`, `wrapOfList_spec`, `wrapToList_spec`, `wrapOfList_spec_stuck`,
  `arr_wrapper_spec` covering all 12/12 `Src.ArrOp`s);
* End-to-end RC array simulation & object soundness for all 12/12 `Src.ArrOp`s with `F.hasToList = true`
  (`arr_public_entry_eval_sim`, `arr_public_entry_eval_refines`, `arr_object_call_sound`);
* Unified plain-RC replay soundness (`RcReplay.object_refinesUnified`, `RcReplay.soundUnified`,
  `RcReplay.soundUnified_at`);
* `Anf → Fir.lowerArr` soundness, traced simulation, first-order preservation, and exact agreement
  with `Fir.lower` on array-free programs (`Fir.Proof.ArrayLower`).

Every theorem depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`. -/

/-! ### Boxed `ofList` & `toList` Over `UnifiedAllocatorReady` (12/12 `Src.ArrOp`s) -/

/-- info: 'IxCC.Rt.Rc.Array.wrapOfList_boxed_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapOfList_boxed_unified

/-- info: 'IxCC.Rt.Rc.Array.wrapToList_boxed_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapToList_boxed_unified

/-- info: 'IxCC.Rt.Rc.Array.wrapOfList_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapOfList_spec

/-- info: 'IxCC.Rt.Rc.Array.wrapToList_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapToList_spec

/-- info: 'IxCC.Rt.Rc.Array.wrapOfList_spec_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapOfList_spec_stuck

/-- info: 'IxCC.Rt.Rc.Array.arr_wrapper_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arr_wrapper_spec

/-! ### End-to-End 12/12 RC Array Simulation & Unified Replay Soundness -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_refines

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound

/-- info: 'IxCC.Recheck.RcReplay.object_refinesUnified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.object_refinesUnified

/-- info: 'IxCC.Recheck.RcReplay.soundUnified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundUnified

/-- info: 'IxCC.Recheck.RcReplay.soundUnified_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundUnified_at

/-! ### `Anf → Fir.lowerArr` Array Lowering Soundness -/

/-- info: 'IxCC.Fir.Proof.arrVR_modelRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.arrVR_modelRel

/-- info: 'IxCC.Fir.Proof.lowerArr_firstOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_firstOrder

/-- info: 'IxCC.Fir.Proof.lowerArr_ne_closures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_ne_closures

/-- info: 'IxCC.Fir.Proof.lowerArr_ne_arrays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_ne_arrays

/-- info: 'IxCC.Fir.Proof.lowerArr_eq_lower_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_eq_lower_of_ok

/-- info: 'IxCC.Fir.Proof.lowerArr_eq_lower_of_arrFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_eq_lower_of_arrFree

/-- info: 'IxCC.Fir.Proof.lowerArr_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_refines

/-- info: 'IxCC.Fir.Proof.lowerArr_refines_traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_refines_traced

/-- info: 'IxCC.Fir.convertArr_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.convertArr_correct

/-- info: 'IxCC.Fir.convertArr_correct_traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.convertArr_correct_traced

import IxCC.Fir.Proof.ArrayLower
import IxCC.Rt.Rc.Array.Proof.UnifiedListOps
import IxCC.Cfg.Rc.Proof.Array.Sound

/-! Exact axiom fences for 12/12 certified reference-counted array operations (`ofList` & `toList`)
and `Anf → Fir.lowerArr` array lowering soundness:
* Unified-heap boxed list conversion specifications (`wrapOfList_boxed_unified`,
  `wrapToList_boxed_unified`, `wrapOfList_spec_stuck`, `arr_wrapper_spec`);
* End-to-end RC array simulation & object soundness with `ofList` admitted and explicit `noToList`
  boundary (`arr_public_entry_eval_sim`, `arr_public_entry_eval_refines`, `arr_object_call_sound`);
* `Anf → Fir.lowerArr` soundness, traced simulation, first-order preservation, and exact agreement
  with `Fir.lower` on array-free programs (`Fir.Proof.ArrayLower`).

Every theorem depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`. -/

/-! ### Boxed `ofList` & `toList` Over `UnifiedAllocatorReady` -/

/-- info: 'IxCC.Rt.Rc.Array.wrapOfList_boxed_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapOfList_boxed_unified

/-- info: 'IxCC.Rt.Rc.Array.wrapToList_boxed_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapToList_boxed_unified

/-- info: 'IxCC.Rt.Rc.Array.wrapOfList_spec_stuck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapOfList_spec_stuck

/-- info: 'IxCC.Rt.Rc.Array.arr_wrapper_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arr_wrapper_spec

/-! ### End-to-End RC Array Simulation & Object Soundness -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_refines

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound

/-! ### `Anf → Fir.lowerArr` Array Lowering Soundness -/

/-- info: 'IxCC.Fir.Proof.arrVR_modelRel' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.arrVR_modelRel

/-- info: 'IxCC.Fir.Proof.lowerArr_firstOrder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_firstOrder

/-- info: 'IxCC.Fir.Proof.lowerArr_ne_closures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_ne_closures

/-- info: 'IxCC.Fir.Proof.lowerArr_ne_arrays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_ne_arrays

/-- info: 'IxCC.Fir.Proof.lowerArr_eq_lower_of_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_eq_lower_of_ok

/-- info: 'IxCC.Fir.Proof.lowerArr_eq_lower_of_arrFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_eq_lower_of_arrFree

/-- info: 'IxCC.Fir.Proof.arrVR_succ_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.arrVR_succ_lit

/-- info: 'IxCC.Fir.Proof.lowerArr_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_refines

/-- info: 'IxCC.Fir.Proof.lowerArr_refines_traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Proof.lowerArr_refines_traced

/-- info: 'IxCC.Fir.convertArr_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.convertArr_correct

/-- info: 'IxCC.Fir.convertArr_correct_traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.convertArr_correct_traced

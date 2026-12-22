import IxCC.Cfg.Rc.Proof.Array.Sound
import IxCC.Cfg.Rc.Proof.Array.Reentry
import IxCC.Recheck.Rc.Proof.UnifiedDrop

/-! Exact axiom fences for certified reference-counted array lowering:
* Unified counted heap and iterative `Gen.decArr` release (`Rt.Rc.Array.Proof.Unified{Heap,Release}`);
* Tagged-ABI wrappers for all 10 supported `Src.ArrOp`s (`Rt.Rc.Array.Proof.UnifiedOps`);
* Whole-code physical simulation, heap init, `cx_drop`, `Fir.run` → `Lir.eval` refinement, and
  end-to-end `Fir.run` → `X86.ObjectEval.call` soundness (`Cfg.Rc.Proof.Array.Sound`).

Every theorem depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`. -/

/-! ### Unified Heap & Iterative `Gen.decArr` Release -/

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.toArrayAllocator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.toArrayAllocator

/-- info: 'IxCC.Rt.Rc.Gen.AllocatorReady.toUnified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.AllocatorReady.toUnified

/-- info: 'IxCC.Rt.Rc.Array.dropAll_sameRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.dropAll_sameRefs

/-- info: 'IxCC.Rt.Rc.Array.decArr_release_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_release_invariant

/-- info: 'IxCC.Rt.Rc.Array.decArr_release_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_release_unified

/-! ### Tagged-ABI Array Wrapper Specifications (10 Supported `Src.ArrOp`s) -/

/-- info: 'IxCC.Rt.Rc.Array.wrapEmpty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapEmpty_spec

/-- info: 'IxCC.Rt.Rc.Array.wrapSize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapSize_spec

/-- info: 'IxCC.Rt.Rc.Array.wrapGet_spec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapGet_spec_ok

/-- info: 'IxCC.Rt.Rc.Array.wrapGet_spec_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapGet_spec_trap

/-- info: 'IxCC.Rt.Rc.Array.wrapSet_spec_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapSet_spec_ok

/-- info: 'IxCC.Rt.Rc.Array.wrapSet_spec_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapSet_spec_trap

/-- info: 'IxCC.Rt.Rc.Array.wrapPush_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapPush_spec

/-- info: 'IxCC.Rt.Rc.Array.wrapPop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapPop_spec

/-- info: 'IxCC.Rt.Rc.Array.wrapReplicate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapReplicate_spec

/-- info: 'IxCC.Rt.Rc.Array.wrapExtract_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapExtract_spec

/-- info: 'IxCC.Rt.Rc.Array.wrapCopySlice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapCopySlice_spec

/-- info: 'IxCC.Rt.Rc.Array.wrapAppend_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wrapAppend_spec

/-- info: 'IxCC.Rt.Rc.Array.arr_wrapper_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arr_wrapper_spec

/-! ### Certified RC Array End-to-End Simulation & Object Soundness -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_prim_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_prim_result

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_dynamic_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_dynamic_switch

/-- info: 'IxCC.Cfg.Rc.Proof.Array.eval_physical_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.eval_physical_arr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.checked_physical_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.checked_physical_arr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.public_physical_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.public_physical_arr

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_init_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_init_heap

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_drop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_drop_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_drop_protected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_drop_protected

/-- info: 'IxCC.Cfg.Rc.FastDecArr.install_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.FastDecArr.install_sim

/-- info: 'IxCC.Cfg.Rc.FastDecArr.install_forward_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.FastDecArr.install_forward_eq

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_refines

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrHeapState.reclaimed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrHeapState.reclaimed

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrHeapState.numeric_reentry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrHeapState.numeric_reentry

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrReturned.release_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrReturned.release_public

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_recycled_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_recycled_entry

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_recycled_call_and_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_recycled_call_and_release

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_recycled_session' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_recycled_session

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim_boxed

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrBoxedEntry.of_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrBoxedEntry.of_export

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_recycled_call_and_release_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_recycled_call_and_release_idle

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_recycled_session_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_recycled_session_idle

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrValidSessionCall_of_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrValidSessionCall_of_export

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrRecycledPrefix.final_heapState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrRecycledPrefix.final_heapState

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrRecycledPrefix.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrRecycledPrefix.append

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrRecycledPrefix.next_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrRecycledPrefix.next_entry

/-- info: 'IxCC.Recheck.RcReplay.unified_public_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.unified_public_drop

/-- info: 'IxCC.Recheck.RcReplay.runUnified_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runUnified_drop

/-- info: 'IxCC.Recheck.RcReplay.drop_sim_linked_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.drop_sim_linked_unified

import IxCC.Cfg.Rc.Proof.Array.Sound

/-! Exact axiom fences for certified reference-counted array lowering:
* Unified counted heap and iterative `Gen.decArr` release (`Rt.Rc.Array.Proof.Unified{Heap,Release}`);
* Tagged-ABI wrappers for all 10 supported `Src.ArrOp`s (`Rt.Rc.Array.Proof.UnifiedOps`);
* Array-free byte-identity preservation (`Cfg.Rc.Public.lowerUnified_arrayFree_eq`);
* Whole-code physical simulation, heap init, `cx_drop`, `Fir.run` → `Lir.eval` refinement, and
  end-to-end `Fir.run` → `X86.ObjectEval.call` soundness (`Cfg.Rc.Proof.Array.Sound`).

Every theorem depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`. -/

/-! ### Unified Heap & Iterative `Gen.decArr` Release -/

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.toArrayAllocator' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.toArrayAllocator

/-- info: 'IxCC.Rt.Rc.Gen.AllocatorReady.toUnified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.AllocatorReady.toUnified

/-- info: 'IxCC.Rt.Rc.Array.dropAll_sameRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.dropAll_sameRefs

/-- info: 'IxCC.Rt.Rc.Array.decArr_release_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_release_invariant

/-- info: 'IxCC.Rt.Rc.Array.decArr_release_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_release_unified

/-- info: 'IxCC.Rt.Rc.Array.natBody_ne_of_arrInfo' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.natBody_ne_of_arrInfo

/-- info: 'IxCC.Rt.Rc.Array.UnifiedReleaseInvariant.live_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedReleaseInvariant.live_nat

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.natVal_of_natIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.natVal_of_natIn

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.natIn_lit_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.natIn_lit_of_lt

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.inc_or_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.inc_or_fails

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

/-! ### Unified Dispatch & Array-Free Byte-Identity -/

/-- info: 'IxCC.Cfg.Rc.Public.lowerUnified_arrayFree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Public.lowerUnified_arrayFree_eq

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

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_refines

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound

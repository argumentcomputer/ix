import IxCC.Rt.Rc.Array.Layout
import IxCC.Rt.Rc.Array.Invariant
import IxCC.Rt.Rc.Array.Procs
import IxCC.Rt.Rc.Array.Proof.Classes
import IxCC.Rt.Rc.Array.Proof.BasicOps
import IxCC.Rt.Rc.Array.Proof.MutOps
import IxCC.Rt.Rc.Array.Proof.Release
import IxCC.Rt.Rc.Array.Proof.Alloc
import IxCC.Rt.Proof.ArrayWire
import IxCC.Rt.Rc.Array.Proof.OpsRefuse
import IxCC.Rt.Rc.Array.Proof.OpsStatic
import IxCC.Rt.Rc.Array.Proof.OpsCopySlice
import IxCC.Rt.Rc.Array.Proof.OpsList
import IxCC.Rt.Rc.Array.Proof.OpsToList
import IxCC.Rt.Rc.Array.Proof.OpsCopySliceBoxed
import IxCC.Rt.Rc.Array.Proof.OpsSetIf
import IxCC.Rt.Rc.Array.Proof.OpsSwap
import IxCC.Rt.Rc.Array.Proof.OpsListBoxed
import IxCC.Rt.Rc.Array.Proof.NatCell
import IxCC.Rt.Rc.Array.Proof.OpsLimbs

/-! Exact axiom fences for DR3 native contiguous array runtime (`Layout`,
`Invariant`, `Procs`, `Proof.{Classes,BasicOps,MutOps,Release,Alloc}`).
Every theorem depends strictly on subsets of
`[propext, Classical.choice, Quot.sound]`. -/

/-! ### Layout & Invariant -/

/-- info: 'IxCC.Rt.Rc.Array.classWordsFast_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.classWordsFast_eq

/-- info: 'IxCC.Rt.Rc.Array.classForFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.classForFast_eq

/-- info: 'IxCC.Rt.Rc.Array.scanTagFixed_or_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.scanTagFixed_or_cls

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.dec_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.dec_shared

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.inc_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.inc_ref

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.setWord_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.setWord_boxed

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.setWord_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.setWord_limbs

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.setByte_inPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.setByte_inPlace

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.pushWord_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.pushWord_boxed

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.pushWord_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.pushWord_limbs

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.pushByte_inPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.pushByte_inPlace

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.pop_inPlace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.pop_inPlace

/-- info: 'IxCC.Rt.Rc.Array.StaticArrayCell.ofRodataByteArray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticArrayCell.ofRodataByteArray

/-- info: 'IxCC.Rt.Rc.Array.StaticArrayCell.ofRodataLimbArray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticArrayCell.ofRodataLimbArray

/-- info: 'IxCC.Rt.Rc.Array.StaticArrayCell.ofRodataBoxedArray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticArrayCell.ofRodataBoxedArray

/-- info: 'IxCC.Rt.Rc.Array.allocatorReady_toArrayAllocator' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.allocatorReady_toArrayAllocator

/-! ### Operational Lir Proofs -/

/-- info: 'IxCC.Rt.Rc.Array.arrClassFor_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrClassFor_eval

/-- info: 'IxCC.Rt.Rc.Array.arrClassFor_zero_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrClassFor_zero_fail

/-- info: 'IxCC.Rt.Rc.Array.arrClassFor_overflow_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrClassFor_overflow_fail

/-- info: 'IxCC.Rt.Rc.Array.arrClassWords_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrClassWords_eval

/-- info: 'IxCC.Rt.Rc.Array.arrSize_live_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrSize_live_eval

/-- info: 'IxCC.Rt.Rc.Array.arrSize_static_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrSize_static_eval

/-- info: 'IxCC.Rt.Rc.Array.arrCap_live_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrCap_live_eval

/-- info: 'IxCC.Rt.Rc.Array.arrCap_static_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrCap_static_eval

/-- info: 'IxCC.Rt.Rc.Array.arrGet_limbs_live_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrGet_limbs_live_eval

/-- info: 'IxCC.Rt.Rc.Array.arrGet_boxed_live_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrGet_boxed_live_eval

/-- info: 'IxCC.Rt.Rc.Array.arrGet_limbs_static_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrGet_limbs_static_eval

/-- info: 'IxCC.Rt.Rc.Array.arrGet_oob_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrGet_oob_trap

/-- info: 'IxCC.Rt.Rc.Array.byteArrGet_live_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.byteArrGet_live_eval

/-- info: 'IxCC.Rt.Rc.Array.byteArrGet_static_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.byteArrGet_static_eval

/-- info: 'IxCC.Rt.Rc.Array.arrPopLimbs_unique_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrPopLimbs_unique_eval

/-- info: 'IxCC.Rt.Rc.Array.byteArrPop_unique_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.byteArrPop_unique_eval

/-- info: 'IxCC.Rt.Rc.Array.arrSetLimbs_unique_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrSetLimbs_unique_eval

/-- info: 'IxCC.Rt.Rc.Array.arrPushBoxed_unique_room_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrPushBoxed_unique_room_eval

/-- info: 'IxCC.Rt.Rc.Array.arrPushLimbs_unique_room_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrPushLimbs_unique_room_eval

/-- info: 'IxCC.Rt.Rc.Array.byteArrSet_unique_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.byteArrSet_unique_eval

/-- info: 'IxCC.Rt.Rc.Array.byteArrPush_unique_room_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.byteArrPush_unique_room_eval

/-- info: 'IxCC.Rt.Rc.Array.arrDec_immediate_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrDec_immediate_eval

/-- info: 'IxCC.Rt.Rc.Array.arrDec_static_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrDec_static_eval

/-- info: 'IxCC.Rt.Rc.Array.arrDec_shared_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrDec_shared_eval

/-- info: 'IxCC.Rt.Rc.Array.arrDec_unboxed_free_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrDec_unboxed_free_eval

/-- info: 'IxCC.Rt.Rc.Array.arrDec_boxed_empty_free_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrDec_boxed_empty_free_eval

/-- info: 'IxCC.Rt.Rc.Array.arrDec_boxed_immediates_free_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrDec_boxed_immediates_free_eval

/-- info: 'IxCC.Rt.Rc.Array.arrAllocCell_oom_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrAllocCell_oom_eval

/-- info: 'IxCC.Rt.Rc.Array.arrEmptyCapBoxed_free_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrEmptyCapBoxed_free_eval

/-- info: 'IxCC.Rt.Rc.Array.arrEmptyCapBoxed_bump_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrEmptyCapBoxed_bump_eval

/-- info: 'IxCC.Rt.Rc.Array.arrEmptyCapLimbs_free_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrEmptyCapLimbs_free_eval

/-- info: 'IxCC.Rt.Rc.Array.arrEmptyCapLimbs_bump_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.arrEmptyCapLimbs_bump_eval

/-- info: 'IxCC.Rt.Rc.Array.byteArrEmptyCap_bump_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.byteArrEmptyCap_bump_eval

/-! ### DR1 / DR3 / DR4 Array & Static String Wiring (`Rt.Proof.ArrayWire`) -/

/-- info: 'IxCC.Rt.Proof.buildStringRodata_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.buildStringRodata_spec

/-- info: 'IxCC.Rt.Proof.buildStringRodata_staticCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.buildStringRodata_staticCell

/-- info: 'IxCC.Rt.Proof.buildStringRodata_readbackString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.buildStringRodata_readbackString

/-- info: 'IxCC.Rt.Proof.buildStringRodata_linkedRodata_readbackString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.buildStringRodata_linkedRodata_readbackString

/-- info: 'IxCC.Rt.Proof.rodataStrProc_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.rodataStrProc_eval

/-- info: 'IxCC.Rt.Proof.bytesToWords64_byte_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.bytesToWords64_byte_eq

/-- info: 'IxCC.Rt.Proof.storeWords_wordAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.storeWords_wordAt

/-- info: 'IxCC.Rt.Proof.strLitProc_staticCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.strLitProc_staticCell

/-- info: 'IxCC.Rt.Proof.strLitProc_readbackString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.strLitProc_readbackString

/-- info: 'IxCC.Rt.Proof.relocateFunc_meta' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.relocateFunc_meta

/-- info: 'IxCC.Rt.Proof.extendedArrayRuntimeFuncs_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.extendedArrayRuntimeFuncs_len

/-! ### Certified-route array runtime (rt-array-procs): kinds by width, the cell invariant, the one
release on array cells, the procedures' paths -/

/-- info: 'IxCC.Rt.Rc.Array.ElemKind.template_or_cls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ElemKind.template_or_cls

/-- info: 'IxCC.Rt.Rc.Array.ElemKind.header_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ElemKind.header_fields

/-- info: 'IxCC.Rt.Rc.Array.ElemKind.capOfClass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ElemKind.capOfClass_spec

/-- info: 'IxCC.Rt.Rc.Array.ElemKind.payload_eq_classBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ElemKind.payload_eq_classBytes

/-- info: 'IxCC.Rt.Rc.Array.ElemKind.cellWords_le_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ElemKind.cellWords_le_max

/-- info: 'IxCC.Rt.Rc.Array.ElemKind.tag_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ElemKind.tag_injective

/-- info: 'IxCC.Rt.Rc.Array.ArrayKind.elem_header' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrayKind.elem_header

/-- info: 'IxCC.Rt.Rc.Array.ArrayKind.elem_staticHeader' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrayKind.elem_staticHeader

/-- info: 'IxCC.Rt.Rc.Array.ValAt.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ValAt.read

/-- info: 'IxCC.Rt.Rc.Array.ValAt.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ValAt.load

/-- info: 'IxCC.Rt.Rc.Array.valAt_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.valAt_write

/-- info: 'IxCC.Rt.Rc.Array.ArrShell.count_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrShell.count_load

/-- info: 'IxCC.Rt.Rc.Array.ArrShell.scan_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrShell.scan_load

/-- info: 'IxCC.Rt.Rc.Array.ArrShell.class_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrShell.class_load

/-- info: 'IxCC.Rt.Rc.Array.ArrCell.elem_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrCell.elem_load

/-- info: 'IxCC.Rt.Rc.Array.MemFrame.arrCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.MemFrame.arrCell

/-- info: 'IxCC.Rt.Rc.Array.ArrCell.setElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrCell.setElem

/-- info: 'IxCC.Rt.Rc.Array.ArrCell.pushElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrCell.pushElem

/-- info: 'IxCC.Rt.Rc.Array.ArrCell.truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrCell.truncate

/-- info: 'IxCC.Rt.Rc.Array.ArrCell.withCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrCell.withCount

/-- info: 'IxCC.Rt.Rc.Array.LiveArrayCell.toArrCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.LiveArrayCell.toArrCell

/-- info: 'IxCC.Rt.Rc.Array.StaticArrayCell.toStatic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticArrayCell.toStatic

/-- info: 'IxCC.Rt.Rc.Array.MemFrame.liveArrayCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.MemFrame.liveArrayCell

/-- info: 'IxCC.Rt.Rc.Array.MemFrame.freeChain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.MemFrame.freeChain

/-- info: 'IxCC.Rt.Rc.Array.star_call0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.star_call0

/-- info: 'IxCC.Rt.Rc.Array.star_call1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.star_call1

/-- info: 'IxCC.Rt.Rc.Array.inc_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.inc_returns

/-- info: 'IxCC.Rt.Rc.Array.IncAll.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.IncAll.frame

/-- info: 'IxCC.Rt.Rc.Array.classFor_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.classFor_returns

/-- info: 'IxCC.Rt.Rc.Array.classWords_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.classWords_returns

/-- info: 'IxCC.Rt.Rc.Array.ArrayAllocator.frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrayAllocator.frame

/-- info: 'IxCC.Rt.Rc.Array.ArrayAllocator.push_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrayAllocator.push_free

/-- info: 'IxCC.Rt.Rc.Array.Allocated.not_allocBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.Allocated.not_allocBytes

/-- info: 'IxCC.Rt.Rc.Array.decArr_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_entry

/-- info: 'IxCC.Rt.Rc.Array.decArr_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_ret

/-- info: 'IxCC.Rt.Rc.Array.decArr_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_done

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_immediate

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_static

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_shared

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_leaf

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_array_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_array_empty

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_array_detach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_array_detach

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_ctor_detach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_ctor_detach

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_finish

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_recycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_recycle

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_array_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_array_next

/-- info: 'IxCC.Rt.Rc.Array.decArr_step_ctor_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_step_ctor_next

/-- info: 'IxCC.Rt.Rc.Array.decArr_returns_immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_returns_immediate

/-- info: 'IxCC.Rt.Rc.Array.decArr_returns_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.decArr_returns_static

/-- info: 'IxCC.Rt.Rc.Array.StaticArrCell.decArr_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticArrCell.decArr_returns

/-- info: 'IxCC.Rt.Rc.Array.ArrShell.decArr_returns_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrShell.decArr_returns_shared

/-- info: 'IxCC.Rt.Rc.Array.ArrShell.decArr_returns_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrShell.decArr_returns_packed

/-- info: 'IxCC.Rt.Rc.Array.ArrShell.decArr_returns_boxed_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrShell.decArr_returns_boxed_empty

/-- info: 'IxCC.Rt.Rc.Array.ArrCell.decArr_returns_immediates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrCell.decArr_returns_immediates

/-- info: 'IxCC.Rt.Rc.Array.allocClass_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.allocClass_spec

/-- info: 'IxCC.Rt.Rc.Array.alloc_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.alloc_returns

/-- info: 'IxCC.Rt.Rc.Array.copy_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copy_returns

/-- info: 'IxCC.Rt.Rc.Array.size_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.size_returns

/-- info: 'IxCC.Rt.Rc.Array.get_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.get_returns

/-- info: 'IxCC.Rt.Rc.Array.get_traps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.get_traps

/-- info: 'IxCC.Rt.Rc.Array.set_traps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_traps

/-- info: 'IxCC.Rt.Rc.Array.set_unique_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_unique_packed

/-- info: 'IxCC.Rt.Rc.Array.set_unique_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_unique_boxed

/-- info: 'IxCC.Rt.Rc.Array.push_unique_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.push_unique_room

/-- info: 'IxCC.Rt.Rc.Array.pop_empty_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_empty_packed

/-- info: 'IxCC.Rt.Rc.Array.pop_empty_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_empty_boxed

/-- info: 'IxCC.Rt.Rc.Array.pop_unique_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_unique_packed

/-- info: 'IxCC.Rt.Rc.Array.pop_unique_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_unique_boxed

/-- info: 'IxCC.Rt.Rc.Array.AllocDone.arrCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.AllocDone.arrCell

/-- info: 'IxCC.Rt.Rc.Array.fresh_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.fresh_copy

/-- info: 'IxCC.Rt.Rc.Array.set_shared_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_shared_packed

/-- info: 'IxCC.Rt.Rc.Array.ArrCell.push_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrCell.push_writes

/-- info: 'IxCC.Rt.Rc.Array.growCap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.growCap_spec

/-- info: 'IxCC.Rt.Rc.Array.push_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.push_grow

/-- info: 'IxCC.Rt.Rc.Array.push_shared_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.push_shared_packed

/-- info: 'IxCC.Rt.Rc.Array.pop_shared_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_shared_packed

/-- info: 'IxCC.Rt.Rc.Array.extractList_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.extractList_eq

/-- info: 'IxCC.Rt.Rc.Array.extract_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.extract_packed

/-- info: 'IxCC.Rt.Rc.Array.incs_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.incs_returns

/-- info: 'IxCC.Rt.Rc.Array.incs_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.incs_keep

/-- info: 'IxCC.Rt.Rc.Array.incs_keep_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.incs_keep_take

/-- info: 'IxCC.Rt.Rc.Array.set_shared_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_shared_boxed

/-- info: 'IxCC.Rt.Rc.Array.push_shared_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.push_shared_boxed

/-- info: 'IxCC.Rt.Rc.Array.pop_shared_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_shared_boxed

/-- info: 'IxCC.Rt.Rc.Array.incs_keep_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.incs_keep_range

/-- info: 'IxCC.Rt.Rc.Array.extract_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.extract_boxed

/-- info: 'IxCC.Rt.Rc.Array.reaches_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.reaches_call

/-- info: 'IxCC.Rt.Rc.Array.alloc_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.alloc_refuses

/-- info: 'IxCC.Rt.Rc.Array.push_grow_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.push_grow_refuses

/-- info: 'IxCC.Rt.Rc.Array.push_shared_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.push_shared_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.set_shared_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_shared_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.pop_shared_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_shared_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.extract_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.extract_head

/-- info: 'IxCC.Rt.Rc.Array.extract_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.extract_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.set_shared_boxed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_shared_boxed_refuses

/-- info: 'IxCC.Rt.Rc.Array.push_shared_boxed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.push_shared_boxed_refuses

/-- info: 'IxCC.Rt.Rc.Array.pop_shared_boxed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_shared_boxed_refuses

/-- info: 'IxCC.Rt.Rc.Array.extract_boxed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.extract_boxed_refuses

/-- info: 'IxCC.Rt.Rc.Array.StaticApart.not_allocBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticApart.not_allocBytes

/-- info: 'IxCC.Rt.Rc.Array.StaticApart.apart_allocated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticApart.apart_allocated

/-- info: 'IxCC.Rt.Rc.Array.StaticArrCell.elem_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticArrCell.elem_toNat

/-- info: 'IxCC.Rt.Rc.Array.MemFrame.staticArrCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.MemFrame.staticArrCell

/-- info: 'IxCC.Rt.Rc.Array.fresh_copy_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.fresh_copy_static

/-- info: 'IxCC.Rt.Rc.Array.set_static_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_static_packed

/-- info: 'IxCC.Rt.Rc.Array.incs_keep_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.incs_keep_static

/-- info: 'IxCC.Rt.Rc.Array.set_static_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_static_boxed

/-- info: 'IxCC.Rt.Rc.Array.copySliceList_pieces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySliceList_pieces

/-- info: 'IxCC.Rt.Rc.Array.ArrCell.runSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrCell.runSrc

/-- info: 'IxCC.Rt.Rc.Array.StaticArrCell.runSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticArrCell.runSrc

/-- info: 'IxCC.Rt.Rc.Array.RunSrc.len_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.RunSrc.len_lt

/-- info: 'IxCC.Rt.Rc.Array.MemFrame.runSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.MemFrame.runSrc

/-- info: 'IxCC.Rt.Rc.Array.Allocated.srcApart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.Allocated.srcApart

/-- info: 'IxCC.Rt.Rc.Array.StaticApart.srcApart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.StaticApart.srcApart

/-- info: 'IxCC.Rt.Rc.Array.SrcApart.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.SrcApart.after

/-- info: 'IxCC.Rt.Rc.Array.MemFrame.elemsAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.MemFrame.elemsAt

/-- info: 'IxCC.Rt.Rc.Array.ElemsAt.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ElemsAt.append

/-- info: 'IxCC.Rt.Rc.Array.ArrShell.elem_access' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrShell.elem_access

/-- info: 'IxCC.Rt.Rc.Array.elemRange_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.elemRange_apart

/-- info: 'IxCC.Rt.Rc.Array.ArrShell.fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ArrShell.fill

/-- info: 'IxCC.Rt.Rc.Array.sel_ult_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.sel_ult_ofNat

/-- info: 'IxCC.Rt.Rc.Array.copySlice_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_head

/-- info: 'IxCC.Rt.Rc.Array.copySlice_packed_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_packed_run

/-- info: 'IxCC.Rt.Rc.Array.copySlice_packed_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_packed_shared

/-- info: 'IxCC.Rt.Rc.Array.copySlice_packed_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_packed_static

/-- info: 'IxCC.Rt.Rc.Array.copySlice_packed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_packed_unique

/-- info: 'IxCC.Rt.Rc.Array.set_static_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_static_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.set_static_boxed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.set_static_boxed_refuses

/-- info: 'IxCC.Rt.Rc.Array.push_static_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.push_static_packed

/-- info: 'IxCC.Rt.Rc.Array.pop_static_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_static_packed

/-- info: 'IxCC.Rt.Rc.Array.copySlice_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.ListAt.length_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ListAt.length_eq

/-- info: 'IxCC.Rt.Rc.Array.MemFrame.listAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.MemFrame.listAt

/-- info: 'IxCC.Rt.Rc.Array.boxImm_shr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.boxImm_shr

/-- info: 'IxCC.Rt.Rc.Array.ofList_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofList_packed

/-- info: 'IxCC.Rt.Rc.Array.ofList_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofList_refuses

/-- info: 'IxCC.Rt.Rc.Array.allocCell_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.allocCell_returns

/-- info: 'IxCC.Rt.Rc.Array.allocCell_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.allocCell_refuses

/-- info: 'IxCC.Rt.Rc.Array.allocBytes_sub' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.allocBytes_sub

/-- info: 'IxCC.Rt.Rc.Array.tnz_of_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.tnz_of_aligned

/-- info: 'IxCC.Rt.Rc.Array.shl1_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.shl1_eval

/-- info: 'IxCC.Rt.Rc.Array.toList_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toList_packed

/-- info: 'IxCC.Rt.Rc.Array.toList_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toList_refuses

/-- info: 'IxCC.Rt.Rc.Array.IncAll.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.IncAll.split

/-- info: 'IxCC.Rt.Rc.Array.CountWords.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.CountWords.mono

/-- info: 'IxCC.Rt.Rc.Array.ElemsAt.take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ElemsAt.take

/-- info: 'IxCC.Rt.Rc.Array.push_static_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.push_static_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.pop_static_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pop_static_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.copySlice_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_tail

/-- info: 'IxCC.Rt.Rc.Array.copySlice_boxed_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_boxed_run

/-- info: 'IxCC.Rt.Rc.Array.copySlice_boxed_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_boxed_shared

/-- info: 'IxCC.Rt.Rc.Array.copySlice_boxed_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_boxed_static

/-- info: 'IxCC.Rt.Rc.Array.setIfInBounds_packed_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.setIfInBounds_packed_set

/-- info: 'IxCC.Rt.Rc.Array.setIfInBounds_boxed_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.setIfInBounds_boxed_set

/-- info: 'IxCC.Rt.Rc.Array.setIfInBounds_set_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.setIfInBounds_set_reaches

/-- info: 'IxCC.Rt.Rc.Array.setIfInBounds_packed_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.setIfInBounds_packed_out

/-- info: 'IxCC.Rt.Rc.Array.setIfInBounds_boxed_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.setIfInBounds_boxed_out

/-- info: 'IxCC.Rt.Rc.Array.swap_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.swap_unique

/-- info: 'IxCC.Rt.Rc.Array.swap_shared_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.swap_shared_packed

/-- info: 'IxCC.Rt.Rc.Array.swap_static_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.swap_static_packed

/-- info: 'IxCC.Rt.Rc.Array.swap_shared_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.swap_shared_boxed

/-- info: 'IxCC.Rt.Rc.Array.swap_static_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.swap_static_boxed

/-- info: 'IxCC.Rt.Rc.Array.swap_shared_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.swap_shared_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.swap_static_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.swap_static_packed_refuses

/-- info: 'IxCC.Rt.Rc.Array.maxImm_toNat' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.maxImm_toNat

/-- info: 'IxCC.Rt.Rc.Array.RunSrc.lt63_of_narrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.RunSrc.lt63_of_narrow

/-- info: 'IxCC.Rt.Rc.Array.imm_check_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.imm_check_ok

/-- info: 'IxCC.Rt.Rc.Array.imm_check_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.imm_check_bad

/-- info: 'IxCC.Rt.Rc.Array.toList_overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toList_overflows

/-- info: 'IxCC.Rt.Rc.Array.ofList_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofList_count

/-- info: 'IxCC.Rt.Rc.Array.MemFrame.writeLittle_both' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.MemFrame.writeLittle_both

/-- info: 'IxCC.Rt.Rc.Array.MemFrame.write_both' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.MemFrame.write_both

/-- info: 'IxCC.Rt.Rc.Array.IncStep.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.IncStep.frame

/-- info: 'IxCC.Rt.Rc.Array.IncStep.transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.IncStep.transport

/-- info: 'IxCC.Rt.Rc.Array.countWord_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.countWord_apart

/-- info: 'IxCC.Rt.Rc.Array.ofList_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofList_boxed

/-- info: 'IxCC.Rt.Rc.Array.toList_boxed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toList_boxed

/-- info: 'IxCC.Rt.Rc.Array.toList_boxed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toList_boxed_refuses

/-- info: 'IxCC.Rt.Rc.Array.swap_shared_boxed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.swap_shared_boxed_refuses

/-- info: 'IxCC.Rt.Rc.Array.swap_static_boxed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.swap_static_boxed_refuses

/-- info: 'IxCC.Rt.Rc.Array.copySlice_boxed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copySlice_boxed_refuses

/-- info: 'IxCC.Rt.Rc.Array.SrcApart.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.SrcApart.sub

/-- info: 'IxCC.Rt.Rc.Array.SrcApart.countWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.SrcApart.countWord

/-! ## The natural leaf cell in memory (lane nat-rc, O4) -/

/-- info: 'IxCC.Rt.Rc.Array.NatCell.shell' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.shell

/-- info: 'IxCC.Rt.Rc.Array.NatCell.big' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.big

/-- info: 'IxCC.Rt.Rc.Array.NatCell.positive' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.positive

/-- info: 'IxCC.Rt.Rc.Array.NatCell.bounded' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.bounded

/-- info: 'IxCC.Rt.Rc.Array.NatCell.nonzero' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.nonzero

/-- info: 'IxCC.Rt.Rc.Array.NatCell.aligned' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.aligned

/-- info: 'IxCC.Rt.Rc.Array.NatCell.cls_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.cls_bounds

/-- info: 'IxCC.Rt.Rc.Array.NatCell.classBytes_ge_24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.classBytes_ge_24

/-- info: 'IxCC.Rt.Rc.Array.NatCell.fit' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.fit

/-- info: 'IxCC.Rt.Rc.Array.NatCell.access' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.access

/-- info: 'IxCC.Rt.Rc.Array.NatCell.count_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.count_load

/-- info: 'IxCC.Rt.Rc.Array.NatCell.class_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.class_load

/-- info: 'IxCC.Rt.Rc.Array.NatCell.scan_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.scan_load

/-- info: 'IxCC.Rt.Rc.Array.NatCell.frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.frame

/-- info: 'IxCC.Rt.Rc.Array.NatCell.withCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.withCount

/-- info: 'IxCC.Rt.Rc.Array.NatCell.liveArrayCell' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.liveArrayCell

/-- info: 'IxCC.Rt.Rc.Array.NatCell.natVal' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.natVal

/-- info: 'IxCC.Rt.Rc.Array.NatCell.of_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.NatCell.of_live

/-! ### Representation primitives of `Nat` (`Proof/OpsLimbs`, lane nat-rc O15) -/

/-- info: 'IxCC.Rt.Rc.Array.normalize_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.normalize_prefix

/-- info: 'IxCC.Rt.Rc.Array.trimLen_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.trimLen_le

/-- info: 'IxCC.Rt.Rc.Array.normalize_toArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.normalize_toArray

/-- info: 'IxCC.Rt.Rc.Array.trimLen_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.trimLen_zeros

/-- info: 'IxCC.Rt.Rc.Array.trimLen_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.trimLen_top

/-- info: 'IxCC.Rt.Rc.Array.wf_trim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.wf_trim

/-- info: 'IxCC.Rt.Rc.Array.toNat_trim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toNat_trim

/-- info: 'IxCC.Rt.Rc.Array.ofLimbs_of_trim_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofLimbs_of_trim_zero

/-- info: 'IxCC.Rt.Rc.Array.ofLimbs_of_trim_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofLimbs_of_trim_one

/-- info: 'IxCC.Rt.Rc.Array.ofLimbs_of_trim_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofLimbs_of_trim_two

/-- info: 'IxCC.Rt.Rc.Array.toLimbs_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toLimbs_small

/-- info: 'IxCC.Rt.Rc.Array.toLimbs_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toLimbs_of_cell

/-- info: 'IxCC.Rt.Rc.Array.natWord_of_lt' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.natWord_of_lt

/-- info: 'IxCC.Rt.Rc.Array.ofLimbs_imm_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofLimbs_imm_unique

/-- info: 'IxCC.Rt.Rc.Array.ofLimbs_imm_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofLimbs_imm_shared

/-- info: 'IxCC.Rt.Rc.Array.ofLimbs_big_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofLimbs_big_unique

/-- info: 'IxCC.Rt.Rc.Array.ofLimbs_big_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofLimbs_big_shared

/-- info: 'IxCC.Rt.Rc.Array.toLimbs_imm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toLimbs_imm

/-- info: 'IxCC.Rt.Rc.Array.toLimbs_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toLimbs_unique

/-- info: 'IxCC.Rt.Rc.Array.toLimbs_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toLimbs_shared

/-- info: 'IxCC.Rt.Rc.Array.pool_staticApart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.pool_staticApart

/-- info: 'IxCC.Rt.Rc.Array.toLimbs_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.toLimbs_static

/-- info: 'IxCC.Rt.Rc.Array.ofLimbs_imm_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofLimbs_imm_static

/-- info: 'IxCC.Rt.Rc.Array.ofLimbs_big_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.ofLimbs_big_static

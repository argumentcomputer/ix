import IxCC.Src.ArrayConservative
import IxCC.Src.Proof.ArrayFire
import IxCC.Src.Relevance.Proof.P1.Arr

/-! Required axiom fences for lane `src-prims` (rule F6a): the bound constants' table
(`Src.ArrConst`), F6a's lemmas (`Src.Proof.ArrayFire`: what F6a returns and the properties it
keeps), P1's F6a case (`Src.Relevance.Proof.P1.Arr`), and F6a's conservativity over Lean's
reference definitions (`Src.ArrayConservative`). Expected messages are preserved verbatim. -/

/-- info: 'IxCC.Src.ArrConst.vals_length' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArrConst.vals_length

/-- info: 'IxCC.Src.ArrConst.vals_lt' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArrConst.vals_lt

/-- info: 'IxCC.Src.ArrConst.arity_pos' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArrConst.arity_pos

/-- info: 'IxCC.Src.fire_arr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.fire_arr

/-- info: 'IxCC.Src.ArrOp.eval_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.eval_preserves

/-- info: 'IxCC.Src.asListOf_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.asListOf_inv

/-- info: 'IxCC.Src.asListOf_con' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.asListOf_con

/-- info: 'IxCC.Src.asArrayTower_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.asArrayTower_inv

/-- info: 'IxCC.Src.asByteArrayTower_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.asByteArrayTower_inv

/-- info: 'IxCC.Src.Program.arrModel?_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.Program.arrModel?_some

/-- info: 'IxCC.Src.Program.arrValue_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Program.arrValue_ok

/-- info: 'IxCC.Src.mkListOf_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.mkListOf_keeps

/-- info: 'IxCC.Src.asListOf_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.asListOf_keeps

/-- info: 'IxCC.Src.asArrayTower_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.asArrayTower_keeps

/-- info: 'IxCC.Src.asByteArrayTower_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.asByteArrayTower_keeps

/-- info: 'IxCC.Src.Program.arrValue_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Program.arrValue_keeps

/-- info: 'IxCC.Src.Relevance.Proof.P1.live_field' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.live_field

/-- info: 'IxCC.Src.Relevance.Proof.P1.case_arr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.case_arr

/-- info: 'IxCC.Src.ArrOp.map_dropLast' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.map_dropLast

/-- info: 'IxCC.Src.ArrOp.conservative_arrayEmptyWithCapacity' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_arrayEmptyWithCapacity

/-- info: 'IxCC.Src.ArrOp.conservative_arrayReplicate' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_arrayReplicate

/-- info: 'IxCC.Src.ArrOp.conservative_arraySize' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_arraySize

/-- info: 'IxCC.Src.ArrOp.conservative_arrayGetInternal' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_arrayGetInternal

/-- info: 'IxCC.Src.ArrOp.conservative_arrayGetInternal_trap' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_arrayGetInternal_trap

/-- info: 'IxCC.Src.ArrOp.conservative_arraySet' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_arraySet

/-- info: 'IxCC.Src.ArrOp.conservative_arrayPush' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_arrayPush

/-- info: 'IxCC.Src.ArrOp.conservative_arrayPop' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_arrayPop

/-- info: 'IxCC.Src.ArrOp.conservative_byteArrayEmptyWithCapacity' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_byteArrayEmptyWithCapacity

/-- info: 'IxCC.Src.ArrOp.conservative_byteArraySize' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_byteArraySize

/-- info: 'IxCC.Src.ArrOp.conservative_byteArrayGet' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_byteArrayGet

/-- info: 'IxCC.Src.ArrOp.conservative_byteArraySet' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_byteArraySet

/-- info: 'IxCC.Src.ArrOp.conservative_byteArrayPush' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_byteArrayPush

/-- info: 'IxCC.Src.ArrOp.conservative_byteArrayAppend' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArrOp.conservative_byteArrayAppend

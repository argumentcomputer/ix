import IxCC.Cfg.Rc.DropUniq
import IxCC.Cfg.Rc.Proof.Array.Sound
import IxCC.Recheck.DefAsserts

/-! Exact axiom fences for the classification of static drops (`Cfg.Rc.DropUniq`, lane D's D2):
the releases of statically unique values, and the soundness of their classification
(`collectFun_sound`, the counterpart of `Cfg.Rc.ArrayUniq.collectFun_sound`). Every theorem depends
on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Cfg.Rc.DropUniq.collectCode_preserves_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.collectCode_preserves_false

/-- info: 'IxCC.Cfg.Rc.DropUniq.collectCode_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.collectCode_sound

/-- info: 'IxCC.Cfg.Rc.DropUniq.collectFun_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.collectFun_sound

/-- info: 'IxCC.Cfg.Rc.DropUniq.classified_dec_uniq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.classified_dec_uniq

/-! ### The static drop (D2 steps 2-6): the free, its specification, the lowering, the simulation,
the restated lemmas, and the text checks `DefAsserts` uses. -/

/-- info: 'IxCC.Cfg.Rc.ArrayUniq.ProgramUniqSets.get?_insert_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.ArrayUniq.ProgramUniqSets.get?_insert_self

/-- info: 'IxCC.Cfg.Rc.ArrayUniq.ProgramUniqSets.get?_insert_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.ArrayUniq.ProgramUniqSets.get?_insert_ne

/-- info: 'IxCC.Cfg.Rc.DropUniq.collectProgram_get?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.collectProgram_get?

/-- info: 'IxCC.Cfg.Rc.DropUniq.collectAll_sets' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.collectAll_sets

/-- info: 'IxCC.Cfg.Rc.DropUniq.collectAll_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.collectAll_sound

/-- info: 'IxCC.Cfg.Rc.DropUniq.isUniqDec_get?' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.isUniqDec_get?

/-- info: 'IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.dec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.dec

/-- info: 'IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.dropSlot' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.dropSlot

/-- info: 'IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.jpBody' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.jpBody

/-- info: 'IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.jpCont' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.jpCont

/-- info: 'IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.alts' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.alts

/-- info: 'IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.classified' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropUniq.UniqDecsOkSome.classified

/-- info: 'IxCC.Rt.Rc.Array.recycle_unique_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.recycle_unique_leaf

/-- info: 'IxCC.Rt.Rc.Array.freeLeaf_release_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.freeLeaf_release_unified

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrRaw_freeLeaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrRaw_freeLeaf

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrConsume_dec_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrConsume_dec_tagged

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrConsume_dec_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrConsume_dec_free

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrProcs_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrProcs_length

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrRawTablesOf_freeLeaf_abi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrRawTablesOf_freeLeaf_abi

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ValRepOk_packed_noRefs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ValRepOk_packed_noRefs

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_dec_marker_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_dec_marker_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_free_marker_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_free_marker_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_release_marker_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_release_marker_step

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_physical_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_physical_dec

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_physical_dropSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_physical_dropSlot

/-- info: 'IxCC.Recheck.DefAsserts.packedReplicate_callees' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.packedReplicate_callees

/-- info: 'IxCC.Recheck.DefAsserts.packedAlloc_callees' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.packedAlloc_callees

/-- info: 'IxCC.Recheck.DefAsserts.freeLeaf_callees' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.freeLeaf_callees

/-- info: 'IxCC.Recheck.DefAsserts.packedExtract_callees' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.packedExtract_callees

/-- info: 'IxCC.Recheck.DefAsserts.packedOpsExtract_callees' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.packedOpsExtract_callees

/-- info: 'IxCC.Recheck.DefAsserts.opsCopy_callees' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.opsCopy_callees

/-! ### The classification on small bodies (`#guard`; lane D, D2) -/

namespace IxCCTests.Fences.DropUniq

open IxCC

private def mkFun (ps : List Fir.Var) : Fir.Fun :=
  { key := .dispatch 0, params := ps.map (·, .tobj), body := .trap, vars := 20 }

/-- A fresh array released: a static drop. -/
private def freshDrop : Own.Plain.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)]) (.act (.dec 1) (.ret (.lit (.nat 0))))

#guard (Cfg.Rc.DropUniq.collectFun (mkFun []) freshDrop).get? 1 == some true

/-- A parameter released (never inferred unique here): a counted release. -/
private def paramDrop : Own.Plain.Code := .act (.dec 0) (.ret (.lit (.nat 0)))

#guard (Cfg.Rc.DropUniq.collectFun (mkFun [0]) paramDrop).get? 0 == some false

/-- A fresh array shared (`inc`) then released twice: counted releases. -/
private def sharedDrop : Own.Plain.Code :=
  .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
    (.act (.inc 1 1) (.act (.dec 1) (.act (.dec 1) (.ret (.lit (.nat 0))))))

#guard (Cfg.Rc.DropUniq.collectFun (mkFun []) sharedDrop).get? 1 == some false

-- A unique parameter (`uniqs` mask) released: a static drop.
#guard (Cfg.Rc.DropUniq.collectFun (mkFun [0]) paramDrop .leaf [] .leaf ([true], false)).get? 0 ==
  some true

end IxCCTests.Fences.DropUniq

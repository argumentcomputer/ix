import IxCC.Fir.Unit.Sound
import IxCC.Fir.Unit.Syntax
import IxCC.IxIR.Bounded
import IxCC.Own.Plain.InPlace
import IxCC.Own.Plain.Proof.InPlace
import IxCC.Own.Plain.Proof.NoRcEval
import IxCC.Shape.FlatLayout
import IxCC.Shape.Proof.FlatLayout
import IxCC.Tool.DeclineCensus

/-! Required axiom fences for the unit-typed Fir fragment (`IxCC.Fir.Unit.Sound`), the bounded IR
(`IxCC.IxIR.Bounded`), in-place updates and the `@[no_rc]` evaluation witness (`IxCC.Own.Plain.*`),
the flat layout (`IxCC.Shape.Proof.FlatLayout`) and the decline census (`IxCC.Tool.DeclineCensus`).

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Fir.Unit.UnitGraph.build_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Unit.UnitGraph.build_sound

/-- info: 'IxCC.Fir.Unit.linkUnits_behaviour_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Unit.linkUnits_behaviour_sound

/-- info: 'IxCC.Fir.Unit.linkUnits_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Unit.linkUnits_sound

/-- info: 'IxCC.Fir.Unit.linkUnits_sound_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Unit.linkUnits_sound_export

/-- info: 'IxCC.Fir.Unit.relink_preserve_export_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.Unit.relink_preserve_export_spec

/-- info: 'IxCC.IxIR.Bounded.getArray_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.IxIR.Bounded.getArray_spec

/-- info: 'IxCC.IxIR.Bounded.getBlob_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.IxIR.Bounded.getBlob_spec

/-- info: 'IxCC.IxIR.Bounded.getListAcc_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.IxIR.Bounded.getListAcc_spec

/-- info: 'IxCC.IxIR.Bounded.getList_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.IxIR.Bounded.getList_spec

/-- info: 'IxCC.IxIR.Bounded.getNatFuel_spec_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.IxIR.Bounded.getNatFuel_spec_le

/-- info: 'IxCC.IxIR.Bounded.getNat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.IxIR.Bounded.getNat_spec

/-- info: 'IxCC.IxIR.Bounded.getString_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.IxIR.Bounded.getString_spec

/-- info: 'IxCC.IxIR.Bounded.run_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.IxIR.Bounded.run_spec

/-- info: 'IxCC.Own.Plain.InPlace.checkInPlace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.InPlace.checkInPlace_sound

/-- info: 'IxCC.Own.Plain.checkSemanticNoRc_eval_export_refines_reclaims' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkSemanticNoRc_eval_export_refines_reclaims

/-- info: 'IxCC.Shape.fieldTySizeAlign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Shape.fieldTySizeAlign_spec

/-- info: 'IxCC.Shape.flatCapOfClass_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Shape.flatCapOfClass_spec

/-- info: 'IxCC.Shape.validateFlatLayout_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Shape.validateFlatLayout_sound

import IxCC.Rt.Rc.Gen.Proof.CountFrames

/-! Exact axiom inventory of the general-layout heap. -/

/-- info: 'IxCC.Rt.Rc.Gen.CursorChain.update_count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.CursorChain.update_count

/-- info: 'IxCC.Rt.Rc.Gen.ReleaseInvariant.count_cursor_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.ReleaseInvariant.count_cursor_frame

/-- info: 'IxCC.Rt.Rc.Gen.ReleaseInvariant.count_slot_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.ReleaseInvariant.count_slot_frame

import IxCC.Rt.Rc.Proof.CountFrames

/-! Exact accepted RC axiom inventory. -/

/-- info: 'IxCC.Rt.Rc.Procs.CursorChain.update_count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.CursorChain.update_count

/-- info: 'IxCC.Rt.Rc.Procs.ReleaseInvariant.count_cursor_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.ReleaseInvariant.count_cursor_frame

/-- info: 'IxCC.Rt.Rc.Procs.ReleaseInvariant.count_slot_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.ReleaseInvariant.count_slot_frame

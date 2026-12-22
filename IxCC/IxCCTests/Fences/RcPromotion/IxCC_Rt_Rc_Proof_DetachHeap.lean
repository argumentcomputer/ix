import IxCC.Rt.Rc.Proof.DetachHeap

/-! Exact accepted RC axiom inventory. -/

/-- info: 'IxCC.Rt.Rc.Procs.HeapLive.detach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.HeapLive.detach

/-- info: 'IxCC.Rt.Rc.Procs.free_live_old' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.free_live_old

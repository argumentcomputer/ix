import IxCC.Rt.Rc.Proof.ProtectedOps

/-! Exact accepted RC axiom inventory. -/

/-- info: 'IxCC.Rt.Rc.Procs.ReleaseInvariant.advance_protected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.ReleaseInvariant.advance_protected

/-- info: 'IxCC.Rt.Rc.Procs.ReleaseInvariant.count_protected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.ReleaseInvariant.count_protected

/-- info: 'IxCC.Rt.Rc.Procs.ReleaseInvariant.detach_protected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.ReleaseInvariant.detach_protected

/-- info: 'IxCC.Rt.Rc.Procs.ReleaseInvariant.recycle_protected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Procs.ReleaseInvariant.recycle_protected

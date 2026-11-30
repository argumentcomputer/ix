import IxCC.Cfg.Rc.Proof.Physical.Bridge.NatChunk

/-! Exact accepted RC axiom inventory. -/

/-- info: 'IxCC.Rt.Proof.splice_run' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Proof.splice_run

/-- info: 'IxCC.Rt.Proof.putAll_get?_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.putAll_get?_at

/-- info: 'IxCC.Rt.Proof.labels_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.labels_splice

/-- info: 'IxCC.Rt.Proof.open_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.open_splice

/-- info: 'IxCC.Rt.Proof.ext_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.ext_splice

/-- info: 'IxCC.Rt.Proof.natSafe2_run' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Proof.natSafe2_run

/-- info: 'IxCC.Rt.Proof.natOvf2_run' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Rt.Proof.natOvf2_run

/-- info: 'IxCC.Rt.Proof.natPred_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Rt.Proof.natPred_run

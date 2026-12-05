import IxCC.Cfg.Rc.DropUniq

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

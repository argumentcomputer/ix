import IxCC.Cfg.Rc.Proof.Array.PoolInit

/-! Exact axiom inventory: the unified heap's start with a literal pool (lane nat-rc, O13). -/

/-- info: 'IxCC.Cfg.Rc.Proof.Array.ArrHeapState.initializePool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.ArrHeapState.initializePool

import IxCC.Lir.Opt.Trmc
import IxCC.Lir.Proof.Opt.Trmc

/-! Required axiom fences for tail recursion modulo cons (`IxCC.Lir.Proof.Opt.Trmc`). The pass itself
(`IxCC.Lir.Opt.Trmc`) is not called by `Lir.Opt.run`.

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Lir.Opt.Trmc.matchTrmcBlock_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.Trmc.matchTrmcBlock_spec

/-- info: 'IxCC.Lir.Opt.Trmc.noMutualRecursion_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.Trmc.noMutualRecursion_sound

/-- info: 'IxCC.Lir.Opt.Trmc.shift_takeEdge_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.Trmc.shift_takeEdge_sim

/-- info: 'IxCC.Lir.Opt.Trmc.trmcFunc_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.Trmc.trmcFunc_sim

/-- info: 'IxCC.Lir.Opt.Trmc.trmcProgram_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.Trmc.trmcProgram_sim

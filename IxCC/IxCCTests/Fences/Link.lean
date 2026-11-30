import IxCC.Link.Statement
import IxCC.Link.Instr
import IxCC.Link.InstrSim
import IxCC.Link.SlowCallRc
import IxCC.Link.SlowCallRcBridge

/-! Exact axiom fences for the `Nat` unit's link (`IxCC.Link`): the key renaming
(`Link/Rename.lean`), the relabelling simulation at `Fir` (`Link/FirSim.lean`), `linkFir` and
`FirLinked` (`Link/Fir.lean`), the unit's identity (`Link/UnitId.lean`) and the linking statement
(`Link/Statement.lean`), and the instrumented semantics with `Fir.eval_ne_resource`
(`Link/Instr.lean`), and its link (`Link/InstrSim.lean`). Every theorem depends strictly on subsets of
`[propext, Classical.choice, Quot.sound]`. Expected messages are preserved verbatim. -/

/-- info: 'IxCC.Link.ctorKeyMapCId_leftInverse' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Link.ctorKeyMapCId_leftInverse

/-- info: 'IxCC.Link.ctorKeyMapCId_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Link.ctorKeyMapCId_injective

/-- info: 'IxCC.Link.cidUnmap_cidMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.cidUnmap_cidMap

/-- info: 'IxCC.Fir.Code.relabel_id' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Fir.Code.relabel_id

/-- info: 'IxCC.Link.FirSim.eval_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.FirSim.eval_refines

/-- info: 'IxCC.Link.FirSim.evalCall_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.FirSim.evalCall_refines

/-- info: 'IxCC.Link.FirSim.run_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.FirSim.run_refines

/-- info: 'IxCC.Link.insertFuns_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.insertFuns_below

/-- info: 'IxCC.Link.insertFuns_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.insertFuns_unit

/-- info: 'IxCC.Link.hyp_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.hyp_main

/-- info: 'IxCC.Link.hyp_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.hyp_unit

/-- info: 'IxCC.Link.modelRel_relabel' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Link.modelRel_relabel

/-- info: 'IxCC.Link.boolVal_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.boolVal_unit

/-- info: 'IxCC.Link.linkFir_parts' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Link.linkFir_parts

/-- info: 'IxCC.Link.linkFir_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.linkFir_linked

/-- info: 'IxCC.Link.UnitId.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.UnitId.check_iff

/-- info: 'IxCC.Link.UnitId.binds_image_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.UnitId.binds_image_iff

/-- info: 'IxCC.Link.LinkStatement.transitional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.LinkStatement.transitional

/-- info: 'IxCC.Fir.eval_ne_resource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.eval_ne_resource

/-- info: 'IxCC.Fir.evalCall_ne_resource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Fir.evalCall_ne_resource

/-- info: 'IxCC.Link.Instr.eval_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.Instr.eval_agrees

/-- info: 'IxCC.Link.Instr.run_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.Instr.run_agrees

/-- info: 'IxCC.Link.NatLib.hookOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.NatLib.hookOk

/-- info: 'IxCC.Link.NatLib.spec_instr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.NatLib.spec_instr

/-- info: 'IxCC.Link.NatLib.total_instr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.NatLib.total_instr

/-- info: 'IxCC.Link.primResult_of_primVal' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Link.primResult_of_primVal

/-- info: 'IxCC.Link.Instr.eval_bind_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.Instr.eval_bind_arg

/-- info: 'IxCC.Link.Instr.eval_bind_ctor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.Instr.eval_bind_ctor

/-- info: 'IxCC.Link.Instr.eval_bind_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.Instr.eval_bind_proj

/-- info: 'IxCC.Link.InstrSim.eval_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.InstrSim.eval_refines

/-- info: 'IxCC.Link.InstrSim.run_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.InstrSim.run_refines

/-- info: 'IxCC.Link.slowHook_relabel' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Link.slowHook_relabel

/-- info: 'IxCC.Link.hookHyp_unit' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Link.hookHyp_unit

/-- info: 'IxCC.Link.linkFir_instrLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.linkFir_instrLinked

/-- info: 'IxCC.Link.Instr.eval_ne_resource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.Instr.eval_ne_resource

/-- info: 'IxCC.Link.Instr.run_ne_resource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.Instr.run_ne_resource

/-- info: 'IxCC.Link.SlowCallRc.slowPathForm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.SlowCallRc.slowPathForm

/-- info: 'IxCC.Link.SlowCallRc.fromUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.SlowCallRc.fromUnit

/-- info: 'IxCC.Link.SlowCallRc.fromLinkFir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.SlowCallRc.fromLinkFir

/-- info: 'IxCC.Link.slowProcs_entryOf' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Link.slowProcs_entryOf

/-- info: 'IxCC.Link.SlowCallsRc.toSlowEntriesRc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.SlowCallsRc.toSlowEntriesRc

/-- info: 'IxCC.Link.slowEntriesRc_of_linkFir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Link.slowEntriesRc_of_linkFir

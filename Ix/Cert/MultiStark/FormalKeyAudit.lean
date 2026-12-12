import Ix.Cert.MultiStark.KeyGraphBridge
import Ix.Cert.MultiStark.KeyGraphLink

/-! # Audit surface of the Lean-computed verifying key (`Ix.Cert.MultiStark.FormalKeyAudit`)

Pins the statements and the axioms of the key-graph theorems: the port of the graph compiler is
sound for every ring (`compileGraph_sound`), a key computed by `formalKeyOf` refines the lowering
(`formalKeyOf_refines_lowerFullSystem`) and passes its checks (`formalKeyOf_checks`), and key
bytes equal to its encoding decode to it (`keyBytes_refines_lowerFullSystem`), and the system of a
refining key yields AIR satisfaction of the lowering (`circuitAirSatisfied_of_refines`). Each
depends only
on `propext`, `Classical.choice` and `Quot.sound`.
-/

/--
info: 'Ix.Cert.MultiStark.KeyGraph.compileGraph_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.KeyGraph.compileGraph_sound

/--
info: 'Ix.Cert.MultiStark.FormalKey.keyCircuitOf_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.FormalKey.keyCircuitOf_refines

/--
info: 'Ix.Cert.MultiStark.FormalKey.formalKeyOf_refines_lowerFullSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.FormalKey.formalKeyOf_refines_lowerFullSystem

/--
info: 'Ix.Cert.MultiStark.FormalKey.formalKeyOf_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.FormalKey.formalKeyOf_checks

/--
info: 'Ix.Cert.MultiStark.FormalKey.keyBytes_refines_lowerFullSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.FormalKey.keyBytes_refines_lowerFullSystem

/--
info: 'Ix.Cert.MultiStark.FormalKey.toZMod_toFelt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.FormalKey.toZMod_toFelt

/--
info: 'Ix.Cert.MultiStark.FormalKey.circuitAirSatisfied_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.FormalKey.circuitAirSatisfied_of_refines

/--
info: 'Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines

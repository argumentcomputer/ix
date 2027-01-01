import Ix.Cert.Aggr.V7PairEntry

/-! Binary join checks on both deployed preparations. Ordered heap
controls run in `Tests.Ix.FormalProdGuards`. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)

run_cmd do
  for p in [_root_.MultiStark.V7.aggregateV7CompactProgram, fixedTemplate] do
    let ready ← Lean.ofExcept (Modules.prepareWithKey (·.val) p [_root_.MultiStark.aggregateV7Entry])
    let src := ready.environment.source
    let agrees (s : Source F) := check s && checkFns s Pair.program && checkFns s PairDispatch.program
    unless agrees src do throwError "the deployed pair dispatcher or join did not match"
    for name in _root_.MultiStark.aggregateV7Entry :: pairNames do
      let fs := src.program.functions.map fun f =>
        if f.name == name then { f with body := .tuple [] } else f
      if agrees { src with program := { src.program with functions := fs } } then
        throwError "accepted a mutated v7 dispatcher or pair controller"

/-- info: 'Ix.Cert.Aggr.V7Child.pairSlotRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairSlotRows

/-- info: 'Ix.Cert.Aggr.V7Child.pairDispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairDispatch

/-- info: 'Ix.Cert.Aggr.V7Child.pairSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairSlots

/-- info: 'Ix.Cert.Aggr.V7Child.pairInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairInputs

/-- info: 'Ix.Cert.Aggr.V7Child.pairChildrenBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairChildrenBinding

/-- info: 'Ix.Cert.Aggr.V7Child.verifiedPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedPair

end Ix.Cert.Aggr.V7Child

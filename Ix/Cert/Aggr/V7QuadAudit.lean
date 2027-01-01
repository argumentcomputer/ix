import Ix.Cert.Aggr.V7QuadEntry

/-! Check both quad controllers. The per-decoder heap cases run in
`Tests.Ix.FormalProdGuards`. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)

run_cmd do
  for p in [_root_.MultiStark.V7.aggregateV7CompactProgram, fixedTemplate] do
    let prepared ← Lean.ofExcept (Modules.prepareWithKey (·.val) p [_root_.MultiStark.aggregateV7Entry])
    let src := prepared.environment.source
    unless check src && checkFns src Quad.program do
      throwError "the deployed quad call graph did not match"
    for name in quadNames do
      let functions := src.program.functions.map fun f =>
        if f.name == name then { f with body := .tuple [] } else f
      let changed := { src with program := { src.program with functions } }
      if checkFns changed Quad.program then throwError "accepted a mutated quad controller"

/-- info: 'Ix.Cert.Aggr.V7Child.decoderWords_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decoderWords_sound

/-- info: 'Ix.Cert.Aggr.V7Child.boundSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundSlot

/-- info: 'Ix.Cert.Aggr.V7Child.quadSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadSlots

/-- info: 'Ix.Cert.Aggr.V7Child.verifiedQuad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedQuad

end Ix.Cert.Aggr.V7Child

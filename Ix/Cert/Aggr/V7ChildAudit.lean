import Ix.Cert.Aggr.V7ChildBounds

/-! # Controls and axiom checks for the v7 wrapper statements

Check both production preparations. Deleting a comparison while keeping the
function name and signature must invalidate the selected-function check.
The compiled heap controls are in `Tests.Ix.FormalProdGuards`.
-/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)

private def removeComparison (s : Source F) : Source F :=
  { s with program := { s.program with functions := s.program.functions.map fun f =>
      if f.name == "AggregationV7::aggr_assert_digest" then { f with body := .tuple [] } else f } }

run_cmd do
  for p in [_root_.MultiStark.V7.aggregateV7CompactProgram, fixedTemplate] do
    let ready ← Lean.ofExcept (Modules.prepareWithKey (·.val) p [_root_.MultiStark.aggregateV7Entry])
    let actual := ready.environment.source
    unless check actual do throwError "the shipped v7 child path was rejected"
    if check (removeComparison actual) then throwError "the digest-comparison mutation was accepted"

/-- info: 'Ix.Cert.Aggr.V7Child.checkedChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedChild

/-- info: 'Ix.Cert.Aggr.V7Child.ChildVerification.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChildVerification.batch

/-- info: 'Ix.Cert.Aggr.V7Child.wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wrap

/-- info: 'Ix.Cert.Aggr.V7Child.leafWrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leafWrap

/-- info: 'Ix.Cert.Aggr.V7Child.recursiveWrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursiveWrap

end Ix.Cert.Aggr.V7Child

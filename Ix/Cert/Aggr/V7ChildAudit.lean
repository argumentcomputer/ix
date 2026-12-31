import Ix.Cert.Aggr.V7ChildBounds

/-! # Controls and axiom checks for the v7 wrapper statements

Check both production preparations. Deleting a comparison while keeping the
function name and signature must invalidate the selected-function check.
The heap controls exercise the actual call filter and canonical byte encoding.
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

private def fixtureCalls (xs : List F) : Calls :=
  let ptr (i : Nat) : Val := .ptr (.enum wordNode) i
  let cells : Heap F := xs.zipIdx.map fun (x, i) =>
    .construct wordNode "Cons" [wordV x, ptr (i + 1)]
  [⟨decoder, [.field 0, ptr 0, .field 7, .field 11, IxVM.Refinement.digestValue
    (0 : Ix.Cert.IxVMBridge.Digest16)], cells ++ [.construct wordNode "Nil" []]⟩]

private def leafWords : List F := ([(1 : F), 7] ++ (List.range 16).map fun i => ((i + 1 : Nat) : F))

#guard carriesRow (fixtureCalls leafWords) leafWords
#guard !carriesRow [] leafWords
#guard !carriesRow (fixtureCalls leafWords) (leafWords.take 10)
#guard !carriesRow (fixtureCalls leafWords) (leafWords.set 17 0)
#guard !carriesRow (fixtureCalls (leafWords ++ [0])) leafWords
#guard !carriesRow (fixtureCalls (leafWords.set 17 (2^32 + 16))) leafWords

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

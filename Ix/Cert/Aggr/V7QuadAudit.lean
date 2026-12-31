import Ix.Cert.Aggr.V7QuadEntry

/-! Controls for both quad controllers and the per-decoder heap check. -/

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

private def ptr (i : Nat) : Val := .ptr (.enum wordNode) i
private def rowCall (kind : F) (xs : List F) : Call F :=
  let cells : Heap F := xs.zipIdx.map fun (x, i) => .construct wordNode "Cons" [wordV x, ptr (i+1)]
  ⟨decoder, [.field kind, ptr 0, .field 7, .field 11, IxVM.Refinement.digestValue
    (0 : Ix.Cert.IxVMBridge.Digest16)], cells ++ [.construct wordNode "Nil" []]⟩

private def leafWords : List F := [1, 7] ++ (List.range 16).map (fun i => (i : F))
private def innerWords : List F := [1, 11] ++ List.replicate 16 0 ++ leafWords.drop 2
private def a := rowCall 0 leafWords
private def b := rowCall 1 innerWords
private def malformed : Call F :=
  { a with heap := a.heap.set 0 (.construct wordNode "Cons"
      [.tuple (.field 256 :: List.replicate 7 (.field 0)), ptr 1]) }

-- The byte check is independent of the controller's own length and u32 checks.
#guard decoderWords a.heap (ptr 0) == some leafWords
#guard decoderWords b.heap (ptr 0) == some innerWords
#guard canonicalDecoders [a, b, a, b]
#guard !canonicalDecoders []
#guard !canonicalDecoders [a, b, a, malformed]
#guard !canonicalDecoders [a, { b with args := [] }]
#guard !canonicalDecoders [a, b, { a with heap := a.heap.take 18 }]
#guard !canonicalDecoders [rowCall 1 (innerWords ++ [0])]
#guard !canonicalDecoders [{ a with heap := a.heap.set 0 (.construct wordNode "Cons" [wordV 0, ptr 0]) }]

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

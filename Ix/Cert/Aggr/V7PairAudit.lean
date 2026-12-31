import Ix.Cert.Aggr.V7PairEntry

/-! Binary join checks on the two actual preparations, plus ordered
heap controls. No synthetic call here substitutes for a full proof. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open _root_.Aggr (ChildKind)
open IxVM.Refinement (packDigest digestValue)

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

private def fixtureKeys : WrapKeys where
  vmKey := "vm".toUTF8
  vmIdx := ⟨7, by decide⟩
  selfKey := "aggregation".toUTF8
  aggrIdx := ⟨11, by decide⟩

private def keyPtr (i : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) i
private def rowPtr (i : Nat) : Val := .ptr (.enum wordNode) i
private def allowed := packDigest (Address.b2m16 fixtureKeys.allowed)
private def publicRow (k : ChildKind) (out : ByteArray) : List F :=
  match k with
  | .ixvm => Ix.Cert.IxVMBridge.claimFp 7 (packDigest (Address.b2m16 out))
  | .aggr => Ix.Cert.IxVMBridge.aggrClaimFp 11 allowed (packDigest (Address.b2m16 out))

private def fixtureDecoder (k : ChildKind) (xs : List F) : Call F :=
  let cells : Heap F := xs.zipIdx.map fun (x, i) =>
    .construct wordNode "Cons" [wordV x, rowPtr (i + 1)]
  ⟨decoder, [natV k.code, rowPtr 0, natV 7, natV 11, digestValue allowed],
    cells ++ [.construct wordNode "Nil" []]⟩

private def joinCall (mode : Bool) (l r : ChildKind) : Call F :=
  ⟨pairName mode, [natV l.code, natV r.code, keyPtr 0, keyPtr 1, natV 7, natV 11,
    digestValue allowed, digestValue (packDigest (Address.b2m16 "output".toUTF8))],
    [keyCell fixtureKeys.vmKey, keyCell fixtureKeys.selfKey]⟩

private def sample (mode : Bool) (l r : ChildKind) (shape : Nat) : Bool :=
  let x := publicRow l "left".toUTF8
  let y := publicRow r "right".toUTF8
  let a := fixtureDecoder l x
  let b := fixtureDecoder r y
  let c := joinCall mode l r
  pairShape mode l r == shape && pairIdentity fixtureKeys [c, a, b] &&
    pairRows [c, a, b] == some (x, y) && pairRows [c, b, a] != some (x, y)

#guard sample false .ixvm .ixvm 2
#guard sample false .ixvm .aggr 3
#guard sample false .aggr .ixvm 4
#guard sample false .aggr .aggr 5
#guard sample true .ixvm .ixvm 6
#guard sample true .ixvm .aggr 7
#guard sample true .aggr .ixvm 8
#guard sample true .aggr .aggr 9

private def pairCall := joinCall true .ixvm .aggr
private def leftCall := fixtureDecoder .ixvm (publicRow .ixvm "left".toUTF8)
private def rightCall := fixtureDecoder .aggr (publicRow .aggr "right".toUTF8)
#guard !pairIdentity fixtureKeys []
#guard !pairIdentity fixtureKeys [{ pairCall with heap := pairCall.heap.reverse }]
#guard !pairIdentity fixtureKeys [{ pairCall with args := pairCall.args.set 4 (natV 11) }]
#guard !pairIdentity fixtureKeys [{ pairCall with args := pairCall.args.set 5 (natV 7) }]
#guard !pairIdentity fixtureKeys [{ pairCall with name := "AggregationV7::aggr_wrap" }, pairCall]
#guard (pairRows [leftCall]).isNone
#guard (pairRows [leftCall, rightCall, rightCall]).isNone
#guard (pairRows [leftCall, { rightCall with args := [] }]).isNone
#guard (pairRows [{ leftCall with heap := leftCall.heap.take 18 }, rightCall]).isNone
#guard (pairRows [leftCall, { rightCall with heap := rightCall.heap.take 34 }]).isNone
#guard !carriesPairBodies [leftCall, rightCall] ByteArray.empty ByteArray.empty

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

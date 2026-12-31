import Ix.Cert.Aggr.V7QuadChildren

/-! Controls for ordered v7 quad inputs. Synthetic heap calls test
slot order and duplicate handling independently of proof verification. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open IxVM.Refinement (packDigest digestValue)

private def quadKeysFixture : WrapKeys where
  vmKey := "vm".toUTF8
  vmIdx := ⟨7, by decide⟩
  selfKey := "aggregation".toUTF8
  aggrIdx := ⟨11, by decide⟩

private def keyAt (i : Nat) : Val := .ptr (.tuple (List.replicate 64 .field)) i
private def rowAt (i : Nat) : Val := .ptr (.enum wordNode) i

private def selectedQuad (mode : Bool) : Call F :=
  ⟨quadName mode, quadArgs quadKeysFixture (keyAt 0) (keyAt 1) "output".toUTF8,
    [keyCell quadKeysFixture.vmKey, keyCell quadKeysFixture.selfKey]⟩

private def sampleDecoder (kind : F) (xs : List F) : Call F :=
  let cells : Heap F := xs.zipIdx.map fun (x, i) =>
    .construct wordNode "Cons" [wordV x, rowAt (i + 1)]
  ⟨decoder, [.field kind, rowAt 0, natV 7, natV 11,
    digestValue (packDigest (Address.b2m16 quadKeysFixture.allowed))],
    cells ++ [.construct wordNode "Nil" []]⟩

private def vmWords : List F :=
  Ix.Cert.IxVMBridge.claimFp 7 (packDigest (Address.b2m16 "vm claim".toUTF8))
private def aggrWords : List F :=
  Ix.Cert.IxVMBridge.aggrClaimFp 11 (packDigest (Address.b2m16 quadKeysFixture.allowed))
    (packDigest (Address.b2m16 "recursive claim".toUTF8))
private def vmCall := sampleDecoder 0 vmWords
private def aggrCall := sampleDecoder 1 aggrWords

#guard quadIdentity quadKeysFixture [selectedQuad false, vmCall, aggrCall, vmCall, aggrCall]
#guard quadIdentity quadKeysFixture [selectedQuad true, aggrCall, vmCall, vmCall, vmCall]
#guard !quadIdentity quadKeysFixture []
#guard !quadIdentity quadKeysFixture [{ selectedQuad true with args := (selectedQuad true).args.set 3 (natV 7) }]
#guard !quadIdentity quadKeysFixture [{ selectedQuad false with heap := (selectedQuad false).heap.reverse }]
#guard !quadIdentity quadKeysFixture [{ selectedQuad false with name := pairName true }, selectedQuad true]

-- Repeat an identical pair, then change only the middle two positions.
#guard quadRows [selectedQuad false, vmCall, aggrCall, vmCall, aggrCall] ==
  some ((vmWords, aggrWords), (vmWords, aggrWords))
#guard quadRows [vmCall, vmCall, aggrCall, aggrCall] !=
  some ((vmWords, aggrWords), (vmWords, aggrWords))
#guard quadRows [vmCall, vmCall, vmCall, vmCall] == some ((vmWords, vmWords), (vmWords, vmWords))
#guard (quadRows [vmCall, aggrCall, vmCall]).isNone
#guard (quadRows [vmCall, aggrCall, vmCall, aggrCall, vmCall]).isNone
#guard (quadRows [vmCall, aggrCall, vmCall, { aggrCall with heap := aggrCall.heap.take 34 }]).isNone
#guard !carriesQuadBodies [vmCall, aggrCall, vmCall, aggrCall]
  ByteArray.empty ByteArray.empty ByteArray.empty ByteArray.empty

/-- info: 'Ix.Cert.Aggr.V7Child.quadDispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadDispatch

/-- info: 'Ix.Cert.Aggr.V7Child.quadSlotRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadSlotRows

/-- info: 'Ix.Cert.Aggr.V7Child.quadInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadInputs

/-- info: 'Ix.Cert.Aggr.V7Child.quadChildrenBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadChildrenBinding

/-- info: 'Ix.Cert.Aggr.V7Child.verifiedQuadChildren' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedQuadChildren

end Ix.Cert.Aggr.V7Child

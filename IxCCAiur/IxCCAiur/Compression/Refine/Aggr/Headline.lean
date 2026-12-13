import IxCCAiur.Compression.RunChainChildren
import IxCCAiur.Compression.Refine.Aggr.Slice

/-! # The headline: children accepted by the circuit's child check (`Refine.Aggr.Headline`)

`ix_aggr_children_accepted` states `IxAggrGood` in terms of
`RunChain.ChildAcceptedInCircuit`, the predicate the root crossing's relation uses. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RecursionEntryPure
open MultiStarkSource.Aggregate (W)

/-- **The children of an accepting `ix_aggr` execution are accepted by the circuit's child
check.** For an execution with calls `cs` within the execution bound, there is the 80-byte
allowed blob whose packed BLAKE3 digest is the first public input, and every child
`childDec R cs i` (`i` below the number of child checks) is accepted by
`ChildAcceptedInCircuit` with the key digests the blob pins, or is the external child of
`aggr_dynamic_link`, accepted by the decode/verify core. -/
theorem ix_aggr_children_accepted {R : RepIface} (hG : IxAggrGood R)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 80 ∧ ad = wordsV (keyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit (allowedV blob) (allowedA blob)
          (childDec R cs i) ∨ (ExternalCheck cs i ∧ CoreAccepted (childDec R cs i)) := by
  obtain ⟨blob, hlen, harg, hgood⟩ := hG ob hb
  refine ⟨blob, hlen, harg, fun i hi => ?_⟩
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  have hok := hgood j c hc (by simpa using hn)
  obtain ⟨kb, cb, B, hchild, hcore, hpin⟩ := hok.childAt
  have hdec : childDec R cs i = (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) := by
    simp only [childDec, checkIdx, hidx, hchild]
  rw [hdec]
  have hcore' : verifyBatchBytesCore 1 (CompressWrapSpec.ofUInt8List kb)
      (CompressWrapSpec.ofUInt8List cb)
      (CompressWrapSpec.ofUInt8List (R.encodeProof (pinOf kb) B)) = 1 := by
    simpa only [ofUInt8List_eq_ofBytes] using hcore
  rcases hpin with hV | hA | hE
  · left
    refine ⟨0, ?_⟩
    have := proj8_wordsV (keyDigest_canon kb) (addrWords_canon _) hV
    simp only [aggrVerifyChildBytes, ↓reduceIte, beq_self_eq_true]
    rw [ofUInt8List_eq_ofBytes]
    rw [show packDigest (blake3HashBytes (WireBridge.ofBytes kb)) = allowedV blob from this,
      digestWordsEqNat_self]
    simpa [ofUInt8List_eq_ofBytes] using hcore'
  · left
    refine ⟨1, ?_⟩
    have := proj8_wordsV (keyDigest_canon kb) (addrWords_canon _) hA
    simp only [aggrVerifyChildBytes]
    rw [ofUInt8List_eq_ofBytes]
    rw [show packDigest (blake3HashBytes (WireBridge.ofBytes kb)) = allowedA blob from this]
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, digestWordsEqNat_self]
    simpa [ofUInt8List_eq_ofBytes] using hcore'
  · right
    obtain ⟨cE, hE, hEn⟩ := hE
    exact ⟨⟨j, cE, hidx, hE, hEn⟩, by simpa [CoreAccepted] using hcore'⟩

end Refine.Aggr

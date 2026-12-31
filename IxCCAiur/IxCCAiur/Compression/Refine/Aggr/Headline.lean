import IxCCAiur.Compression.RunChainChildren
import IxCCAiur.Compression.Refine.Aggr.KeyScope

/-! # Key and core acceptance of the decoded children

For the historical aggregate entry the loaded key is authenticated using
the complete B2M16 address. The old BLAKE3-only child predicate cannot
express that binding. The byte-level verification core is unchanged. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RecursionEntryPure
open MultiStarkSource.Aggregate (W)

open B2M16 (Addr64 b2m16Addr b2m16KeyDigest allowedV64 allowedA64)

/-- The decoded key has one of the two full addresses and the executed
verification core accepts the child bytes. -/
def PinnedChild64 (vm aggr : Addr64) (n : ByteArray × ByteArray × ByteArray) : Prop :=
  (b2m16Addr n.1.data.toList = vm ∨ b2m16Addr n.1.data.toList = aggr) ∧ CoreAccepted n

/-- Every child is checked against the actual identities or is identified
as the external child of a dynamic link, with its own verified key. -/
theorem ix_aggr_children_accepted {R : RepIface} (hG : IxAggrGood R)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        PinnedChild64 (allowedV64 blob) (allowedA64 blob)
          (childDec R cs i) ∨ (ExternalCheck cs i ∧ CoreAccepted (childDec R cs i)) := by
  obtain ⟨blob, hlen, harg, hgood⟩ := hG ob hb
  refine ⟨blob, hlen, harg, fun i hi => ?_⟩
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  have hok := hgood j c hc (by simpa using hn)
  obtain ⟨kb, cb, B, hchild, hcore, hpin⟩ := hok.childAt
  have hdec : childDec R cs i = (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) := by
    simp only [childDec, checkIdx, hidx, hchild]
  rw [hdec]
  have core : CoreAccepted
      (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) := by
    simpa [CoreAccepted, ofUInt8List_eq_ofBytes] using hcore
  rcases hpin with hV | hA | ⟨cE, hE, hn⟩
  · exact Or.inl ⟨Or.inl (by simpa using hV), core⟩
  · exact Or.inl ⟨Or.inr (by simpa using hA), core⟩
  · exact Or.inr ⟨⟨j, cE, hidx, hE, hn⟩, core⟩

end Refine.Aggr

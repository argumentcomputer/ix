import IxCCAiur.Compression.Refine.Aggr.Entry
import IxCCAiur.Compression.Refine.Aggr.Weak

/-! # The 64-byte `B2M16` vertical slice, composed (`Refine.Aggr.Final`)

From the callee statements `SliceLeaves R` and the entry's blob readers `EntryLeaves`:

* `children_accepted`: every child `childDec R cs i` of an accepting `ix_aggr` execution within
  the execution bound is accepted by the 64-byte `B2M16` aggregation circuit's child check
  (`ChildAcceptedInCircuit64`) with the 64-byte `B2M16` key addresses the 144-byte allowed blob
  pins (`allowedV64 blob`, `allowedA64 blob`), or is the external child of `aggr_dynamic_link`,
  which the decode/verify core accepts;
* `children_weakAccepted`: with the leaf `WeakLeaf R`, every child passes CertiFRI's weak pinned
  verifier at every key its key bytes decode to that passes the key-level checks. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RecursionEntryPure
open MultiStarkSource.Aggregate (W)
open Refine.Aggr.B2M16 (Addr64 allowedV64 allowedA64 b2m16Addr b2m16KeyDigest)

/-- **The 64-byte `B2M16` aggregation circuit's child check** on byte node `n = (kb, cb, pb)`:
the key bytes' 64-byte `B2M16` address matches either `aV` (`kind = 0`) or `aA` (`kind ≠ 0`),
and the decode/verify core (`verifyBatchBytesCore 1`) accepts `(kb, cb, pb)`. -/
def ChildAcceptedInCircuit64 (aV aA : Addr64) (n : ByteArray × ByteArray × ByteArray) : Prop :=
  (b2m16Addr n.1.data.toList = aV ∨ b2m16Addr n.1.data.toList = aA) ∧ CoreAccepted n

/-- **The children of an accepting `ix_aggr` execution are accepted by the 64-byte `B2M16`
circuit's child check.** -/
theorem ix_aggr_children_accepted64 {R : RepIface} (hG : IxAggrGood64 R)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        ChildAcceptedInCircuit64 (allowedV64 blob) (allowedA64 blob) (childDec R cs i) ∨
          (ExternalCheck cs i ∧ CoreAccepted (childDec R cs i)) := by
  obtain ⟨blob, hlen, harg, hgood⟩ := hG ob hb
  refine ⟨blob, hlen, harg, fun i hi => ?_⟩
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  have hok := hgood j c hc (by simpa using hn)
  obtain ⟨kb, cb, B, hchild, hcore, hpin⟩ := hok.childAt
  have hdec : childDec R cs i = (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) := by
    simp only [childDec, checkIdx, hidx, hchild]
  rw [hdec]
  have hcore' : CoreAccepted (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) := by
    simpa only [CoreAccepted, ofUInt8List_eq_ofBytes] using hcore
  rcases hpin with hV | hA | ⟨cE, hE, hEn⟩
  · exact Or.inl ⟨Or.inl hV, hcore'⟩
  · exact Or.inl ⟨Or.inr hA, hcore'⟩
  · exact Or.inr ⟨⟨j, cE, hidx, hE, hEn⟩, hcore'⟩

/-- The 64-byte check at the position of the `i`-th child check holds, with the child it reads. -/
theorem checkOk64_of_good64 {R : RepIface} {aV aA : Addr64} {cs : List (Call F)}
    (hgood : Good64 R aV aA cs) {i : Nat}
    (hi : i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length) :
    ∃ (cB : Call F) (kb cb : List UInt8) (B : BatchProof),
      childDec R cs i = (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) ∧
      ChildFacts R kb cb B cB := by
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, -⟩ := hgood j c hc (by simpa using hn)
  refine ⟨cB, kb, cb, B, ?_, h7⟩
  simp [childDec, checkIdx, hidx, childAt, h1, h2, h3, h4, h5, h6]

/-- **The children of an accepting `ix_aggr` execution pass CertiFRI's weak pinned verifier
under the key-level checks (64-byte `B2M16`).** -/
theorem ix_aggr_children_weakAccepted64 {R : RepIface} (hG : IxAggrGood64 R) (W' : WeakLeaf R)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length, ∃ len : Nat,
      ∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey (childDec R cs i).1 = some k →
        Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
        WireBridge.keyRowWeightsMirrorOk k = true →
        Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (childDec R cs i).1 = true →
        Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
        Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak (childDec R cs i).1
          (childDec R cs i).2.1 (childDec R cs i).2.2 = true := by
  obtain ⟨blob, -, -, hgood⟩ := hG ob hb
  intro i hi
  obtain ⟨cB, kb, cb, B, hdec, hcore, hone, hsys, hbok, sysV, bv, r', h', cs', hargs, hrs, hrb,
    hvb, hvbb⟩ := checkOk64_of_good64 hgood hi
  refine ⟨u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb)).val).claim,
    fun k hk hkey hunseg hwt hbounds hclaim => ?_⟩
  rw [hdec] at hk hbounds ⊢
  rw [hargs] at hvb
  have hrest := W'.verify_batch_rest hvb hvbb hsys hrs hbok hrb k hk hkey
  refine WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted (dV := keyDigest kb)
    (dA := keyDigest kb) ⟨0, ?_⟩ (by simpa using hone) rfl hk hkey hunseg hwt hbounds
    (by simpa using hclaim) hrest
  simp only [aggrVerifyChildBytes, beq_self_eq_true, ↓reduceIte, ofUInt8List_eq_ofBytes]
  rw [show packDigest (blake3HashBytes (WireBridge.ofBytes kb)) = keyDigest kb from rfl,
    digestWordsEqNat_self]
  simpa using hcore

theorem children_accepted {R : RepIface} (L : SliceLeaves R) (E : EntryLeaves)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        ChildAcceptedInCircuit64 (allowedV64 blob) (allowedA64 blob) (childDec R cs i) ∨
          (ExternalCheck cs i ∧ CoreAccepted (childDec R cs i)) :=
  ix_aggr_children_accepted64 (ix_aggr_good L E) ob hb

theorem children_weakAccepted {R : RepIface} (L : SliceLeaves R) (E : EntryLeaves)
    (W' : WeakLeaf R) {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length, ∃ len : Nat,
      ∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey (childDec R cs i).1 = some k →
        Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
        WireBridge.keyRowWeightsMirrorOk k = true →
        Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (childDec R cs i).1 = true →
        Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
        Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak (childDec R cs i).1
          (childDec R cs i).2.1 (childDec R cs i).2.2 = true :=
  ix_aggr_children_weakAccepted64 (ix_aggr_good L E) W' ob hb

/-- info: 'Refine.Aggr.children_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms children_accepted

/-- info: 'Refine.Aggr.children_weakAccepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms children_weakAccepted

end Refine.Aggr

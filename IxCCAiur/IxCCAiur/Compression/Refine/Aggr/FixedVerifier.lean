import IxCCAiur.Compression.Refine.Outer.Transfer
import IxCCAiur.Compression.Refine.StarkVerifier.BatchAssembly
import IxCCAiur.Compression.Refine.SysDes.Claims
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1

/-! # An observed child verification and its canonical proof

The generic aggregation controller reads a claim stream, checks its end,
then verifies a proof against exactly these claims. The proof bytes below
are a canonical reconstruction of the decoded batch. The reader obtains
the original proof from advice.
-/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure WireBridge Refine.Lenient Refine.StarkVerifier
open MultiStark (F)
open Refine.SysDes (readClaimsLax)

open private Refine.StarkVerifier.verifyBatchWithFloorF_claims_eq
  Refine.StarkVerifier.readClaimsNLax_total from IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof

variable {kb : ByteArray} {sv key r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}

private theorem nil_of_load {s : ByteList} {v : SourceValue F} (hb : RepBytes h s v)
    (ld : loadValue h v = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" [])) :
    s = .nil := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil _ => rfl
  | cons cell _ _ => simp [loadValue, cell] at ld

/-- The decoder reconstructs the batch used by the lenient verifier.
The claims are those returned to the caller in the final heap. -/
def ChildBatch (fuel : Nat) (kb cb : ByteArray) (h : Heap F) (r : SourceValue F) : Prop :=
  let k := ofBytes kb.data.toList
  let c := ofBytes cb.data.toList
  (readClaims c).ok = 1 ∧ RepU64ListList h (readClaims c).val r ∧
  ∃ (B : BatchProof) (pb : ByteArray),
    Refine.ProofDes.BatchProofOk (readSystem k).val.params.pinning B ∧
    (verifyBatchWithFloorF fuel 1 (readSystem k).val B).ok = 1 ∧
    assertSameClaims (batchClaims B.headers) (readClaims c).val = 1 ∧
    readBatchProof (readSystem k).val.params.pinning (ofBytes pb.data.toList) =
      { ok := 1, val := B, rest := .nil } ∧
    verifyBatchBytesCoreF fuel 1 k c (ofBytes pb.data.toList) = 1

/-- A claim stream extracted from the call and the corresponding batch
when the claim counts fit the strict reader's domain. -/
def ChildObserved (fuel : Nat) (kb : ByteArray) (h : Heap F) (r : SourceValue F) : Prop :=
  ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
    (readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
    (readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
    RepU64ListList h (readClaimsLax (ofBytes cb.data.toList)).val r ∧
    (cb.size < 2 ^ 35 → ChildBatch fuel kb cb h r)

theorem verify_child_observedF {fuel : Nat}
    (ob : ObsFn W "Aggregation::aggr_verify_child" [sv, key] h r h' cs)
    (hb : FieldArgsBounded cs callBound)
    (hsys : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (hrs : Refine.RepSys h (readSystem (ofBytes kb.data.toList)).val sv)
    (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧ ChildObserved fuel kb h' r := by
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_child».obs ob with
    ⟨k1, idx, len, k2, cidx, clen, v3, m3, cs3, m4, cs4, cv, restV, v6, m6, cs6,
      -, -, -, -, ev3, ev4, ld5, ev6, -, rfl, rfl, hcalls⟩
  subst hcalls
  obtain ⟨e3, l, hl, hs⟩ := Refine.Outer.read_byte_stream_bounded ev3
    (hb.mono fun x hx => by simp [hx])
  obtain ⟨e4, hc, cv', restV', ht, hrep, hr⟩ :=
    read_claims_refines_lax ev4 (show RepBytes m3 (ofBytes l) v3 from ⟨l, rfl, hs⟩)
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
  obtain ⟨rfl, rfl⟩ := ht
  have hnil := nil_of_load hr ld5
  have ext := ev6.heap_extends
  have hout := repU64ListList_mono ext hrep
  let cb : ByteArray := ⟨l.toArray⟩
  have hsize : cb.size = l.length := by simp [cb, ByteArray.size]
  have heq : cb.data.toList = l := by simp [cb]
  refine ⟨e3.trans (e4.trans ext), cb, hsize ▸ hl, by rw [heq]; exact hc,
    by rw [heq]; exact hnil, by rw [heq]; exact hout, ?_⟩
  intro small
  rw [hsize] at small
  have hcl := Refine.SysDes.readClaims_of_lax hc hnil small
  have ht := claimsTotalOk_of_readClaimsLax hc hnil small
  obtain ⟨hsok, hood, hs2, htl, hcap⟩ := readSystem_extra_ok hsys
  obtain ⟨i, rfl⟩ : ∃ i, idx = .field i := by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch_at».obs ev6 with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hadd, _⟩
    cases idx <;> simp [evalBinOp] at hadd ⊢
  obtain ⟨-, -, B, hw, hv, hsame⟩ := verify_batch_at_refinesF (fuel := fuel)
    (Refine.repSys_mono (e3.trans e4) hrs) hsok hood hs2 htl hcap hrep ht ev6
    (hb.mono fun x hx => by simp [hx]) (hsamp.mono fun x hx => by simp [hx])
  rw [← hcl] at hc ht hsame hout
  obtain ⟨pb, hrb, hbv⟩ := verifyBatchBytesCoreF_of_accept hsys hc hw hv hsame ht.toShort
  rw [Refine.StarkVerifier.verifyBatchWithFloorF_claims_eq hv] at hsame
  unfold ChildBatch
  rw [heq]
  exact ⟨hc, hout, B, pb, hw, hv, hsame, hrb, hbv⟩

theorem verify_child_observed
    (ob : ObsFn W "Aggregation::aggr_verify_child" [sv, key] h r h' cs)
    (hb : FieldArgsBounded cs callBound)
    (hsys : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (hrs : Refine.RepSys h (readSystem (ofBytes kb.data.toList)).val sv) :
    Heap.Extends h h' ∧ ChildObserved (cs.length + 1) kb h' r :=
  verify_child_observedF ob hb hsys hrs (sampleBound_of_length cs)

/-- Exact serialized length of one claim with no trailing bytes. Two
eight-byte count words precede the claim's limbs. -/
theorem single_claim_length {l : List UInt8} {c : U64List}
    (hok : (readClaimsLax (ofBytes l)).ok = 1)
    (hnil : (readClaimsLax (ofBytes l)).rest = .nil)
    (one : (readClaimsLax (ofBytes l)).val = .cons c .nil) :
    l.length = 16 + 8 * u64ListLen c := by
  unfold readClaimsLax at hok hnil one
  by_cases hm : (Refine.SysDes.readCountLax (ofBytes l)).ok = 0
  · simp [hm] at hok
  have good := (Refine.SysDes.readCountLax_ok01 (ofBytes l)).resolve_left hm
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, l1, rfl, _, hc⟩ :=
    Refine.SysDes.readCountLax_ok_inv good
  simp only [hc, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte] at hok hnil one
  have sum := (Refine.StarkVerifier.readClaimsNLax_total _ l1 hok).2
  rw [hnil, one] at sum
  simp only [U64ListList.toL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    byteListLen] at sum
  rw [Refine.ProofDes.u64ListLen_eq]
  simp only [List.length_cons]
  omega

/-- For the 10- and 18-word entry claims it suffices to establish the
single-claim shape on the observed return value. No byte bound is needed. -/
theorem ChildObserved.single {fuel : Nat} (seen : ChildObserved fuel kb h r) :
    ∃ cb : ByteArray, cb.size ≤ 8 * callBound + 7 ∧
      (readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      RepU64ListList h (readClaimsLax (ofBytes cb.data.toList)).val r ∧
      ∀ c, (readClaimsLax (ofBytes cb.data.toList)).val = .cons c .nil →
        u64ListLen c ≤ 18 → cb.size = 16 + 8 * u64ListLen c ∧ ChildBatch fuel kb cb h r := by
  obtain ⟨cb, size, ok, rest, rep, batch⟩ := seen
  refine ⟨cb, size, ok, rest, rep, fun c one width => ?_⟩
  have len : cb.size = 16 + 8 * u64ListLen c := by
    simpa only [Array.length_toList, ByteArray.size] using single_claim_length ok rest one
  exact ⟨len, batch (by omega)⟩

/-- info: 'Refine.Aggr.verify_child_observedF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_observedF

/-- info: 'Refine.Aggr.verify_child_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_child_observed

/-- info: 'Refine.Aggr.single_claim_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms single_claim_length

/-- info: 'Refine.Aggr.ChildObserved.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChildObserved.single

end Refine.Aggr

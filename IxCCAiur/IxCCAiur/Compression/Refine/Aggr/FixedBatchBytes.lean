import IxCCAiur.Compression.Refine.Aggr.FixedBatchSize

/-! # Canonical byte reconstruction for the fixed batch verifier

Use the observed checks and the remaining evaluations on the parsed batch
to recover the verifier on bytes. In particular the proof does not assume
a second generic verification of the same leaf.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedBatch
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure
open Refine.Lenient Refine.StarkVerifier
open private ofBytes_byteListToUInt8List from IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof
open WireBridge WireBridge.FixedChild
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)

/-- The results of the reader, header and public-claim checks on a fixed leaf. -/
structure ReadFacts (cb : ByteArray) (B : BatchProof) : Prop where
  size : cb.size = 96
  one : ∃ c, claims cb = .cons c .nil ∧ u64ListLen c = 10
  batch : ProofDes.BatchProofOk 1 B
  claimRead : (readClaims (ofBytes cb.data.toList)).ok = 1
  nonempty : shardHeaderListLen B.headers ≠ 0
  cap : shardHeaderListLen B.headers ≤ 65536
  count : shardProofListLen B.proofs = shardHeaderListLen B.headers
  pairs : assertClosurePairs B.messages u64Zero u64Zero 0 = 1
  same : assertSameClaims (CompressWrapPure.batchClaims B.headers) (claims cb) = 1

/-- Remaining calculations on the same batch. -/
structure Calculations (kb : ByteArray) (B : BatchProof) : Prop where
  budget : rowBudgetOk (sys kb) B.headers = 1
  challenges : (challenge (sys kb) B).ok = 1
  messages : (initial (sys kb) B).ok = 1
  accepted : (total (sys kb) B).ok = 1
  balanced : extIsZero (total (sys kb) B).lastAcc = 1

/-- Canonical proof bytes reconstructed from advice. -/
def encoded (B : BatchProof) : ByteArray :=
  ⟨(byteListToUInt8List (encodeBatchProof 1 B)).toArray⟩

variable {kb cb : ByteArray} {B : BatchProof}

theorem canonical (key : checkKey kb = true)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (r : ReadFacts cb B) (steps : Calculations kb B) :
    ofBytes (encoded B).data.toList = encodeBatchProof 1 B ∧
    readBatchProof 1 (ofBytes (encoded B).data.toList) =
      { ok := 1, val := B, rest := .nil } := by
  obtain ⟨_, k, _, dec, checks⟩ := checkKey_spec.mp key
  simp only [keyChecks, Bool.and_eq_true] at checks
  obtain ⟨pin, _⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks checks.1.1.1.1.1
  have rel := readSystem_decodeKey kb dec hk
  have hp : (sys kb).params.pinning = 1 := by
    unfold sys
    rw [rel.1.2.2.2.2.2.2.2, pin]
    rfl
  obtain ⟨sysok, _, widths, _⟩ := readSystem_extra_ok hk
  have short : ClaimsShort (CompressWrapPure.batchClaims B.headers) := by
    obtain ⟨c, one, width⟩ := r.one
    rw [(assertSameClaims_eq_one_iff _ _).mp r.same, one]
    rw [ProofDes.u64ListLen_eq] at width
    simp [ClaimsShort, U64ListList.toL, width]
  have w := batchProofWf_of_shardsF (fuel := 64) (S := sys kb) (B := B) r.cap r.count
    (by rw [r.pairs]; decide) (by
      rw [batchChallengesF_64]
      exact ne_of_eq_of_ne steps.challenges (by decide)) (by
      rw [verifyShardsWithFloorF_64, batchChallengesF_64]
      exact ne_of_eq_of_ne steps.accepted (by decide))
    sysok widths short (by rw [hp]; exact r.batch)
  rw [hp] at w
  have hb : ofBytes (encoded B).data.toList = encodeBatchProof 1 B := by
    simpa [encoded] using ofBytes_byteListToUInt8List (validBytes_encodeBatchProof w)
  refine ⟨hb, ?_⟩
  rw [hb]
  exact ProofDes.readBatchProof_encode le_rfl w

theorem run (key : checkKey kb = true)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (r : ReadFacts cb B) (steps : Calculations kb B)
    (klen : kb.size < 2 ^ 40) (plen : (encoded B).size < 2 ^ 40) :
    Run kb cb (encoded B) := by
  have parsed := (canonical key hk r steps).2
  have eq : proof (encoded B) = B := by unfold proof; rw [parsed]
  have fit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes (encoded B).data.toList) = true := by
    simp only [VerifierEntries.streamsFit, Bool.and_eq_true]
    have hcb : cb.size < 2 ^ 40 := by rw [r.size]; decide
    exact ⟨⟨streamFits_ofBytes_of_lt (by simpa only [Array.length_toList, ByteArray.size] using klen),
      streamFits_ofBytes_of_lt (by simpa only [Array.length_toList, ByteArray.size] using hcb)⟩,
      streamFits_ofBytes_of_lt (by simpa only [Array.length_toList, ByteArray.size] using plen)⟩
  obtain ⟨c, one, width⟩ := r.one
  constructor
  · exact hk
  · exact r.claimRead
  · rw [parsed]
  · exact fit
  · rw [eq]; exact r.nonempty
  · rw [eq]; exact r.cap
  · rw [eq]; exact r.count
  · rw [eq]; exact steps.budget
  · rw [eq]; exact r.pairs
  · rw [eq]; exact steps.challenges
  · rw [eq]; exact steps.messages
  · rw [eq]; exact steps.accepted
  · rw [eq]; exact steps.balanced
  · rw [eq]; exact r.same
  · rw [one]; rfl
  · rw [one]; exact width

/-- Table-dependent charges and closure widths on the parsed batch. -/
structure TableFacts (tbl : FlatIxvmTables) (B : BatchProof) : Prop where
  rows : ∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ batchRowsOk ws B.headers 0 = 1
  widths : (assertClosureWidthsLoop B.messages (fixedRomWidths tbl) 0).fst ≠ 0
  count : (assertClosureWidthsLoop B.messages (fixedRomWidths tbl) 0).snd ≤
    shardHeaderListLen B.headers * natListLen (fixedRomWidths tbl)

/-- Recover the pinned weak verifier on the canonical encoding. The
bound on each list is derived, without invoking the generic child mirror. -/
theorem pinned {tbl : FlatIxvmTables} (key : checkKey kb = true)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (r : ReadFacts cb B) (steps : Calculations kb B)
    (table : tableFor kb = some tbl) (charges : TableFacts tbl B)
    (klen : kb.size < 2 ^ 40) (plen : (encoded B).size < 2 ^ 40) :
    verifyBatchBytesPinnedWeak kb cb (encoded B) = true := by
  apply pinnedWeak_of_accepts key
  simp only [accepts, table]
  refine checkEntry_iff.mpr ⟨run key hk r steps klen plen, ?_⟩
  have eq : proof (encoded B) = B := by
    unfold proof
    rw [(canonical key hk r steps).2]
  rw [eq]
  exact ⟨charges.rows, charges.widths, charges.count⟩

/-- info: 'Refine.Aggr.FixedBatch.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical

/-- info: 'Refine.Aggr.FixedBatch.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run

/-- info: 'Refine.Aggr.FixedBatch.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned

end Refine.Aggr.FixedBatch

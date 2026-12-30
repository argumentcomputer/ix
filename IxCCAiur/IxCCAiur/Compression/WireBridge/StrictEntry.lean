import IxCCAiur.Compression.WireBridge.MirrorFixture
import IxCCAiur.Compression.WireBridge.RowBudget
import IxCCAiur.Compression.WireBridge.ClosurePairs
import IxCCAiur.Compression.WireBridge.ComposePolicy
import IxCCAiur.Compression.WireBridge.ClaimsBound

/-! # A strict root entry whose acceptance needs only the key check (`WireBridge.StrictEntry`)

The mirror's root verifier `verifyRootBytesWithFloor 1` (and the deployed Aiur verifier it
mirrors) accepts batches that CertiFRI's `Pinned.verifyBatchBytesPinned` rejects;
`verifyBatchBytesPinned_of_mirrorRunnable` closes the gap with the runnable checks
`MirrorRunnableFull`. This module removes one of them from the hypotheses and packages the rest
as an executable entry point.

**CertiFRI's claims bound from at most one claim.** `preambleClaimsOk` (CertiFRI's
`Admissible.preambleCoveredOk` at the Aiur size bounds) asks for at most `2^16` shards, at most one
claim per shard of at most `max 3 (maxLookupLen k)` words, at most `2 · 2^16` messages, and
messages of at most that many words. The mirror enforces the shard and message parts
(`verifyBatchWithFloor`'s shard count, `assertClosurePairs`), and its claims are exactly the
claims bytes (`assertSameClaims`). So when the claims bytes hold no claim, or one claim no longer
than the key's longest lookup message, every header carries at most one claim, of at most that
length (`preambleClaimsOk_of_claimsAtMostOne`). The two-claims preamble of
`preambleCoveredOk_two_claims` then cannot occur: its claims bytes would hold two claims. The
deployed consumers pin a single claim (`aggr_only_claim` in the aggregator; one serialized claim
under the root statement). `claimsAtMostOneOk` is the condition on the mirror's own decoded
objects.

**The strict entry.** `verifyRootBytesStrict` is the mirror's root verifier, `claimsAtMostOneOk`,
and the remaining runnable checks `restRunnableB` (`MirrorFixture.fullAtB` without its claims
bound). `verifyBatchBytesPinned_of_strict`: if it accepts, `decodeKey kb = some k` and
`Pinned.keyOk k`, then `Pinned.verifyBatchBytesPinned kb cb pb = true`. The key hypotheses are
checks on the pinned key, made once per key.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## At most one claim -/

/-- The claims hold no claim, or one claim of at most `messageLenMax sys.circuits 3` words: the
longest message of the key's lookups, and at least `3`. -/
def claimsAtMostOneOk (sys : SysKey) (claims : U64ListList) : Nat :=
  match claims with
  | .nil => 1
  | .cons c .nil => if u64ListLen c ≤ messageLenMax sys.circuits 3 then 1 else 0
  | _ => 0

theorem claimsAtMostOneOk_spec {sys : SysKey} {claims : U64ListList}
    (h : claimsAtMostOneOk sys claims = 1) :
    claims = .nil ∨ ∃ c, claims = .cons c .nil ∧ u64ListLen c ≤ messageLenMax sys.circuits 3 := by
  unfold claimsAtMostOneOk at h
  split at h
  · exact Or.inl rfl
  · rename_i c
    split at h
    · exact Or.inr ⟨c, rfl, by assumption⟩
    · exact absurd h (by decide)
  · exact absurd h (by decide)

/-! ## Lists -/

theorem u64ListRel_length : ∀ {x : U64List} {a : List Goldilocks},
    U64ListRel x a → (u64ListToList x).length = a.length
  | .nil, [], _ => rfl
  | .nil, _ :: _, h => absurd h id
  | .cons _ _, [], h => absurd h id
  | .cons _ _, _ :: _, h => by
    simp only [u64ListToList, List.length_cons, u64ListRel_length h.2]

theorem claimsRel_single {c : U64List} {A : List (Array Goldilocks)}
    (h : ClaimsRel (.cons c .nil) A) : ∃ a, A = [a] ∧ a.size = (u64ListToList c).length := by
  match A, h with
  | [a], ⟨h1, _⟩ => exact ⟨a, rfl, by rw [u64ListRel_length h1, Array.length_toList]⟩
  | [], h => exact absurd h id
  | _ :: _ :: _, ⟨_, h⟩ => exact absurd h id

theorem wordsRel_size {l : U64List} {a : Array Goldilocks} (h : WordsRel l a) :
    a.size = (u64ListToList l).length := by
  rw [← Array.length_toList]
  exact h.length_eq.symm

theorem sublist_flatMap_of_mem {α β : Type} (f : α → List β) :
    ∀ {H : List α} {x : α}, x ∈ H → (f x).Sublist (H.flatMap f)
  | y :: H, x, hx => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap_of_mem f hx).trans (List.sublist_append_right _ _)

/-- Every header of a list whose claims concatenate to at most one claim, of at most `len`
elements, carries at most one claim, of at most `len` elements. -/
theorem headers_of_flatMap_le {H : List (Stark.ShardHeader Goldilocks Digest)} {len : Nat}
    (h1 : (H.flatMap fun h => h.claims.toList).length ≤ 1)
    (hl : ∀ c ∈ H.flatMap (fun h => h.claims.toList), c.size ≤ len) :
    ∀ x ∈ H, x.claims.size ≤ 1 ∧ ∀ c ∈ x.claims.toList, c.size ≤ len := by
  intro x hx
  have hsub := sublist_flatMap_of_mem (fun h : Stark.ShardHeader Goldilocks Digest =>
    h.claims.toList) hx
  refine ⟨?_, fun c hc => hl c (hsub.subset hc)⟩
  have := hsub.length_le
  simp only [Array.length_toList] at this
  omega

/-- The CertiFRI claims related to claims passing `claimsAtMostOneOk` are at most one, of at most
`messageLenMax sys.circuits 3` elements. -/
theorem claimsRel_le {sys : SysKey} {cl : U64ListList} {A : List (Array Goldilocks)}
    (hone : claimsAtMostOneOk sys cl = 1) (h : ClaimsRel cl A) :
    A.length ≤ 1 ∧ ∀ a ∈ A, a.size ≤ messageLenMax sys.circuits 3 := by
  rcases claimsAtMostOneOk_spec hone with rfl | ⟨c, rfl, hc⟩
  · match A, h with
    | [], _ => exact ⟨by simp, by simp⟩
  · obtain ⟨a, rfl, ha⟩ := claimsRel_single h
    refine ⟨by simp, fun x hx => ?_⟩
    rw [List.mem_singleton.mp hx, ha, ← u64ListLen_eq]
    exact hc

/-! ## The bounds of the Aiur profile -/

theorem aiurProfile_bounds (k : Key) :
    (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds.shards = Ix.Cert.MultiStark.MAX_BATCH_SHARDS ∧
      (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds.claims = 1 ∧
      (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds.messages =
        2 * Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS ∧
      (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds.len =
        max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen k) := by
  simp only [Ix.Cert.MultiStark.Pinned.aiurProfile, Ix.Cert.MultiStark.Pinned.aiurBounds]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The mirror's longest message from `3` is `max 3 (maxLookupLen k)` for a related key. -/
theorem messageLenMax_eq_maxLookupLen {m : SysKey} {k : Key} (hrel : SysKeyRel m k) :
    messageLenMax m.circuits 3 = max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen k) := by
  rw [messageLenMax_eq m.circuits k.circuits.toList 3 hrel.2.1, lookupsFold_eq]
  simp only [Ix.Cert.MultiStark.Pinned.maxLookupLen]
  rw [← Array.foldl_toList, lookupsFold_eq]
  omega

/-! ## The claims bound -/

/-- **CertiFRI's claims bound from at most one claim.** If the mirror's root verifier accepts
`kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key passing `Pinned.keyOk`, and the claims bytes hold
no claim or one claim no longer than the key's longest lookup message (`claimsAtMostOneOk`),
then CertiFRI's decoded preamble passes `preambleClaimsOk`. -/
theorem preambleClaimsOk_of_claimsAtMostOne
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    {a : PinnedBatch} (ha : decodeBatchPinned pb = some a) :
    preambleClaimsOk k a.batch.preamble = true := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb hsame
  obtain ⟨-, hn65, -⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨hpairs, -⟩ := verifyBatch_messageChecks hvb
  rw [verifyBatchWithFloor_claims hvb] at hsame
  have heq := (assertSameClaims_eq_one_iff _ _).mp hsame
  have hflat := claimsRel_batchClaims _ _ hrelB.1.1
  rw [heq] at hflat
  obtain ⟨hA1, hAl⟩ := claimsRel_le hone hflat
  rw [messageLenMax_eq_maxLookupLen hrel] at hAl
  obtain ⟨hbS, hbC, hbM, hbL⟩ := aiurProfile_bounds k
  have hmlen := assertClosurePairs_len _ _ _ 0 (by decide) hpairs
  have hargs := assertClosurePairs_args _ _ _ _ hpairs
  simp only [preambleClaimsOk, Stark.Admissible.preambleCoveredOk, hbS, hbC, hbM, hbL,
    Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [← Array.length_toList, ← hrelB.1.1.length_eq, ← shardHeaderListLen_eq]
    simpa [Ix.Cert.MultiStark.MAX_BATCH_SHARDS] using hn65
  · intro i hi
    have hx := headers_of_flatMap_le hA1 hAl _ (Array.getElem_mem_toList hi)
    exact ⟨hx.1, fun j hj => hx.2 _ (Array.getElem_mem_toList hj)⟩
  · rw [← Array.length_toList, ← hrelB.1.2.1.length_eq]
    simp only [Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS]
    omega
  · intro i hi
    obtain ⟨m, hm, hmrel⟩ := lrel_mem hrelB.1.2.1 (Array.getElem_mem_toList hi)
    obtain ⟨x, y, z, hxyz⟩ := hargs m hm
    rw [wordsRel_size hmrel.1, hxyz]
    simp [u64ListToList]

/-! ## The strict entry -/

open MirrorFixture in
/-- The runnable checks of `MirrorFixture.fullAtB` other than the claims bound: the two
challenger buffers of the preamble, equal shard counts, and `shardB` at every shard. -/
def restAtBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) : Bool :=
  decide ((challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    && decide ((challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    && (shardProofListToList mb.proofs).length == a.batch.proofs.size
    && (List.range (shardProofListToList mb.proofs).length).all fun i =>
      match (shardProofListToList mb.proofs)[i]?, a.batch.proofs[i]? with
      | some p, some P => shardBQ qlog k m S mb a i p P
      | _, _ => false

/-- `restAtBQ` with the shipped shape check. -/
abbrev restAtB := restAtBQ Stark.quotientLog

theorem fullAtB_eq (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) :
    MirrorFixture.fullAtBQ qlog k m S mb a =
      (preambleClaimsOk k a.batch.preamble && restAtBQ qlog k m S mb a) := by
  simp only [MirrorFixture.fullAtBQ, restAtBQ, Bool.and_assoc]
  rfl

/-- `restAtB` on the decoded bytes, false when the batch or the system does not decode. -/
def restRunnableBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (kb pb : ByteArray)
    (k : Key) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S =>
    restAtBQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a
  | _, _ => false

/-- **The strict root entry**: the mirror's root verifier, at most one claim, no longer than the
key's longest lookup message (`claimsAtMostOneOk`), and the remaining runnable checks
(`restRunnableB`) under CertiFRI's decoding of the key. -/
def verifyRootBytesStrictQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (kb cb pb : ByteArray) : Bool :=
  verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) == 1
    && claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val == 1
    && match decodeKey kb with
      | some k => restRunnableBQ qlog kb pb k
      | none => false

/-- `restRunnableBQ` with the shipped shape check. -/
abbrev restRunnableB := restRunnableBQ Stark.quotientLog

/-- `verifyRootBytesStrictQ` with the shipped shape check. -/
abbrev verifyRootBytesStrict := verifyRootBytesStrictQ Stark.quotientLog

/-- **The strict entry gives CertiFRI's pinned verifier, under the key check alone.** If
`verifyRootBytesStrict` accepts `kb`, `cb`, `pb`, `decodeKey kb = some k` and `Pinned.keyOk k`,
then `Pinned.verifyBatchBytesPinned kb cb pb` accepts. -/
theorem verifyBatchBytesPinnedQ_of_strict {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictQ qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb =
      true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  simp only [verifyRootBytesStrictQ, hk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hacc, hone⟩, hrest⟩ := h
  refine verifyBatchBytesPinnedQ_of_mirrorRunnable hacc hk hkey hunseg hwt
    (MirrorFixture.mirrorRunnableFull_of_b ?_)
  unfold MirrorFixture.mirrorRunnableFullBQ
  unfold restRunnableBQ at hrest
  cases ha : decodeBatchPinned pb with
  | none => simp [ha] at hrest
  | some a =>
    cases hS : k.toPinnedSystem with
    | none => simp [ha, hS] at hrest
    | some S =>
      simp only [ha, hS] at hrest ⊢
      rw [fullAtB_eq, preambleClaimsOk_of_claimsAtMostOne hacc hk hkey hone ha, hrest]
      rfl

/-- `verifyBatchBytesPinnedQ_of_strict` with the shipped shape check. -/
theorem verifyBatchBytesPinned_of_strict
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrict r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true := by
  rw [Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_eq_q]
  exact verifyBatchBytesPinnedQ_of_strict (qlog := Stark.quotientLog) h hk hkey hunseg hwt

end WireBridge

namespace WireBridge.MirrorFixture

open StarkWire CompressWrapPure

/-! ## Non-vacuity

On the three honest batches of `MirrorFixture` the strict entry accepts at zero reserved words and
the statement digest of the key and claims bytes (`grouped_prep` and `prep_first` carry one claim,
`memseg_two_shard` none), and it rejects the batch with a changed claimed value. -/

/-- The strict entry at zero reserved words and the statement digest of the key and claims
bytes. -/
def strictAccepts (f : Fixture) : Bool :=
  let st := computeStatementDigest (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList)
  verifyRootBytesStrict 0 0 0 0 0 0 0 0 st.w0 st.w1 st.w2 st.w3 st.w4 st.w5 st.w6 st.w7
    f.key f.claims f.proof

#guard fixtures.map (fun f => u64ListListLen (readClaims (ofBytes f.claims.data.toList)).val)
  == [1, 0, 1]

#guard fixtures.all strictAccepts

#guard fixtures.all fun f => !strictAccepts (changedPin f)

end WireBridge.MirrorFixture

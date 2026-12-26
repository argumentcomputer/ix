import IxCCAiur.Compression.WireBridge.StrictDerived
import IxCCAiur.Compression.WireBridge.TranscriptBuffers
import IxCCAiur.Compression.WireBridge.ChildWeak
import IxCCAiur.Compression.WireBridge.RecursionEntry
import IxCCAiur.Compression.VerifierEntries

/-! # Deriving `restDerivedBQ` and CertiFRI's weak pinned verifier from `VerifierEntries.verifyRecursive`

This module discharges every conjunct of `WireBridge.restDerivedBQ (fun _ => 0)` from mirror
acceptance, the 40-bit stream guards of `VerifierEntries.streamsFit`, and key pinning
(`decodeKey`, `Pinned.keyOk`, `FixedTables.programKeyBoundsOk`):

1. **Decoded word bytes** (`witnessBytesOk`, `openedBytesOk`): `StarkWire.readU64LE` constructs
   every byte via `u64BytesOfU32`, so every byte is `< 256`.
2. **Key parameters** (`Pinned.keyOk`, `Key.toPinnedSystem`): `stage1Pinning = true`,
   `capHeight = 0`, `logFinalPolyLen = 0`, `maxLogArity = 1`, `1 ≤ logBlowup ≤ 4`,
   `0 < numQueries`, and `S.maxLogDegree = 32 - S.fri.logBlowup`.
3. **Out-of-domain checks** (`oodLoop`): yields `Stark.shapeOkWeak`, `Stark.zetaOk`, and the
   exact row widths of every active circuit's opened stage-1, stage-2, quotient, and fixed values.
4. **Mirror PCS shape** (`shardMirrorShapeOk`): `inputWidthsOk` from `queryLoop`'s lockstep
   width checks against the `oodLoop`-pinned opened values, `finalPolyConstOk` from
   `logFinalPolyLen = 0`, `foldScheduleOk` from `maxLogArity = 1` with `verifyCommitMulti` and
   `verifyQueryMulti`/`reconEvals2`, and `treeDepthOk` from `heightsFit` together with the top
   bucket `b0.height = logGmax` of an accepted query.
5. **Pinning point** (`Stark.pinningPointOk`): from `pinnedOpenings` via `pinningPointOk_bridge`.
6. **Challenger buffers** (`TranscriptBuffers`): `firstSize`, `pinnedSize`, `shardSize`, and
   `pcsBufferOk` from `VerifierEntries.streamsFit` and `tensorCap_of_bounds`.

Together with `WireBridge.verifyBatchBytesPinnedWeak_of_strictDerived`, this closes the bridge
from `VerifierEntries.verifyRecursive = 1` (with the consumer's single-claim bound) to
`Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak = true`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStarkRefinement (packDigest8V05)

/-! ## Section 1: Decoded word bytes (`witnessBytesOk`, `openedBytesOk`) -/

private theorem wordBytesOk_readU64LE (s : ByteList) : wordBytesOk (readU64LE s).val = true := by
  unfold wordBytesOk
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [readU64LE, u64Zero]
  all_goals first
    | rfl
    | (split_ifs with h
       · simp only [beq_iff_eq, div256_sum8_eq_zero_iff] at h
         simp_all
       · rfl)

private theorem u64VecN_wordBytesOk : ∀ (n : Nat) (s : ByteList),
    (readU64VecN s n).ok ≠ 0 →
    ∀ w ∈ u64ListToList (readU64VecN s n).val, wordBytesOk w = true
  | 0, _, _, _, h => by simp [readU64VecN, u64ListToList] at h
  | n + 1, s, hok, w, hw => by
    unfold readU64VecN at hok hw
    dsimp only at hok hw
    by_cases h0 : (readU64LE s).ok = 0
    · simp [h0] at hok
    · have h0' : ((readU64LE s).ok == 0) = false := by simpa [beq_iff_eq] using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok hw
      simp only [u64ListToList, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact wordBytesOk_readU64LE s
      · exact u64VecN_wordBytesOk n (readU64LE s).rest hok w hw

private theorem u64Vec_wordBytesOk (s : ByteList) (hok : (readU64Vec s).ok ≠ 0) :
    ∀ w ∈ u64ListToList (readU64Vec s).val, wordBytesOk w = true := by
  unfold readU64Vec at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : (readCount s).ok = 0
  · simp [h0] at hok
  · have h0' : ((readCount s).ok == 0) = false := by simpa [beq_iff_eq] using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact u64VecN_wordBytesOk _ _ hok

private theorem u64VecVecN_wordBytesOk : ∀ (n : Nat) (s : ByteList),
    (readU64VecVecN s n).ok ≠ 0 →
    ∀ r ∈ u64ListListToList (readU64VecVecN s n).val,
      ∀ w ∈ u64ListToList r, wordBytesOk w = true
  | 0, _, _, _, hr, _, _ => by simp [readU64VecVecN, u64ListListToList] at hr
  | n + 1, s, hok, r, hr, w, hw => by
    unfold readU64VecVecN at hok hr
    dsimp only at hok hr
    by_cases h0 : (readU64Vec s).ok = 0
    · simp [h0] at hok
    · have h0' : ((readU64Vec s).ok == 0) = false := by simpa [beq_iff_eq] using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok hr
      simp only [u64ListListToList, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact u64Vec_wordBytesOk s h0 w hw
      · exact u64VecVecN_wordBytesOk n (readU64Vec s).rest hok r hr w hw

private theorem u64VecVec_wordBytesOk (s : ByteList) (hok : (readU64VecVec s).ok ≠ 0) :
    ∀ r ∈ u64ListListToList (readU64VecVec s).val,
      ∀ w ∈ u64ListToList r, wordBytesOk w = true := by
  unfold readU64VecVec at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : (readCount s).ok = 0
  · simp [h0] at hok
  · have h0' : ((readCount s).ok == 0) = false := by simpa [beq_iff_eq] using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact u64VecVecN_wordBytesOk _ _ hok

private theorem u64VecVecVecN_wordBytesOk : ∀ (n : Nat) (s : ByteList),
    (readU64VecVecVecN s n).ok ≠ 0 →
    ∀ q ∈ u64List3ToList (readU64VecVecVecN s n).val,
      ∀ r ∈ u64ListListToList q, ∀ w ∈ u64ListToList r, wordBytesOk w = true
  | 0, _, _, _, hq, _, _, _, _ => by simp [readU64VecVecVecN, u64List3ToList] at hq
  | n + 1, s, hok, q, hq, r, hr, w, hw => by
    unfold readU64VecVecVecN at hok hq
    dsimp only at hok hq
    by_cases h0 : (readU64VecVec s).ok = 0
    · simp [h0] at hok
    · have h0' : ((readU64VecVec s).ok == 0) = false := by simpa [beq_iff_eq] using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok hq
      simp only [u64List3ToList, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact u64VecVec_wordBytesOk s h0 r hr w hw
      · exact u64VecVecVecN_wordBytesOk n (readU64VecVec s).rest hok q hq r hr w hw

private theorem u64VecVecVec_wordBytesOk (s : ByteList) (hok : (readU64VecVecVec s).ok ≠ 0) :
    ∀ q ∈ u64List3ToList (readU64VecVecVec s).val,
      ∀ r ∈ u64ListListToList q, ∀ w ∈ u64ListToList r, wordBytesOk w = true := by
  unfold readU64VecVecVec at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : (readCount s).ok = 0
  · simp [h0] at hok
  · have h0' : ((readCount s).ok == 0) = false := by simpa [beq_iff_eq] using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact u64VecVecVecN_wordBytesOk _ _ hok

private theorem batchOpening_wordBytesOk (s : ByteList) (hok : (readBatchOpening s).ok ≠ 0) :
    ∀ q ∈ u64List3ToList (readBatchOpening s).val.openedValues,
      ∀ r ∈ u64ListListToList q, ∀ w ∈ u64ListToList r, wordBytesOk w = true := by
  unfold readBatchOpening at hok ⊢
  dsimp only at hok ⊢
  generalize hr0 : readU64VecVecVec s = r0 at hok ⊢
  by_cases h0 : r0.ok = 0
  · simp [h0] at hok
  · have h0' : (r0.ok == 0) = false := by simpa [beq_iff_eq] using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok ⊢
    generalize hr1 : readDigestVec r0.rest = r1 at hok ⊢
    by_cases h1 : r1.ok = 0
    · simp [h1] at hok
    · have h1' : (r1.ok == 0) = false := by simpa [beq_iff_eq] using h1
      simp only [h1', Bool.false_eq_true, ↓reduceIte]
      subst hr0
      exact u64VecVecVec_wordBytesOk s h0

private theorem batchOpeningVecN_wordBytesOk : ∀ (n : Nat) (s : ByteList),
    (readBatchOpeningVecN s n).ok ≠ 0 →
    ∀ o ∈ batchOpeningListToList (readBatchOpeningVecN s n).val,
      ∀ q ∈ u64List3ToList o.openedValues,
        ∀ r ∈ u64ListListToList q, ∀ w ∈ u64ListToList r, wordBytesOk w = true
  | 0, _, _, _, ho, _, _, _, _, _, _ => by simp [readBatchOpeningVecN, batchOpeningListToList] at ho
  | n + 1, s, hok, o, ho, q, hq, r, hr, w, hw => by
    unfold readBatchOpeningVecN at hok ho
    dsimp only at hok ho
    by_cases h0 : (readBatchOpening s).ok = 0
    · simp [h0] at hok
    · have h0' : ((readBatchOpening s).ok == 0) = false := by simpa [beq_iff_eq] using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok ho
      simp only [batchOpeningListToList, List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact batchOpening_wordBytesOk s h0 q hq r hr w hw
      · exact batchOpeningVecN_wordBytesOk n (readBatchOpening s).rest hok o ho q hq r hr w hw

private theorem batchOpeningVec_wordBytesOk (s : ByteList) (hok : (readBatchOpeningVec s).ok ≠ 0) :
    ∀ o ∈ batchOpeningListToList (readBatchOpeningVec s).val,
      ∀ q ∈ u64List3ToList o.openedValues,
        ∀ r ∈ u64ListListToList q, ∀ w ∈ u64ListToList r, wordBytesOk w = true := by
  unfold readBatchOpeningVec at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : (readCount s).ok = 0
  · simp [h0] at hok
  · have h0' : ((readCount s).ok == 0) = false := by simpa [beq_iff_eq] using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact batchOpeningVecN_wordBytesOk _ _ hok

private theorem friProof_bytesOk (s : ByteList) (hok : (readFriProof s).ok ≠ 0) :
    witnessBytesOk (readFriProof s).val = true ∧ openedBytesOk (readFriProof s).val = true := by
  unfold readFriProof at hok ⊢
  dsimp only at hok ⊢
  generalize hr0 : readMerkleCapVec s = r0 at hok ⊢
  by_cases h0 : r0.ok = 0; · simp [h0] at hok
  simp only [show (r0.ok == 0) = false by simpa [beq_iff_eq] using h0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hr1 : readU64Vec r0.rest = r1 at hok ⊢
  by_cases h1 : r1.ok = 0; · simp [h1] at hok
  simp only [show (r1.ok == 0) = false by simpa [beq_iff_eq] using h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hr2 : readBatchOpeningVec r1.rest = r2 at hok ⊢
  by_cases h2 : r2.ok = 0; · simp [h2] at hok
  simp only [show (r2.ok == 0) = false by simpa [beq_iff_eq] using h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hr3 : readCommitPhaseStepVec r2.rest = r3 at hok ⊢
  by_cases h3 : r3.ok = 0; · simp [h3] at hok
  simp only [show (r3.ok == 0) = false by simpa [beq_iff_eq] using h3, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hr4 : readExtVec r3.rest = r4 at hok ⊢
  by_cases h4 : r4.ok = 0; · simp [h4] at hok
  simp only [show (r4.ok == 0) = false by simpa [beq_iff_eq] using h4, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hr5 : readU64LE r4.rest = r5 at hok ⊢
  by_cases h5 : r5.ok = 0; · simp [h5] at hok
  simp only [show (r5.ok == 0) = false by simpa [beq_iff_eq] using h5, Bool.false_eq_true, ↓reduceIte]
  subst hr1 hr2 hr5
  refine ⟨?_, ?_⟩
  · simp only [witnessBytesOk, Bool.and_eq_true, List.all_eq_true]
    exact ⟨u64Vec_wordBytesOk _ h1, wordBytesOk_readU64LE _⟩
  · simp only [openedBytesOk, List.all_eq_true]
    exact batchOpeningVec_wordBytesOk _ h2

private theorem shardProof_bytesOk (s : ByteList) (hok : (readShardProof s).ok ≠ 0) :
    witnessBytesOk (readShardProof s).val.openingProof = true ∧
      openedBytesOk (readShardProof s).val.openingProof = true := by
  unfold readShardProof at hok ⊢
  dsimp only at hok ⊢
  generalize hra : readU8Vec s = ra at hok ⊢
  by_cases ha : ra.ok = 0; · simp [ha] at hok
  simp only [show (ra.ok == 0) = false by simpa [beq_iff_eq] using ha, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hrc : readCommitments ra.rest = rc at hok ⊢
  by_cases hc : rc.ok = 0; · simp [hc] at hok
  simp only [show (rc.ok == 0) = false by simpa [beq_iff_eq] using hc, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hre : readExtVec rc.rest = re at hok ⊢
  by_cases he : re.ok = 0; · simp [he] at hok
  simp only [show (re.ok == 0) = false by simpa [beq_iff_eq] using he, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hrd : readU8Vec re.rest = rd at hok ⊢
  by_cases hd : rd.ok = 0; · simp [hd] at hok
  simp only [show (rd.ok == 0) = false by simpa [beq_iff_eq] using hd, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hrf : readFriProof rd.rest = rf at hok ⊢
  by_cases hf : rf.ok = 0; · simp [hf] at hok
  simp only [show (rf.ok == 0) = false by simpa [beq_iff_eq] using hf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hrq : readOpenedRound rf.rest = rq at hok ⊢
  by_cases hq : rq.ok = 0; · simp [hq] at hok
  simp only [show (rq.ok == 0) = false by simpa [beq_iff_eq] using hq, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hrp : readPreprocessedOpt rq.rest = rp at hok ⊢
  by_cases hp : rp.ok = 0; · simp [hp] at hok
  simp only [show (rp.ok == 0) = false by simpa [beq_iff_eq] using hp, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hrs1 : readOpenedRound rp.rest = rs1 at hok ⊢
  by_cases hs1 : rs1.ok = 0; · simp [hs1] at hok
  simp only [show (rs1.ok == 0) = false by simpa [beq_iff_eq] using hs1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hrs2 : readOpenedRound rs1.rest = rs2 at hok ⊢
  by_cases hs2 : rs2.ok = 0; · simp [hs2] at hok
  simp only [show (rs2.ok == 0) = false by simpa [beq_iff_eq] using hs2, Bool.false_eq_true, ↓reduceIte]
  subst hrf
  exact friProof_bytesOk _ hf

private theorem shardProofVecN_bytesOk : ∀ (n : Nat) (s : ByteList),
    (readShardProofVecN s n).ok ≠ 0 →
    ∀ p ∈ shardProofListToList (readShardProofVecN s n).val,
      witnessBytesOk p.openingProof = true ∧ openedBytesOk p.openingProof = true
  | 0, _, _, _, hp => by simp [readShardProofVecN, shardProofListToList] at hp
  | n + 1, s, hok, p, hp => by
    unfold readShardProofVecN at hok hp
    dsimp only at hok hp
    by_cases h0 : (readShardProof s).ok = 0
    · simp [h0] at hok
    · have h0' : ((readShardProof s).ok == 0) = false := by simpa [beq_iff_eq] using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok hp
      simp only [shardProofListToList, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact shardProof_bytesOk s h0
      · exact shardProofVecN_bytesOk n (readShardProof s).rest hok p hp

private theorem shardProofVec_bytesOk (s : ByteList) (hok : (readShardProofVec s).ok ≠ 0) :
    ∀ p ∈ shardProofListToList (readShardProofVec s).val,
      witnessBytesOk p.openingProof = true ∧ openedBytesOk p.openingProof = true := by
  unfold readShardProofVec at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : (readCount s).ok = 0
  · simp [h0] at hok
  · have h0' : ((readCount s).ok == 0) = false := by simpa [beq_iff_eq] using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at hok ⊢
    exact shardProofVecN_bytesOk _ _ hok

/-- Every shard proof decoded by `readBatchProof` has canonical byte-bounded grinding witnesses
and opened input words. -/
theorem readBatchProof_bytesOk {pin : Nat} {s : ByteList} (hok : (readBatchProof pin s).ok = 1) :
    ∀ p ∈ shardProofListToList (readBatchProof pin s).val.proofs,
      witnessBytesOk p.openingProof = true ∧ openedBytesOk p.openingProof = true := by
  unfold readBatchProof at hok ⊢
  dsimp only at hok ⊢
  generalize hr0 : readShardHeaderVec s = r0 at hok ⊢
  by_cases h0 : r0.ok = 0; · simp [h0] at hok
  simp only [show (r0.ok == 0) = false by simpa [beq_iff_eq] using h0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hr1 : readBatchMessageVec r0.rest = r1 at hok ⊢
  by_cases h1 : r1.ok = 0; · simp [h1] at hok
  simp only [show (r1.ok == 0) = false by simpa [beq_iff_eq] using h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hr2 : readShardProofVec r1.rest = r2 at hok ⊢
  by_cases h2 : r2.ok = 0; · simp [h2] at hok
  simp only [show (r2.ok == 0) = false by simpa [beq_iff_eq] using h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  generalize hr3 : readPinnedValues pin r2.rest = r3 at hok ⊢
  by_cases h3 : r3.ok = 0; · simp [h3] at hok
  simp only [show (r3.ok == 0) = false by simpa [beq_iff_eq] using h3, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  cases hrest : r3.rest with
  | cons _ _ => simp [hrest] at hok
  | nil =>
    subst hr2
    exact shardProofVec_bytesOk _ h2

/-! ## Section 2: Key parameters from `Pinned.keyOk` and `Key.toPinnedSystem` -/

theorem keyOk_params {k : Key} (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    k.params.stage1Pinning = true ∧ k.params.capHeight = 0 ∧
      k.params.logFinalPolyLen = 0 ∧ k.params.maxLogArity = 1 ∧
      1 ≤ k.params.logBlowup ∧ k.params.logBlowup ≤ 4 ∧ 0 < k.params.numQueries := by
  unfold Ix.Cert.MultiStark.Pinned.keyOk Ix.Cert.MultiStark.Pinned.keyFloorOk
    Aiur.meetsSecurityFloor at hkey
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkey
  obtain ⟨⟨⟨⟨hpin, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, hfp⟩, hma⟩, hlb1⟩, hlb4⟩, hnq⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩⟩, -⟩, -⟩, -⟩ := hkey
  exact ⟨hpin, hcap, hfp, hma, hlb1, hlb4, hnq⟩

theorem toPinnedSystem_maxLogDegree {k : Key} {S : System Goldilocks Digest}
    (hS : k.toPinnedSystem = some S) :
    S.maxLogDegree = 32 - S.fri.logBlowup := by
  unfold Key.toPinnedSystem Key.buildSystem at hS
  split at hS
  · split at hS
    · cases hS
    · obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp hS
      rfl
  · cases hS

theorem toPinnedSystem_prepCommit_isNone {k : Key} {S : System Goldilocks Digest}
    (hS : k.toPinnedSystem = some S) :
    S.preprocessedCommit.isNone = k.preprocessedCommit.isNone := by
  unfold Key.toPinnedSystem Key.buildSystem at hS
  split at hS
  · split at hS
    · cases hS
    · obtain ⟨commit, hc, rfl⟩ := Option.map_eq_some_iff.mp hS
      cases hkp : k.preprocessedCommit with
      | none =>
        simp only [hkp, Option.some.injEq] at hc
        subst hc; rfl
      | some cap =>
        simp only [hkp] at hc
        split at hc
        · cases hc; rfl
        · cases hc
  · cases hS

/-! ## Section 3: Out-of-domain checks (`zetaOk`, `shapeOkWeak`, opened row widths) -/

private theorem ite_one_nat {c : Prop} [Decidable c] {t : Nat} (h : (if c then 0 else t) = 1) :
    ¬ c ∧ t = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_shard_ok' {c : Prop} [Decidable c] {t : VerifyShardOut}
    (h : (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1) :
    ¬ c ∧ t.ok = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem glPow2_eq_pow : ∀ k : Nat, k < 32 → glPow2 k = 2 ^ k := by
  decide

private theorem oodLoop_step {circ : StarkWire.SysCircuit} {rest : SysCircuitList}
    {pis : OptIdxList} {lds : NatList} {accs : ExtGlList} {s1 s2 : OpenedRound}
    {prepOpt : PreprocessedOpt} {q : OpenedRound} {accp lch fch alpha zeta : ExtGl}
    (h : oodLoop (.cons circ rest) pis lds accs s1 s2 prepOpt q accp lch fch alpha zeta = 1) :
    ∃ (pi : OptIdx) (piRest : OptIdxList) (ld : Nat) (ldRest : NatList) (naccp : ExtGl)
      (accRest : ExtGlList) (main mainNext : ExtGlList) (s1Rest : OpenedRound)
      (s2row s2next : ExtGlList) (s2Rest : OpenedRound) (qrow : ExtGlList) (qRest : OpenedRound),
      pis = .cons pi piRest ∧ lds = .cons ld ldRest ∧ accs = .cons naccp accRest ∧
      s1 = .cons (.cons main (.cons mainNext .nil)) s1Rest ∧
      s2 = .cons (.cons s2row (.cons s2next .nil)) s2Rest ∧
      q = .cons (.cons qrow .nil) qRest ∧
      ld < 32 ∧ (oodPrepRows prepOpt pi).ok ≠ 0 ∧
      extGlListLen main = circ.mainWidth ∧ extGlListLen mainNext = circ.mainWidth ∧
      extGlListLen s2row = circ.stage2Width ∧ extGlListLen s2next = circ.stage2Width ∧
      extGlListLen (oodPrepRows prepOpt pi).prep = circ.prepWidth ∧
      extGlListLen (oodPrepRows prepOpt pi).prepNext = circ.prepWidth ∧
      extIsZero (extSub (extExpPow2 zeta ld) extOne) ≠ 1 ∧
      (circ.prepHeight = 0 ∨ 2 ^ ld = circ.prepHeight) ∧
      extGlListLen qrow = quotientDegreeOf circ.maxDegree + quotientDegreeOf circ.maxDegree +
        quotientDegreeOf circ.maxDegree ∧
      oodLoop rest piRest ldRest accRest s1Rest s2Rest (oodPrepRows prepOpt pi).nextOpt qRest
        naccp lch fch alpha zeta = 1 := by
  unfold oodLoop at h
  dsimp only at h
  split at h
  · rename_i pi piRest ld ldRest naccp accRest main mainNext s1Rest s2row s2next s2Rest qrow qRest
    obtain ⟨h32, h⟩ := ite_one_nat h
    obtain ⟨hpr, h⟩ := ite_one_nat h
    obtain ⟨hm, h⟩ := ite_one_nat h
    obtain ⟨hs2, h⟩ := ite_one_nat h
    obtain ⟨hpw, h⟩ := ite_one_nat h
    obtain ⟨hvan, h⟩ := ite_one_nat h
    obtain ⟨hph, h⟩ := ite_one_nat h
    obtain ⟨hql, h⟩ := ite_one_nat h
    obtain ⟨-, h⟩ := ite_one_nat h
    have hlt : ld < 32 := by omega
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hm hs2 hpw
    simp only [beq_iff_eq] at hpr hvan
    simp only [Bool.and_eq_true, bne_iff_ne, not_and, Decidable.not_not] at hph
    have hph' : circ.prepHeight = 0 ∨ 2 ^ ld = circ.prepHeight := by
      by_cases hz : circ.prepHeight = 0
      · exact Or.inl hz
      · right
        rw [← glPow2_eq_pow ld hlt]
        exact hph hz
    exact ⟨pi, piRest, ld, ldRest, naccp, accRest, main, mainNext, s1Rest, s2row, s2next, s2Rest,
      qrow, qRest, rfl, rfl, rfl, rfl, rfl, rfl, hlt, hpr, hm.1, hm.2, hs2.1, hs2.2, hpw.1, hpw.2,
      by simpa [traceSelectors] using hvan, hph', by simpa [bne_iff_ne] using hql, h⟩
  · cases h

private theorem oodLoop_lengths :
    ∀ (cs : SysCircuitList) (pis : OptIdxList) (lds : NatList) (accs : ExtGlList)
      (s1 s2 : OpenedRound) (prepOpt : PreprocessedOpt) (q : OpenedRound)
      (accp lch fch alpha zeta : ExtGl),
      oodLoop cs pis lds accs s1 s2 prepOpt q accp lch fch alpha zeta = 1 →
      natListLen lds = sysCircuitListLen cs ∧
      extGlListLen accs = sysCircuitListLen cs ∧
      openedRoundLen s1 = sysCircuitListLen cs ∧
      openedRoundLen s2 = sysCircuitListLen cs ∧
      openedRoundLen q = sysCircuitListLen cs ∧
      (match prepOpt with
        | .noPreprocessed => rankedCount pis = 0
        | .somePreprocessed r => openedRoundLen r = rankedCount pis)
  | .nil, pis, lds, accs, s1, s2, prepOpt, q, _, _, _, _, _, h => by
    cases pis <;> cases lds <;> cases accs <;> cases s1 <;> cases s2 <;> cases q <;>
      try (simp [oodLoop] at h; done)
    cases prepOpt with
    | noPreprocessed => simp [natListLen, sysCircuitListLen, extGlListLen, openedRoundLen, rankedCount]
    | somePreprocessed r =>
      cases r with
      | nil => simp [natListLen, sysCircuitListLen, extGlListLen, openedRoundLen, rankedCount]
      | cons _ _ => simp [oodLoop] at h
  | .cons circ rest, pis, lds, accs, s1, s2, prepOpt, q, accp, lch, fch, alpha, zeta, h => by
    obtain ⟨pi, piRest, ld, ldRest, naccp, accRest, main, mainNext, s1Rest, s2row, s2next, s2Rest,
      qrow, qRest, rfl, rfl, rfl, rfl, rfl, rfl, -, hpr, -, -, -, -, -, -, -, -, -, htail⟩ :=
      oodLoop_step h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      oodLoop_lengths rest piRest ldRest accRest s1Rest s2Rest _ qRest naccp lch fch alpha zeta htail
    refine ⟨by simp [natListLen, sysCircuitListLen, h1],
      by simp [extGlListLen, sysCircuitListLen, h2],
      by simp [openedRoundLen, sysCircuitListLen, h3],
      by simp [openedRoundLen, sysCircuitListLen, h4],
      by simp [openedRoundLen, sysCircuitListLen, h5], ?_⟩
    cases pi with
    | noIdx =>
      cases prepOpt with
      | noPreprocessed => simpa [oodPrepRows, rankedCount] using h6
      | somePreprocessed r => simpa [oodPrepRows, rankedCount] using h6
    | someIdx _ =>
      cases prepOpt with
      | noPreprocessed => simp [oodPrepRows] at hpr
      | somePreprocessed r =>
        cases r with
        | nil => simp [oodPrepRows] at hpr
        | cons mat rr =>
          cases mat with
          | nil => simp [oodPrepRows] at hpr
          | cons p0 m1 =>
            cases m1 with
            | nil => simp [oodPrepRows] at hpr
            | cons p1 m2 =>
              cases m2 with
              | cons _ _ => simp [oodPrepRows] at hpr
              | nil =>
                simp only [oodPrepRows] at h6
                simp only [openedRoundLen, rankedCount, h6]
                omega

private theorem oodLoop_zeta_pow :
    ∀ (cs : SysCircuitList) (pis : OptIdxList) (lds : NatList) (accs : ExtGlList)
      (s1 s2 : OpenedRound) (prepOpt : PreprocessedOpt) (q : OpenedRound)
      (accp lch fch alpha zeta : ExtGl),
      oodLoop cs pis lds accs s1 s2 prepOpt q accp lch fch alpha zeta = 1 →
      ∀ ld ∈ natListToList lds, extIsZero (extSub (extExpPow2 zeta ld) extOne) ≠ 1
  | .nil, pis, lds, accs, s1, s2, prepOpt, q, _, _, _, _, _, h => by
    cases pis <;> cases lds <;> cases accs <;> cases s1 <;> cases s2 <;> cases q <;>
      simp [oodLoop, natListToList] at h ⊢
  | .cons circ rest, pis, lds, accs, s1, s2, prepOpt, q, accp, lch, fch, alpha, zeta, h => by
    obtain ⟨pi, piRest, ld, ldRest, naccp, accRest, main, mainNext, s1Rest, s2row, s2next, s2Rest,
      qrow, qRest, rfl, rfl, rfl, rfl, rfl, rfl, -, -, -, -, -, -, -, -, hvan, -, -, htail⟩ :=
      oodLoop_step h
    intro x hx
    simp only [natListToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hvan
    · exact oodLoop_zeta_pow rest piRest ldRest accRest s1Rest s2Rest _ qRest naccp lch fch alpha
        zeta htail x hx

private theorem verifyShard_zeta_ne_zero {e : Nat} {sys : SysKey} {header : StarkWire.ShardHeader}
    {shard : Nat} {proof : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl}
    {pins : ExtGlListList}
    (hok : (verifyShardWithFloor e sys header shard proof input lch fch z0 pins).ok = 1) :
    extIsZero (shardFiatShamir input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs).zeta ≠ 1 := by
  unfold verifyShardWithFloor at hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨-, hok⟩ := ite_shard_ok' hok
  obtain ⟨hfs, -⟩ := ite_shard_ok' hok
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hfs
  exact hfs.2

/-- `Stark.zetaOk` follows from mirror acceptance of `verifyShardWithFloor`. -/
theorem zetaOk_of_verifyShard {e : Nat} {m : SysKey} {header : StarkWire.ShardHeader}
    {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl}
    {pins : ExtGlListList}
    (hok : (verifyShardWithFloor e m header shard p input lch fch z0 pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hsz : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    (hcount : (activeIndices P.active).length ≤ P.logDegrees.size) :
    zetaOk P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      = true := by
  obtain ⟨-, -, hfs, -, hood, -⟩ := verifyShard_ood hok
  have hznz := verifyShard_zeta_ne_zero hok
  obtain ⟨-, hze, -⟩ := shardFiatShamir_bridge hch hsh hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hsz hfs
  have hzm := toF3_of_extRel hze
  have hlds : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  unfold zetaOk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range]
  refine ⟨?_, fun pos hpos => ?_⟩
  · cases hb : ((mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe s (observeNat shard)) P).zeta == 0)
    · rfl
    · exfalso
      have h0 := (GoldilocksExt3.beq_iff_toModel _ 0).mp hb
      rw [toModel_zero_ext, ← hzm, toF3_eq_zero_iff] at h0
      exact hznz h0
  · have hpos' : pos < P.logDegrees.size := lt_of_lt_of_le hpos hcount
    set k := P.logDegrees.getD pos 0 with hk
    have hkmem : k ∈ natListToList p.logDegrees := by
      rw [hlds, hk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos', Option.getD_some]
      exact Array.getElem_mem_toList hpos'
    have hvan := oodLoop_zeta_pow _ _ _ _ _ _ _ _ _ _ _ _ _ hood k hkmem
    cases hb : (fieldPowTwo (mainChallenges challenger3V6Batch
        (challenger3V6Batch.observe s (observeNat shard)) P).zeta k == 1)
    · rfl
    · exfalso
      have h1 := (GoldilocksExt3.beq_iff_toModel _ 1).mp hb
      rw [toModel_fieldPowTwo, toModel_one_ext, ← hzm, ← toF3_extExpPow2] at h1
      have hsub : toF3 (extSub (extExpPow2 (shardFiatShamir input shard p.commitments.stage2
          p.commitments.quotient p.intermediateAccs).zeta k) extOne) = 0 := by
        rw [toF3_extSub, h1, toF3_extOne, sub_self]
      exact hvan ((toF3_eq_zero_iff _).mp hsub)

/-- Mirror-level row widths of opened values established by `oodLoop`. -/
private def OpenedWidths : NatList → OpenedRound → Prop
  | .nil, .nil => True
  | .cons w ws, .cons (.cons r0 (.cons r1 .nil)) rest =>
      extGlListLen r0 = w ∧ extGlListLen r1 = w ∧ OpenedWidths ws rest
  | _, _ => False

private def Opened1Widths : NatList → OpenedRound → Prop
  | .nil, .nil => True
  | .cons w ws, .cons (.cons r0 .nil) rest =>
      extGlListLen r0 = w ∧ Opened1Widths ws rest
  | _, _ => False

private def PrepOpenedWidths (ws : NatList) : PreprocessedOpt → Prop
  | .noPreprocessed => ws = .nil
  | .somePreprocessed r => OpenedWidths ws r

private theorem oodLoop_openedWidths :
    ∀ (cs : SysCircuitList) (pis : OptIdxList) (lds : NatList) (accs : ExtGlList)
      (s1 s2 : OpenedRound) (prepOpt : PreprocessedOpt) (q : OpenedRound)
      (accp lch fch alpha zeta : ExtGl),
      oodLoop cs pis lds accs s1 s2 prepOpt q accp lch fch alpha zeta = 1 →
      OpenedWidths (keyMainWidths cs) s1 ∧
      OpenedWidths (keyStage2Widths cs) s2 ∧
      Opened1Widths (keyQuotientWidths cs) q ∧
      PrepOpenedWidths (keyPrepWidths cs pis) prepOpt
  | .nil, pis, lds, accs, s1, s2, prepOpt, q, _, _, _, _, _, h => by
    cases pis <;> cases lds <;> cases accs <;> cases s1 <;> cases s2 <;> cases q <;>
      try (simp [oodLoop] at h; done)
    cases prepOpt with
    | noPreprocessed =>
      simp [keyMainWidths, keyStage2Widths, keyQuotientWidths, keyPrepWidths,
        OpenedWidths, Opened1Widths, PrepOpenedWidths]
    | somePreprocessed r =>
      cases r with
      | nil =>
        simp [keyMainWidths, keyStage2Widths, keyQuotientWidths, keyPrepWidths,
          OpenedWidths, Opened1Widths, PrepOpenedWidths]
      | cons _ _ => simp [oodLoop] at h
  | .cons circ rest, pis, lds, accs, s1, s2, prepOpt, q, accp, lch, fch, alpha, zeta, h => by
    obtain ⟨pi, piRest, ld, ldRest, naccp, accRest, main, mainNext, s1Rest, s2row, s2next, s2Rest,
      qrow, qRest, rfl, rfl, rfl, rfl, rfl, rfl, -, hpr, hm0, hm1, hs20, hs21, hpw0, hpw1,
      -, -, hql, htail⟩ := oodLoop_step h
    obtain ⟨ih1, ih2, ihq, ihp⟩ :=
      oodLoop_openedWidths rest piRest ldRest accRest s1Rest s2Rest _ qRest naccp lch fch alpha zeta
        htail
    refine ⟨⟨hm0, hm1, ih1⟩, ⟨hs20, hs21, ih2⟩, ⟨hql, ihq⟩, ?_⟩
    cases pi with
    | noIdx =>
      simpa [keyPrepWidths, oodPrepRows] using ihp
    | someIdx _ =>
      cases prepOpt with
      | noPreprocessed => simp [oodPrepRows] at hpr
      | somePreprocessed r =>
        cases r with
        | nil => simp [oodPrepRows] at hpr
        | cons mat rr =>
          cases mat with
          | nil => simp [oodPrepRows] at hpr
          | cons p0 m1 =>
            cases m1 with
            | nil => simp [oodPrepRows] at hpr
            | cons p1 m2 =>
              cases m2 with
              | cons _ _ => simp [oodPrepRows] at hpr
              | nil =>
                simp only [oodPrepRows] at hpw0 hpw1 ihp
                exact ⟨hpw0, hpw1, ihp⟩

/-! ### `Stark.shapeOkWeak` from `verifyShardWithFloor` -/

private theorem rankedCount_eq_filter_isSome :
    ∀ (mi : OptIdxList) (ki : List (Option Nat)),
      LRel IdxRel (optIdxListToList mi) ki →
      rankedCount mi = (ki.filter Option.isSome).length
  | .nil, [], _ => rfl
  | .nil, _ :: _, h => absurd h id
  | .cons _ _, [], h => absurd h id
  | .cons pi prest, o :: orest, ⟨ho, hr⟩ => by
    cases pi with
    | noIdx =>
      cases o with
      | none =>
        simp only [rankedCount, List.filter_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact rankedCount_eq_filter_isSome prest orest hr
      | some _ => exact absurd ho id
    | someIdx _ =>
      cases o with
      | none => exact absurd ho id
      | some _ =>
        simp only [rankedCount, List.filter_cons, Option.isSome_some, ↓reduceIte, List.length_cons]
        rw [rankedCount_eq_filter_isSome prest orest hr, Nat.add_comm]

private theorem rowsOk_of_extListListRel_two {r0 r1 : ExtGlList}
    {M : Array (Array GoldilocksExt3)} {w : Nat}
    (h : ExtListListRel (.cons r0 (.cons r1 .nil)) M)
    (h0 : extGlListLen r0 = w) (h1 : extGlListLen r1 = w) :
    rowsOk M 2 w = true := by
  rcases M with ⟨ml⟩
  simp only [ExtListListRel, extGlListListToList] at h
  rcases ml with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩
  · exact absurd h id
  · exact absurd h.2 id
  · have ha0 : a0.size = w := by rw [← extListRel_len h.1, h0]
    have ha1 : a1.size = w := by rw [← extListRel_len h.2.1, h1]
    simp [rowsOk, ha0, ha1]
  · exact absurd h.2.2 id

private theorem rowsOk_of_extListListRel_one {r0 : ExtGlList}
    {M : Array (Array GoldilocksExt3)} {w : Nat}
    (h : ExtListListRel (.cons r0 .nil) M) (h0 : extGlListLen r0 = w) :
    rowsOk M 1 w = true := by
  rcases M with ⟨ml⟩
  simp only [ExtListListRel, extGlListListToList] at h
  rcases ml with _ | ⟨a0, _ | ⟨_, _⟩⟩
  · exact absurd h id
  · have ha0 : a0.size = w := by rw [← extListRel_len h.1, h0]
    simp [rowsOk, ha0]
  · exact absurd h.2 id

private theorem prepRows_extRel_ranked (A : Array (Array (Array GoldilocksExt3))) :
    ∀ (pis : OptIdxList) (idx : List (Option Nat)) (cnt : Nat) (opt : PreprocessedOpt) (ci : Nat),
      OptIdxRanked cnt pis → LRel IdxRel (optIdxListToList pis) idx →
      OptAt opt (A.toList.drop cnt) → (prepRowsAt opt pis ci).ok ≠ 0 →
      ∀ s, idx.getD ci none = some s →
        ExtListListRel (.cons (prepRowsAt opt pis ci).prep
          (.cons (prepRowsAt opt pis ci).prepNext .nil)) (A.getD s #[])
  | .nil, idx, _, _, ci, _, hi, _, _, s, hs => by
    cases idx with
    | cons _ _ => exact absurd hi id
    | nil => simp at hs
  | .cons pi rest, idx, cnt, opt, ci, hr, hi, ho, hok, s, hs => by
    cases idx with
    | nil => exact absurd hi id
    | cons o idx =>
      obtain ⟨hio, hi⟩ := hi
      cases pi with
      | noIdx =>
        cases o with
        | some _ => exact absurd hio id
        | none =>
          have hr' : OptIdxRanked cnt rest := by simpa [OptIdxRanked] using hr
          cases ci with
          | zero => simp at hs
          | succ ci =>
            rw [prepRowsAt_cons_succ] at hok ⊢
            exact prepRows_extRel_ranked A rest idx cnt _ ci hr' hi
              (by simpa [oodPrepRows] using ho) hok s (by simpa using hs)
      | someIdx v =>
        cases o with
        | none => exact absurd hio id
        | some slot =>
          simp only [IdxRel] at hio
          subst hio
          simp only [OptIdxRanked] at hr
          obtain ⟨hv, hr'⟩ := hr
          subst hv
          cases ci with
          | zero =>
            simp only [List.getD_cons_zero, Option.some.injEq] at hs
            subst hs
            rw [prepRowsAt_cons_zero] at hok ⊢
            rcases oodPrepRows_someIdx opt v with ⟨p0, p1, rr, rfl⟩ | he
            · simp only [OptAt, openedRoundToList] at ho
              generalize hd : A.toList.drop v = L at ho
              cases L with
              | nil => exact absurd ho id
              | cons M L =>
                rw [(drop_cons_getD hd).1]
                simpa [oodPrepRows] using ho.1
            · rw [he] at hok; exact absurd rfl hok
          | succ ci =>
            rw [prepRowsAt_cons_succ] at hok ⊢
            exact prepRows_extRel_ranked A rest idx (v + 1) _ ci hr' hi
              (optAt_next_someIdx v ho) hok s (by simpa using hs)

private theorem oodLoop_shapeAt :
    ∀ (cs : SysCircuitList) (pis : OptIdxList) (lds : NatList) (accs : ExtGlList)
      (s1 s2 : OpenedRound) (prepOpt : PreprocessedOpt) (q : OpenedRound)
      (accp lch fch alpha zeta : ExtGl) (kcs : List KeyCircuit)
      (s1A s2A qA : Array (Array (Array GoldilocksExt3))) (ldsA : Array Nat) (p : Nat),
      oodLoop cs pis lds accs s1 s2 prepOpt q accp lch fch alpha zeta = 1 →
      LRel CircuitRel (sysCircuitListToList cs) kcs →
      LRel Eq (natListToList lds) (ldsA.toList.drop p) →
      LRel ExtListListRel (openedRoundToList s1) (s1A.toList.drop p) →
      LRel ExtListListRel (openedRoundToList s2) (s2A.toList.drop p) →
      LRel ExtListListRel (openedRoundToList q) (qA.toList.drop p) →
      ∀ j, j < kcs.length →
        let kc := kcs.getD j default
        let k := ldsA.getD (p + j) 0
        (kc.preprocessedHeight = 0 ∨ 2 ^ k = kc.preprocessedHeight) ∧
        rowsOk (s1A.getD (p + j) #[]) 2 kc.mainWidth = true ∧
        rowsOk (s2A.getD (p + j) #[]) 2 kc.stage2Width = true ∧
        rowsOk (qA.getD (p + j) #[]) 1 (quotientDegreeOf kc.maxConstraintDegree * 3) = true ∧
        (prepRowsAt prepOpt pis j).ok ≠ 0 ∧
        extGlListLen (prepRowsAt prepOpt pis j).prep = kc.preprocessedWidth ∧
        extGlListLen (prepRowsAt prepOpt pis j).prepNext = kc.preprocessedWidth
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, j, hj => by
      simp at hj
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _ :: _, _, _, _, _, _, _, hc, _, _, _, _, _, _ =>
      absurd hc id
  | .cons _ _, _, _, _, _, _, _, _, _, _, _, _, _, [], _, _, _, _, _, _, hc, _, _, _, _, _, _ =>
      absurd hc id
  | .cons circ rest, pis, lds, accs, s1, s2, prepOpt, q, accp, lch, fch, alpha, zeta,
      kc :: kcs, s1A, s2A, qA, ldsA, p, hood, ⟨hcr, hcrRest⟩, hlds, hs1, hs2, hq, j, hj => by
    obtain ⟨pi, piRest, ld, ldRest, naccp, accRest, main, mainNext, s1Rest, s2row, s2next, s2Rest,
      qrow, qRest, rfl, rfl, rfl, rfl, rfl, rfl, -, hpr, hm0, hm1, hs20, hs21, hpw0, hpw1,
      -, hph, hql, htail⟩ := oodLoop_step hood
    obtain ⟨hld0, hldRest⟩ := lrel_drop_cons 0 hlds
    obtain ⟨hs10, hs1Rest⟩ := lrel_drop_cons #[] hs1
    obtain ⟨hs20', hs2Rest⟩ := lrel_drop_cons #[] hs2
    obtain ⟨hq0, hqRest⟩ := lrel_drop_cons #[] hq
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero, prepRowsAt_cons_zero]
      have hql' : extGlListLen qrow = quotientDegreeOf kc.maxConstraintDegree * 3 := by
        rw [hql, hcr.2.2.2.1]; omega
      exact ⟨by simpa [hcr.2.2.1, hld0] using hph,
        rowsOk_of_extListListRel_two hs10 (by rw [hm0, hcr.1]) (by rw [hm1, hcr.1]),
        rowsOk_of_extListListRel_two hs20' (by rw [hs20, hcr.2.2.2.2.2.2.2.2.2])
          (by rw [hs21, hcr.2.2.2.2.2.2.2.2.2]),
        rowsOk_of_extListListRel_one hq0 hql',
        hpr, by rw [hpw0, hcr.2.1], by rw [hpw1, hcr.2.1]⟩
    | succ j =>
      have ih := oodLoop_shapeAt rest piRest ldRest accRest s1Rest s2Rest
        (oodPrepRows prepOpt pi).nextOpt qRest naccp lch fch alpha zeta kcs s1A s2A qA ldsA (p + 1)
        htail hcrRest hldRest hs1Rest hs2Rest hqRest j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j, prepRowsAt_cons_succ] using ih

private theorem natInList_of_mem' : ∀ {xs : NatList} {x : Nat},
    x ∈ natListToList xs → natInList xs x = 1
  | .nil, _, h => by simp [natListToList] at h
  | .cons y rest, x, h => by
    simp only [natListToList, List.mem_cons] at h
    unfold natInList
    rcases h with rfl | h
    · simp
    · by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, natInList_of_mem' h]

private theorem openedRoundLen_eq' : ∀ r : OpenedRound,
    (openedRoundToList r).length = openedRoundLen r
  | .nil => rfl
  | .cons _ rest => by
    simp only [openedRoundToList, List.length_cons, openedRoundLen, openedRoundLen_eq' rest]
    omega

private theorem mem_zipIdx_go {α : Type} :
    ∀ (l : List α) (n : Nat) (x : α) (i : Nat),
      (x, i) ∈ l.zipIdx n → n ≤ i ∧ i - n < l.length ∧ l[i - n]? = some x
  | [], _, _, _, h => by simp at h
  | a :: rest, n, x, i, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨Nat.le_refl _, by simp, by simp⟩
    · obtain ⟨hle, hlt, hget⟩ := mem_zipIdx_go rest (n + 1) x i h
      have hsub : i - n = (i - (n + 1)) + 1 := by omega
      exact ⟨by omega, by simp; omega, by rw [hsub]; simpa using hget⟩

private theorem mem_zipIdx_spec {α : Type} {l : List α} {x : α} {i : Nat}
    (h : (x, i) ∈ l.zipIdx) : i < l.length ∧ l[i]? = some x := by
  obtain ⟨-, hlt, hget⟩ := mem_zipIdx_go l 0 x i h
  simpa using And.intro hlt hget

/-- `Stark.shapeOkWeak` (`Stark.shapeOkWith (fun _ => 0)`) follows from mirror acceptance and key
checks. -/
theorem shapeOkWeak_of_verifyShard {m : SysKey} {k : Key} {S : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hkc : k.check = true) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hrank : OptIdxRanked 0 m.prepIndices)
    (htr : ∀ c, m.prepCommit = .someCommit c → rankedCount m.prepIndices ≠ 0)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0 pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) (hfa : FixedActive S P.active) :
    Stark.shapeOkWith (fun _ => 0) S P = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0 pins).ok = 1
    from hok)
  obtain ⟨hsc, hsp, -, -, hood, -⟩ := verifyShard_ood hok
  obtain ⟨hpin, -, hfp, -, -, hlb4, -⟩ := keyOk_params hkey
  have hK := keyCircuits_of_check hkc hlb4
  obtain ⟨hsysc, hsysi⟩ := toPinnedSystem_fields hS
  obtain ⟨hbl, -⟩ := fixedActive_of_select _ _ _ _ _ _ hrel.2.1 hrel.2.2.2 hP.1 hsc hsp
  have hactSize : P.active.size = S.circuits.size := by
    rw [hsysc, Array.size_map, ← Array.length_toList, hbl, Array.length_toList]
  have hsel := select_rel m.circuits p.active k.circuits.toList P.active.toList 0
    (by simpa using hrel.2.1) hP.1 hsc
  rw [← activeIndices_eq] at hsel
  have hactLen : sysCircuitListLen (selectActiveCircuits m.circuits p.active).circuits =
      (activeIndices P.active).length := by
    rw [sysCircuitListLen_eq, hsel.length_eq, List.length_map]
  obtain ⟨hldLen, haccLen, hs1Len, hs2Len, hqLen, hprepLen⟩ :=
    oodLoop_lengths _ _ _ _ _ _ _ _ _ _ _ _ _ hood
  have hPacc : P.intermediateAccumulators.size = (activeIndices P.active).length := by
    rw [← extListRel_len hP.2.2.2.2.1, haccLen, hactLen]
  have hPld : P.logDegrees.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.1.length_eq, ← natListLen_eq, hldLen, hactLen]
  have hPs1 : P.stage1Opened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.2.2.1.length_eq, openedRoundLen_eq', hs1Len, hactLen]
  have hPs2 : P.stage2Opened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.2.2.2.length_eq, openedRoundLen_eq', hs2Len, hactLen]
  have hPq : P.quotientOpened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.1.length_eq, openedRoundLen_eq', hqLen, hactLen]
  have hactNE : (activeIndices P.active).isEmpty = false := by
    have hpos : (activeIndices P.active).length ≠ 0 := by
      rw [← hactLen, ← haccLen]; exact hsa.numCircuits_pos
    cases hact : activeIndices P.active with
    | nil => simp [hact] at hpos
    | cons _ _ => rfl
  have hcircNE : S.circuits.size ≠ 0 := by
    intro hz
    have ha0 : P.active.size = 0 := hactSize.trans hz
    have : activeIndices P.active = [] := by simp [activeIndices, ha0]
    simp [this] at hactNE
  have hnumPrep : rankedCount m.prepIndices =
      (S.preprocessedIndices.toList.filter Option.isSome).length := by
    rw [hsysi]; exact rankedCount_eq_filter_isSome m.prepIndices k.preprocessedIndices.toList hrel.2.2.2
  have hselRank : rankedCount (selectActivePrep m.prepIndices p.active).prepIndices =
      rankedCount m.prepIndices :=
    selectActivePrep_rankedCount m.prepIndices p.active (by rw [hsp]; decide)
  have hcommitEq : S.preprocessedCommit.isNone =
      ((S.preprocessedIndices.toList.filter Option.isSome).length == 0) := by
    rw [toPinnedSystem_prepCommit_isNone hS, ← hnumPrep]
    rcases hsa.prep_presence_match with ⟨hmc, hpo⟩ | ⟨c, r, hmc, hpo⟩
    · have hkn : k.preprocessedCommit = none := by
        have hc := hrel.2.2.1; rw [hmc] at hc
        cases hkp : k.preprocessedCommit with
        | none => rfl
        | some _ => rw [hkp] at hc; exact absurd hc id
      rw [hpo] at hprepLen
      rw [hkn, ← hselRank, hprepLen]; rfl
    · have hks : ∃ cap, k.preprocessedCommit = some cap := by
        have hc := hrel.2.2.1; rw [hmc] at hc
        cases hkp : k.preprocessedCommit with
        | none => rw [hkp] at hc; exact absurd hc id
        | some cap => exact ⟨cap, rfl⟩
      obtain ⟨cap, hkp⟩ := hks
      have hne0 := htr c hmc
      rw [hkp]
      simp [hne0]
  have hPprep : P.preprocessedOpened.size =
      (S.preprocessedIndices.toList.filter Option.isSome).length := by
    rw [← hnumPrep, ← hselRank]
    have hprel := hP.2.2.2.2.2.2.2.2.1
    cases hpo : p.preprocessedOpened with
    | noPreprocessed =>
      rw [hpo] at hprepLen hprel
      simp [PrepRel] at hprel
      rw [hprel, hprepLen]; rfl
    | somePreprocessed r =>
      rw [hpo] at hprepLen hprel
      simp only [PrepRel] at hprel
      rw [← Array.length_toList, ← hprel.length_eq, openedRoundLen_eq', hprepLen]
  have hmaxD : S.maxLogDegree = 32 - m.params.logBlowup := by
    rw [toPinnedSystem_maxLogDegree hS, toPinnedSystem_fri hS, hrel.1.1]; rfl
  have hshapeAt := oodLoop_shapeAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ P.stage1Opened P.stage2Opened
    P.quotientOpened P.logDegrees 0 hood hsel
    (by simpa using hP.2.2.2.2.2.1) (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.2.2.1)
    (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.2.2.2) (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.1)
  have hidxRel : LRel IdxRel (optIdxListToList m.prepIndices) S.preprocessedIndices.toList := by
    rw [hsysi]; exact hrel.2.2.2
  have hoOpt : OptAt p.preprocessedOpened (P.preprocessedOpened.toList.drop 0) := by
    have hprel := hP.2.2.2.2.2.2.2.2.1
    cases hpo : p.preprocessedOpened with
    | noPreprocessed => trivial
    | somePreprocessed r => rw [hpo] at hprel; simpa [OptAt, PrepRel, RoundRel] using hprel
  unfold Stark.shapeOkWith
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Nat.add_zero]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcircNE, hactSize⟩, hactNE⟩, hPld⟩, hcommitEq⟩, hPprep⟩, hPs1⟩, hPs2⟩,
    hPq⟩, hPacc⟩, ?_⟩, ?_⟩
  · intro ci hci
    cases hpi : S.preprocessedIndices.getD ci none with
    | none => simp
    | some slot =>
      have ha := hfa ci hci (by simp [hpi])
      simp [ha]
  · intro pair hmem
    rcases pair with ⟨ci, pos⟩
    obtain ⟨hposLt, hgetEq⟩ := mem_zipIdx_spec hmem
    have hciMem : ci ∈ activeIndices P.active := List.mem_of_getElem? hgetEq
    have hciLtA : ci < P.active.size := lt_of_mem_activeIndices' hciMem
    have hciLtK : ci < k.circuits.size := by
      rw [hactSize, hsysc, Array.size_map] at hciLtA; exact hciLtA
    have hkcGet : ((activeIndices P.active).map fun i => k.circuits.toList.getD i default).getD pos
        default = k.circuits.getD ci default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hgetEq, Option.map_some, Option.getD_some,
        ← array_getD_eq_toList]
    have hSc : S.circuits.getD ci default = (k.circuits.getD ci default).toCircuit := by
      rw [hsysc, circuits_getD_map hciLtK]
    have hKci : (k.circuits.getD ci default).maxConstraintDegree ≤ 33 := by
      apply (hK (k.circuits.getD ci default) ?_).2.2
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hciLtK, Option.getD_some]
      exact Array.getElem_mem_toList hciLtK
    obtain ⟨hph, hs1ok, hs2ok, hqok, hprok, hpw0, hpw1⟩ :=
      hshapeAt pos (by simpa using hposLt)
    simp only [Nat.zero_add, hkcGet] at hph hs1ok hs2ok hqok hprok hpw0 hpw1
    have hkle : P.logDegrees.getD pos 0 ≤ S.maxLogDegree := by
      have hposP : pos < P.logDegrees.size := hPld ▸ hposLt
      have hkmem : P.logDegrees.getD pos 0 ∈ natListToList p.logDegrees := by
        rw [lrel_eq hP.2.2.2.2.2.1, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hposP, Option.getD_some]
        exact Array.getElem_mem_toList hposP
      have hfit := hsa.pcs_accepted.heights_fit _ (natInList_of_mem' hkmem)
      have hle32 := hsa.pcs_accepted.logGmax_le_32
      omega
    have hdeg3 : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
    have hqdEq : (k.circuits.getD ci default).toCircuit.quotientDegree =
        quotientDegreeOf (k.circuits.getD ci default).maxConstraintDegree := by
      simp only [KeyCircuit.toCircuit]
      exact (quotientDegreeOf_eq hKci).symm
    refine ⟨⟨⟨⟨⟨⟨hkle, hkle⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hSc]; simp only [KeyCircuit.toCircuit, Bool.or_eq_true, beq_iff_eq]
      exact hph
    · rw [hSc]; exact hs1ok
    · rw [hSc]; exact hs2ok
    · cases hpi : S.preprocessedIndices.getD ci none with
      | none => simp
      | some slot =>
        simp only [Option.isNone_some, Bool.false_or]
        have hgetCi : (activeList P.active.toList).getD pos 0 = ci := by
          rw [← activeIndices_eq_activeList, List.getD_eq_getElem?_getD, hgetEq]; rfl
        have hposAL : pos < (activeList P.active.toList).length := by
          rwa [← activeIndices_eq_activeList]
        have hselEq := sel_prepRowsAt m.prepIndices p.active P.active.toList p.preprocessedOpened
          pos hsp hP.1 hposAL
        rw [hgetCi] at hselEq
        have hprok' : (prepRowsAt p.preprocessedOpened m.prepIndices ci).ok ≠ 0 := hselEq ▸ hprok
        have hpiL : S.preprocessedIndices.toList.getD ci none = some slot := by
          rw [← array_getD_eq_toList]; exact hpi
        have hpreRel := prepRows_extRel_ranked P.preprocessedOpened m.prepIndices
          S.preprocessedIndices.toList 0 p.preprocessedOpened ci hrank hidxRel hoOpt hprok' slot hpiL
        have hrowsEq : preprocessedRows S P ci = P.preprocessedOpened.getD slot #[] := by
          simp [preprocessedRows, hpi]
        rw [hrowsEq, hSc]
        exact rowsOk_of_extListListRel_two hpreRel (by rw [← hselEq, hpw0]; rfl)
          (by rw [← hselEq, hpw1]; rfl)
    · rw [hSc, hdeg3, hqdEq]; exact hqok

/-! ## Section 4: Mirror PCS shape (`shardMirrorShapeOk`) -/

private def Opened3Widths : NatList → OpenedRound → Prop
  | .nil, .nil => True
  | .cons w ws, .cons (.cons r0 (.cons _ (.cons _ .nil))) rest =>
      extGlListLen r0 = w ∧ Opened3Widths ws rest
  | _, _ => False

private theorem appendPinRows_opened3Widths :
    ∀ (ws : NatList) (round : OpenedRound) (pins : ExtGlListList),
      OpenedWidths ws round → (appendPinRows round pins).ok ≠ 0 →
      Opened3Widths ws (appendPinRows round pins).round
  | .nil, .nil, pins, _, hok => by
    cases pins with
    | nil => simp [appendPinRows, Opened3Widths]
    | cons _ _ => simp [appendPinRows] at hok
  | .nil, .cons _ _, _, hw, _ => absurd hw id
  | .cons _ _, .nil, _, hw, _ => absurd hw id
  | .cons w ws, .cons mat rest, pins, hw, hok => by
    cases mat with
    | nil => exact absurd hw id
    | cons r0 m1 =>
      cases m1 with
      | nil => exact absurd hw id
      | cons r1 m2 =>
        cases m2 with
        | cons _ _ => exact absurd hw id
        | nil =>
          cases pins with
          | nil => simp [appendPinRows] at hok
          | cons pin pinsRest =>
            simp only [appendPinRows] at hok ⊢
            exact ⟨hw.1, appendPinRows_opened3Widths ws rest pinsRest hw.2.2 hok⟩

private theorem bucketUpdate1pt_len : ∀ (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 colWs : ExtGlList),
    (bucketUpdate1pt buckets lh px pz0 colWs).ok ≠ 0 → u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, h => by simp [bucketUpdate1pt] at h
  | .cons b rest, lh, px, pz0, cw, h => by
    unfold bucketUpdate1pt at h
    split at h
    · cases hb : b.openWs with
      | nil => simp [hb] at h
      | cons w0 ow1 =>
        simp only [hb] at h
        split at h
        · exact absurd rfl h
        · rename_i hne; simpa [bne_iff_ne] using hne
    · exact bucketUpdate1pt_len rest lh px pz0 cw h

private theorem bucketUpdate2pt_len : ∀ (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 colWs : ExtGlList),
    (bucketUpdate2pt buckets lh px pz0 pz1 colWs).ok ≠ 0 → u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, h => by simp [bucketUpdate2pt] at h
  | .cons b rest, lh, px, pz0, pz1, cw, h => by
    unfold bucketUpdate2pt at h
    split at h
    · cases hb : b.openWs with
      | nil => simp [hb] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [hb] at h
        | cons w1 ow2 =>
          simp only [hb] at h
          split at h
          · exact absurd rfl h
          · rename_i hne
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hne
            exact hne.1
    · exact bucketUpdate2pt_len rest lh px pz0 pz1 cw h

private theorem bucketUpdate3pt_len : ∀ (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 pz2 colWs : ExtGlList),
    (bucketUpdate3pt buckets lh px pz0 pz1 pz2 colWs).ok ≠ 0 → u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, _, h => by simp [bucketUpdate3pt] at h
  | .cons b rest, lh, px, pz0, pz1, pz2, cw, h => by
    unfold bucketUpdate3pt at h
    split at h
    · cases hb : b.openWs with
      | nil => simp [hb] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [hb] at h
        | cons w1 ow2 =>
          cases ow2 with
          | nil => simp [hb] at h
          | cons w2 ow3 =>
            simp only [hb] at h
            split at h
            · exact absurd rfl h
            · rename_i hne
              simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hne
              exact hne.1.1
    · exact bucketUpdate3pt_len rest lh px pz0 pz1 pz2 cw h

private theorem openBatch3pt_rowWidths :
    ∀ (buckets : BucketList) (lb : Nat) (lds ws : NatList) (rows : U64ListList)
      (opened : OpenedRound) (colWs : ExtGlList),
      Opened3Widths ws opened →
      (openBatch3pt buckets lb lds rows opened colWs).ok ≠ 0 →
      rowWidthsOk ws rows = true
  | _, _, .nil, ws, rows, opened, _, hw, h => by
    cases rows <;> cases opened <;> try (simp [openBatch3pt] at h; done)
    cases ws with
    | nil => rfl
    | cons _ _ => exact absurd hw id
  | b, lb, .cons ld ldr, ws, rows, opened, cw, hw, h => by
    cases rows with
    | nil => cases opened <;> simp [openBatch3pt] at h
    | cons px br =>
      cases opened with
      | nil => simp [openBatch3pt] at h
      | cons mat opr =>
        cases ws with
        | nil => exact absurd hw id
        | cons w wsr =>
          cases mat with
          | nil => exact absurd hw id
          | cons pz0 m1 =>
            cases m1 with
            | nil => exact absurd hw id
            | cons pz1 m2 =>
              cases m2 with
              | nil => exact absurd hw id
              | cons pz2 m3 =>
                cases m3 with
                | cons _ _ => exact absurd hw id
                | nil =>
                  simp only [openBatch3pt] at h
                  split at h
                  · exact absurd rfl h
                  · rename_i hbu
                    have hlen := bucketUpdate3pt_len b (ld + lb) px pz0 pz1 pz2 cw
                      (by simpa [beq_iff_eq] using hbu)
                    simp only [rowWidthsOk, Bool.and_eq_true, beq_iff_eq]
                    exact ⟨hlen.trans hw.1,
                      openBatch3pt_rowWidths _ lb ldr wsr br opr cw hw.2 h⟩

private theorem openBatch2pt_rowWidths :
    ∀ (buckets : BucketList) (lb : Nat) (lds ws : NatList) (rows : U64ListList)
      (opened : OpenedRound) (colWs : ExtGlList),
      OpenedWidths ws opened →
      (openBatch2pt buckets lb lds rows opened colWs).ok ≠ 0 →
      rowWidthsOk ws rows = true
  | _, _, .nil, ws, rows, opened, _, hw, h => by
    cases rows <;> cases opened <;> try (simp [openBatch2pt] at h; done)
    cases ws with
    | nil => rfl
    | cons _ _ => exact absurd hw id
  | b, lb, .cons ld ldr, ws, rows, opened, cw, hw, h => by
    cases rows with
    | nil => cases opened <;> simp [openBatch2pt] at h
    | cons px br =>
      cases opened with
      | nil => simp [openBatch2pt] at h
      | cons mat opr =>
        cases ws with
        | nil => exact absurd hw id
        | cons w wsr =>
          cases mat with
          | nil => exact absurd hw id
          | cons pz0 m1 =>
            cases m1 with
            | nil => exact absurd hw id
            | cons pz1 m2 =>
              cases m2 with
              | cons _ _ => exact absurd hw id
              | nil =>
                simp only [openBatch2pt] at h
                split at h
                · exact absurd rfl h
                · rename_i hbu
                  have hlen := bucketUpdate2pt_len b (ld + lb) px pz0 pz1 cw
                    (by simpa [beq_iff_eq] using hbu)
                  simp only [rowWidthsOk, Bool.and_eq_true, beq_iff_eq]
                  exact ⟨hlen.trans hw.1,
                    openBatch2pt_rowWidths _ lb ldr wsr br opr cw hw.2.2 h⟩

private theorem openQuotient_rowWidths :
    ∀ (buckets : BucketList) (lb : Nat) (lds ws : NatList) (rows : U64ListList)
      (opened : OpenedRound) (colWs : ExtGlList),
      Opened1Widths ws opened →
      (openQuotient buckets lb lds rows opened colWs).ok ≠ 0 →
      rowWidthsOk ws rows = true
  | _, _, .nil, ws, rows, opened, _, hw, h => by
    cases rows <;> cases opened <;> try (simp [openQuotient] at h; done)
    cases ws with
    | nil => rfl
    | cons _ _ => exact absurd hw id
  | b, lb, .cons ld ldr, ws, rows, opened, cw, hw, h => by
    cases rows with
    | nil => cases opened <;> simp [openQuotient] at h
    | cons px br =>
      cases opened with
      | nil => simp [openQuotient] at h
      | cons mat opr =>
        cases ws with
        | nil => exact absurd hw id
        | cons w wsr =>
          cases mat with
          | nil => exact absurd hw id
          | cons pz0 m1 =>
            cases m1 with
            | cons _ _ => exact absurd hw id
            | nil =>
              simp only [openQuotient] at h
              split at h
              · exact absurd rfl h
              · rename_i hbu
                have hlen := bucketUpdate1pt_len b (ld + lb) px pz0 cw
                  (by simpa [beq_iff_eq] using hbu)
                simp only [rowWidthsOk, Bool.and_eq_true, beq_iff_eq]
                exact ⟨hlen.trans hw.1,
                  openQuotient_rowWidths _ lb ldr wsr br opr cw hw.2 h⟩

private theorem openPrep3pt_rowWidths :
    ∀ (buckets : BucketList) (lb : Nat) (lds : NatList) (pis : OptIdxList) (ws : NatList)
      (rows : U64ListList) (opened : OpenedRound) (colWs : ExtGlList),
      Opened3Widths ws opened →
      (openPrep3pt buckets lb lds pis rows opened colWs).ok ≠ 0 →
      rowWidthsOk ws rows = true
  | _, _, .nil, pis, ws, rows, opened, _, hw, h => by
    cases pis <;> cases rows <;> cases opened <;> try (simp [openPrep3pt] at h; done)
    cases ws with
    | nil => rfl
    | cons _ _ => exact absurd hw id
  | b, lb, .cons ld ldr, pis, ws, rows, opened, cw, hw, h => by
    cases pis with
    | nil => simp [openPrep3pt] at h
    | cons pi pir =>
      cases pi with
      | noIdx =>
        simp only [openPrep3pt] at h
        exact openPrep3pt_rowWidths b lb ldr pir ws rows opened cw hw h
      | someIdx _ =>
        cases rows with
        | nil => cases opened <;> simp [openPrep3pt] at h
        | cons px br =>
          cases opened with
          | nil => simp [openPrep3pt] at h
          | cons mat opr =>
            cases ws with
            | nil => exact absurd hw id
            | cons w wsr =>
              cases mat with
              | nil => exact absurd hw id
              | cons pz0 m1 =>
                cases m1 with
                | nil => exact absurd hw id
                | cons pz1 m2 =>
                  cases m2 with
                  | nil => exact absurd hw id
                  | cons pz2 m3 =>
                    cases m3 with
                    | cons _ _ => exact absurd hw id
                    | nil =>
                      simp only [openPrep3pt] at h
                      split at h
                      · exact absurd rfl h
                      · rename_i hbu
                        have hlen := bucketUpdate3pt_len b (ld + lb) px pz0 pz1 pz2 cw
                          (by simpa [beq_iff_eq] using hbu)
                        simp only [rowWidthsOk, Bool.and_eq_true, beq_iff_eq]
                        exact ⟨hlen.trans hw.1,
                          openPrep3pt_rowWidths _ lb ldr pir wsr br opr cw hw.2 h⟩

private theorem verifyOneQuery_rowWidths {idxBits : BitList}
    {rowsS1 rowsS2 rowsQ rowsP : U64ListList} {qSibs : ExtGlListList} {arities : NatList}
    {initBuckets : BucketList} {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl} {logBlowup logGmax logFinal maxLogArity : Nat}
    {betas finalPoly : ExtGlList} {z0 : ExtGl}
    {wS1 wS2 wQ wP : NatList}
    (hw1 : Opened3Widths wS1 stage1) (hw2 : OpenedWidths wS2 stage2)
    (hwQ : Opened1Widths wQ qOpened)
    (hwP : ∀ r, prepOpt = .somePreprocessed r → Opened3Widths wP r)
    (h : (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly 1 z0).ok ≠ 0) :
    rowWidthsOk wS1 rowsS1 = true ∧ rowWidthsOk wS2 rowsS2 = true ∧
      rowWidthsOk wQ rowsQ = true ∧
      (∀ r, prepOpt = .somePreprocessed r → rowWidthsOk wP rowsP = true) := by
  unfold verifyOneQuery at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  generalize hb1 : openBatch3pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs = b1 at h
  by_cases c1 : b1.ok = 0; · simp [c1] at h
  simp only [show (b1.ok == 0) = false by simpa [beq_iff_eq] using c1, Bool.false_eq_true, ↓reduceIte] at h
  generalize hb2 : openBatch2pt b1.buckets logBlowup logDegrees rowsS2 stage2 colWs = b2 at h
  by_cases c2 : b2.ok = 0; · simp [c2] at h
  simp only [show (b2.ok == 0) = false by simpa [beq_iff_eq] using c2, Bool.false_eq_true, ↓reduceIte] at h
  generalize hb3 : openQuotient b2.buckets logBlowup logDegrees rowsQ qOpened colWs = b3 at h
  by_cases c3 : b3.ok = 0; · simp [c3] at h
  simp only [show (b3.ok == 0) = false by simpa [beq_iff_eq] using c3, Bool.false_eq_true, ↓reduceIte] at h
  generalize hb4 : openPrepBatch b3.buckets rowsP prepOpt prepIndices logDegrees logBlowup colWs 1 = b4 at h
  by_cases c4 : b4.ok = 0; · simp [c4] at h
  subst hb1 hb2 hb3 hb4
  refine ⟨openBatch3pt_rowWidths _ _ _ _ _ _ _ hw1 c1,
    openBatch2pt_rowWidths _ _ _ _ _ _ _ hw2 c2,
    openQuotient_rowWidths _ _ _ _ _ _ _ hwQ c3, fun r hr => ?_⟩
  subst hr
  simp only [openPrepBatch, beq_self_eq_true, ↓reduceIte] at c4
  exact openPrep3pt_rowWidths _ _ _ _ _ _ _ _ (hwP r rfl) c4

private theorem queryLoop_rowWidths {wS1 wS2 wQ wP : NatList}
    (arities : NatList) (initBuckets : BucketList) (heightInfos : HeightInfoList)
    (colWs : ExtGlList) (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logGmax logFinal maxLogArity : Nat) (betas finalPoly : ExtGlList) (z0 : ExtGl)
    (hw1 : Opened3Widths wS1 stage1) (hw2 : OpenedWidths wS2 stage2)
    (hwQ : Opened1Widths wQ qOpened)
    (hwP : ∀ r, prepOpt = .somePreprocessed r → Opened3Widths wP r) :
    ∀ (indices : BitListList) (s1rows s2rows qrows prows : U64List3) (stepSibs : OpenedRound),
      (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
        maxLogArity betas finalPoly 1 z0).ok ≠ 0 →
      rowsWidthsOk wS1 s1rows = true ∧ rowsWidthsOk wS2 s2rows = true ∧
      rowsWidthsOk wQ qrows = true ∧
      (∀ r, prepOpt = .somePreprocessed r → rowsWidthsOk wP prows = true)
  | .nil, s1rows, s2rows, qrows, prows, _, h => by
    cases s1rows <;> cases s2rows <;> cases qrows <;> cases prows <;>
      simp_all [queryLoop, rowsWidthsOk]
  | .cons idxBits irest, s1rows, s2rows, qrows, prows, stepSibs, h => by
    cases s1rows with
    | nil => simp [queryLoop] at h
    | cons rS1 s1rest =>
    cases s2rows with
    | nil => simp [queryLoop] at h
    | cons rS2 s2rest =>
    cases qrows with
    | nil => simp [queryLoop] at h
    | cons rQ qrest =>
    cases hpo : prepOpt with
    | noPreprocessed =>
      have hq : (verifyOneQuery idxBits rS1 rS2 rQ .nil (peelStepSibs stepSibs).qSibs arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly 1 z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hpo, hz]
      have ht : (queryLoop irest s1rest s2rest qrest prows (peelStepSibs stepSibs).rem arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly 1 z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hpo, hz]; split <;> rfl
      have h1 := verifyOneQuery_rowWidths (wP := wP) hw1 hw2 hwQ (by intro r hr; cases hr) hq
      have ih := queryLoop_rowWidths (wP := wP) arities initBuckets heightInfos colWs stage1 stage2 qOpened
        .noPreprocessed prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas
        finalPoly z0 hw1 hw2 hwQ (by intro r hr; cases hr) irest s1rest s2rest qrest prows _ ht
      exact ⟨by simp [rowsWidthsOk, h1.1, ih.1], by simp [rowsWidthsOk, h1.2.1, ih.2.1],
        by simp [rowsWidthsOk, h1.2.2.1, ih.2.2.1], fun r hr => by cases hr⟩
    | somePreprocessed round =>
      cases prows with
      | nil => exfalso; apply h; simp [queryLoop, hpo]
      | cons rp rpr =>
        have hq : (verifyOneQuery idxBits rS1 rS2 rQ rp (peelStepSibs stepSibs).qSibs arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
            1 z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hpo, hz]
        have ht : (queryLoop irest s1rest s2rest qrest rpr (peelStepSibs stepSibs).rem arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
            1 z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hpo, hz]; split <;> rfl
        have hwP' : ∀ r, PreprocessedOpt.somePreprocessed round = .somePreprocessed r →
            Opened3Widths wP r := by rintro r ⟨⟩; exact hwP round hpo
        have h1 := verifyOneQuery_rowWidths hw1 hw2 hwQ hwP' hq
        have ih := queryLoop_rowWidths (wP := wP) arities initBuckets heightInfos colWs stage1 stage2 qOpened
          (.somePreprocessed round) prepIndices logDegrees zeta logBlowup logGmax logFinal
          maxLogArity betas finalPoly z0 hw1 hw2 hwQ hwP' irest s1rest s2rest qrest rpr _ ht
        exact ⟨by simp [rowsWidthsOk, h1.1, ih.1], by simp [rowsWidthsOk, h1.2.1, ih.2.1],
          by simp [rowsWidthsOk, h1.2.2.1, ih.2.2.1], fun r hr => by
            cases hr
            simp [rowsWidthsOk, h1.2.2.2 round rfl, ih.2.2.2 round rfl]⟩

/-! ### Binary schedule (`foldScheduleOk`) and tree depth (`treeDepthOk`) -/

private theorem bitListListLen_dropIndexBits' (k : Nat) :
    ∀ indices : BitListList, bitListListLen (dropIndexBits indices k) = bitListListLen indices
  | .nil => rfl
  | .cons _ rest => by simp [dropIndexBits, bitListListLen, bitListListLen_dropIndexBits' k rest]

private theorem verifyCommitMulti_binary :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (logCur : Nat),
      verifyCommitMulti steps comms allRows indices logCur 1 = 1 →
      ∀ st ∈ commitStepListToList steps,
        st.logArity = 1 ∧ extGlListListLen st.siblingValues = bitListListLen indices
  | .nil, _, _, _, _, _, _, h => by simp [commitStepListToList] at h
  | .cons st srest, comms, allRows, indices, logCur, h, x, hx => by
    cases comms with
    | nil => simp [verifyCommitMulti] at h
    | cons c crest =>
      unfold verifyCommitMulti at h
      dsimp only at h
      obtain ⟨hla, h⟩ := ite_one_nat h
      obtain ⟨hsib, h⟩ := ite_one_nat h
      obtain ⟨-, h⟩ := ite_one_nat h
      obtain ⟨-, h⟩ := ite_one_nat h
      have hla1 : st.logArity = 1 := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hla
        omega
      have hsib' : extGlListListLen st.siblingValues = bitListListLen indices := by
        simpa [bne_iff_ne] using hsib
      simp only [commitStepListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hla1, hsib'⟩
      · have := verifyCommitMulti_binary srest crest _ (dropIndexBits indices st.logArity)
          (logCur - st.logArity) h x hx
        rwa [bitListListLen_dropIndexBits'] at this

private theorem reconEvals2_singleton {b0 : Nat} {folded : ExtGl} {sibs : ExtGlList}
    (h : (reconEvals2 b0 folded sibs).ok ≠ 0) : ∃ e, sibs = .cons e .nil := by
  cases sibs with
  | nil => simp [reconEvals2] at h
  | cons e rest =>
    cases rest with
    | nil => exact ⟨e, rfl⟩
    | cons _ _ => simp [reconEvals2] at h

private theorem verifyQueryMulti_sibs_singleton :
    ∀ (openings : ExtGlListList) (folded : ExtGl) (betas : ExtGlList) (arities : NatList)
      (domIdx : BitList) (logCur : Nat) (roRest : RollBucketList) (logFinal : Nat),
      (∀ a ∈ natListToList arities, a = 1) →
      (verifyQueryMulti folded betas openings arities domIdx logCur roRest logFinal 1).ok ≠ 0 →
      ∀ s ∈ extGlListListToList openings, ∃ e, s = .cons e .nil
  | .nil, _, _, _, _, _, _, _, _, _, _, h => by simp [extGlListListToList] at h
  | .cons sibs opRest, folded, betas, arities, domIdx, logCur, roRest, logFinal, har, h, s, hs => by
    cases betas with
    | nil => simp [verifyQueryMulti] at h
    | cons beta betaRest =>
      cases arities with
      | nil => simp [verifyQueryMulti] at h
      | cons la laRest =>
        have hla1 : la = 1 := har la (by simp [natListToList])
        subst hla1
        cases domIdx with
        | nil => simp [verifyQueryMulti] at h
        | cons b0 idRest =>
          unfold verifyQueryMulti at h
          dsimp only at h
          by_cases hlt : logCur < 1
          · simp [hlt] at h
          · simp only [show (1 == 0 || decide (1 > 1) || decide (logCur < 1)) = false by
              simp [hlt], Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
            by_cases hev : (reconEvals2 b0 folded sibs).ok = 0
            · simp [hev] at h
            · simp only [show ((reconEvals2 b0 folded sibs).ok == 0) = false by
                simpa [beq_iff_eq] using hev, Bool.false_eq_true, ↓reduceIte] at h
              simp only [extGlListListToList, List.mem_cons] at hs
              rcases hs with rfl | hs
              · exact reconEvals2_singleton hev
              · exact verifyQueryMulti_sibs_singleton opRest _ betaRest laRest idRest
                  (logCur - 1) _ logFinal
                  (fun a ha => har a (List.mem_cons_of_mem _ ha)) h s hs

private theorem peelStepSibs_bin :
    ∀ (stepSibs : OpenedRound) (n : Nat),
      (∀ s ∈ openedRoundToList stepSibs, extGlListListLen s = n + 1) →
      (∀ q ∈ extGlListListToList (peelStepSibs stepSibs).qSibs, ∃ e, q = .cons e .nil) →
      (∀ r ∈ openedRoundToList (peelStepSibs stepSibs).rem, siblingsBinaryOk r = true) →
      (∀ s ∈ openedRoundToList stepSibs, siblingsBinaryOk s = true)
  | .nil, _, _, _, _, _, hs => by simp [openedRoundToList] at hs
  | .cons sibs rest, n, hlen, hq, hrem, s, hs => by
    have h1 := hlen sibs (by simp [openedRoundToList])
    cases sibs with
    | nil => simp [extGlListListLen] at h1
    | cons qSib sibsRest =>
      simp only [peelStepSibs, extGlListListToList, openedRoundToList, List.mem_cons,
        forall_eq_or_imp] at hq hrem
      simp only [openedRoundToList, List.mem_cons] at hs
      rcases hs with rfl | hs
      · obtain ⟨e, rfl⟩ := hq.1
        simp [siblingsBinaryOk, hrem.1]
      · exact peelStepSibs_bin rest n (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
          hq.2 hrem.2 s hs

private theorem peelStepSibs_rem_len :
    ∀ (stepSibs : OpenedRound) (n : Nat),
      (∀ s ∈ openedRoundToList stepSibs, extGlListListLen s = n + 1) →
      ∀ r ∈ openedRoundToList (peelStepSibs stepSibs).rem, extGlListListLen r = n
  | .nil, _, _, _, hr => by simp [peelStepSibs, openedRoundToList] at hr
  | .cons sibs rest, n, hlen, r, hr => by
    have h1 := hlen sibs (by simp [openedRoundToList])
    cases sibs with
    | nil => simp [extGlListListLen] at h1
    | cons qSib sibsRest =>
      simp only [peelStepSibs, openedRoundToList, List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp [extGlListListLen] at h1; omega
      · exact peelStepSibs_rem_len rest n (fun x hx => hlen x (List.mem_cons_of_mem _ hx)) r hr

private theorem queryLoop_siblingsBinary (arities : NatList) (har : ∀ a ∈ natListToList arities, a = 1)
    (initBuckets : BucketList) (heightInfos : HeightInfoList) (colWs : ExtGlList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl) (logBlowup logGmax logFinal : Nat)
    (betas finalPoly : ExtGlList) (pinning : Nat) (z0 : ExtGl) :
    ∀ (indices : BitListList) (s1rows s2rows qrows prows : U64List3) (stepSibs : OpenedRound),
      (∀ s ∈ openedRoundToList stepSibs, extGlListListLen s = bitListListLen indices) →
      (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
        1 betas finalPoly pinning z0).ok ≠ 0 →
      ∀ s ∈ openedRoundToList stepSibs, siblingsBinaryOk s = true
  | .nil, _, _, _, _, stepSibs, hlen, _, s, hs => by
    have h0 := hlen s hs
    cases s with
    | nil => rfl
    | cons _ _ => simp [extGlListListLen, bitListListLen] at h0
  | .cons idxBits irest, s1rows, s2rows, qrows, prows, stepSibs, hlen, h, s, hs => by
    cases s1rows with
    | nil => simp [queryLoop] at h
    | cons rS1 s1rest =>
    cases s2rows with
    | nil => simp [queryLoop] at h
    | cons rS2 s2rest =>
    cases qrows with
    | nil => simp [queryLoop] at h
    | cons rQ qrest =>
    have hlen' : ∀ s ∈ openedRoundToList stepSibs, extGlListListLen s = bitListListLen irest + 1 := by
      intro s hs; have := hlen s hs; simp [bitListListLen] at this; omega
    have hremLen := peelStepSibs_rem_len stepSibs (bitListListLen irest) hlen'
    cases hpo : prepOpt with
    | noPreprocessed =>
      have hq : (verifyOneQuery idxBits rS1 rS2 rQ .nil (peelStepSibs stepSibs).qSibs arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal 1 betas finalPoly pinning z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hpo, hz]
      have ht : (queryLoop irest s1rest s2rest qrest prows (peelStepSibs stepSibs).rem arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal 1 betas finalPoly pinning z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hpo, hz]; split <;> rfl
      obtain ⟨_, _, _, _, hvq⟩ := verifyOneQuery_roll hq
      have hqs := verifyQueryMulti_sibs_singleton _ _ _ _ _ _ _ _ har hvq
      have hremBin := queryLoop_siblingsBinary arities har initBuckets heightInfos colWs stage1
        stage2 qOpened .noPreprocessed prepIndices logDegrees zeta logBlowup logGmax logFinal
        betas finalPoly pinning z0 irest s1rest s2rest qrest prows _ hremLen ht
      exact peelStepSibs_bin stepSibs (bitListListLen irest) hlen' hqs hremBin s hs
    | somePreprocessed round =>
      cases prows with
      | nil => exfalso; apply h; simp [queryLoop, hpo]
      | cons rp rpr =>
        have hq : (verifyOneQuery idxBits rS1 rS2 rQ rp (peelStepSibs stepSibs).qSibs arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal 1 betas finalPoly pinning
            z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hpo, hz]
        have ht : (queryLoop irest s1rest s2rest qrest rpr (peelStepSibs stepSibs).rem arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal 1 betas finalPoly pinning
            z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hpo, hz]; split <;> rfl
        obtain ⟨_, _, _, _, hvq⟩ := verifyOneQuery_roll hq
        have hqs := verifyQueryMulti_sibs_singleton _ _ _ _ _ _ _ _ har hvq
        have hremBin := queryLoop_siblingsBinary arities har initBuckets heightInfos colWs stage1
          stage2 qOpened (.somePreprocessed round) prepIndices logDegrees zeta logBlowup logGmax
          logFinal betas finalPoly pinning z0 irest s1rest s2rest qrest rpr _ hremLen ht
        exact peelStepSibs_bin stepSibs (bitListListLen irest) hlen' hqs hremBin s hs

private theorem openedRoundToList_extractStepSibs :
    ∀ steps : CommitPhaseMultiStepList,
      openedRoundToList (extractStepSibs steps) =
        (commitStepListToList steps).map (·.siblingValues)
  | .nil => rfl
  | .cons st rest => by
    simp [extractStepSibs, openedRoundToList, commitStepListToList,
      openedRoundToList_extractStepSibs rest]

private theorem stepsBinaryOk_of_forall :
    ∀ steps : CommitPhaseMultiStepList,
      (∀ st ∈ commitStepListToList steps,
        st.logArity = 1 ∧ siblingsBinaryOk st.siblingValues = true) →
      stepsBinaryOk steps = true
  | .nil, _ => rfl
  | .cons st rest, h => by
    have h1 := h st (by simp [commitStepListToList])
    simp only [stepsBinaryOk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h1.1, h1.2⟩,
      stepsBinaryOk_of_forall rest fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-! ### Bucket heights preservation for `treeDepthOk` -/

private def bucketHeights' : BucketList → List Nat
  | .nil => []
  | .cons b rest => b.height :: bucketHeights' rest

private def rollBucketHeights : RollBucketList → List Nat
  | .nil => []
  | .cons b rest => b.height :: rollBucketHeights rest

private theorem bucketHeights_buildInit (hs : NatList) (ow : ExtGlList) :
    bucketHeights' (buildInitBuckets hs ow) = natListToList hs := by
  induction hs with
  | nil => rfl
  | cons h rest ih => simp [buildInitBuckets, bucketHeights', natListToList, ih]

private theorem bucketHeights_update1 (bs : BucketList) (lh : Nat) (px : U64List) (pz0 cw : ExtGlList)
    (hok : (bucketUpdate1pt bs lh px pz0 cw).ok ≠ 0) :
    bucketHeights' (bucketUpdate1pt bs lh px pz0 cw).buckets = bucketHeights' bs := by
  induction bs with
  | nil => simp [bucketUpdate1pt] at hok
  | cons b rest ih =>
    unfold bucketUpdate1pt at hok ⊢
    by_cases hbh : b.height = lh
    · simp only [hbh, beq_self_eq_true, ↓reduceIte] at hok ⊢
      cases hb : b.openWs with
      | nil => simp [hb] at hok
      | cons w0 ow1 =>
        simp only [hb] at hok ⊢
        by_cases hne : (u64ListLen px != extGlListLen pz0) = true
        · simp [hne] at hok
        · rw [ite_eq_right hne]; simp [bucketHeights', hbh]
    · have hbh' : (b.height == lh) = false := by simpa [beq_iff_eq] using hbh
      simp only [hbh', Bool.false_eq_true, ↓reduceIte] at hok ⊢
      simp only [bucketHeights', ih hok]

private theorem bucketHeights_update2 (bs : BucketList) (lh : Nat) (px : U64List) (pz0 pz1 cw : ExtGlList)
    (hok : (bucketUpdate2pt bs lh px pz0 pz1 cw).ok ≠ 0) :
    bucketHeights' (bucketUpdate2pt bs lh px pz0 pz1 cw).buckets = bucketHeights' bs := by
  induction bs with
  | nil => simp [bucketUpdate2pt] at hok
  | cons b rest ih =>
    unfold bucketUpdate2pt at hok ⊢
    by_cases hbh : b.height = lh
    · simp only [hbh, beq_self_eq_true, ↓reduceIte] at hok ⊢
      cases hb : b.openWs with
      | nil => simp [hb] at hok
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [hb] at hok
        | cons w1 ow2 =>
          simp only [hb] at hok ⊢
          by_cases hne : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1) = true
          · simp [hne] at hok
          · rw [ite_eq_right hne]; simp [bucketHeights', hbh]
    · have hbh' : (b.height == lh) = false := by simpa [beq_iff_eq] using hbh
      simp only [hbh', Bool.false_eq_true, ↓reduceIte] at hok ⊢
      simp only [bucketHeights', ih hok]

private theorem bucketHeights_update3 (bs : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 pz2 cw : ExtGlList)
    (hok : (bucketUpdate3pt bs lh px pz0 pz1 pz2 cw).ok ≠ 0) :
    bucketHeights' (bucketUpdate3pt bs lh px pz0 pz1 pz2 cw).buckets = bucketHeights' bs := by
  induction bs with
  | nil => simp [bucketUpdate3pt] at hok
  | cons b rest ih =>
    unfold bucketUpdate3pt at hok ⊢
    by_cases hbh : b.height = lh
    · simp only [hbh, beq_self_eq_true, ↓reduceIte] at hok ⊢
      cases hb : b.openWs with
      | nil => simp [hb] at hok
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [hb] at hok
        | cons w1 ow2 =>
          cases ow2 with
          | nil => simp [hb] at hok
          | cons w2 ow3 =>
            simp only [hb] at hok ⊢
            by_cases hne : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1 ||
                u64ListLen px != extGlListLen pz2) = true
            · simp [hne] at hok
            · rw [ite_eq_right hne]; simp [bucketHeights', hbh]
    · have hbh' : (b.height == lh) = false := by simpa [beq_iff_eq] using hbh
      simp only [hbh', Bool.false_eq_true, ↓reduceIte] at hok ⊢
      simp only [bucketHeights', ih hok]

private theorem bucketHeights_openBatch3pt :
    ∀ (bs : BucketList) (lb : Nat) (lds : NatList) (rows : U64ListList) (op : OpenedRound)
      (cw : ExtGlList),
      (openBatch3pt bs lb lds rows op cw).ok ≠ 0 →
      bucketHeights' (openBatch3pt bs lb lds rows op cw).buckets = bucketHeights' bs
  | bs, _, .nil, rows, op, _, h => by
    cases rows <;> cases op <;> simp_all [openBatch3pt]
  | bs, lb, .cons ld ldr, rows, op, cw, h => by
    cases rows with
    | nil => cases op <;> simp [openBatch3pt] at h
    | cons px br =>
      cases op with
      | nil => simp [openBatch3pt] at h
      | cons mat opr =>
        cases mat with
        | nil => simp [openBatch3pt] at h
        | cons pz0 m1 =>
          cases m1 with
          | nil => simp [openBatch3pt] at h
          | cons pz1 m2 =>
            cases m2 with
            | nil => simp [openBatch3pt] at h
            | cons pz2 m3 =>
              cases m3 with
              | cons _ _ => simp [openBatch3pt] at h
              | nil =>
                simp only [openBatch3pt] at h ⊢
                split at h
                · exact absurd rfl h
                · rename_i hbu
                  rw [ite_eq_right hbu]
                  exact (bucketHeights_openBatch3pt _ lb ldr br opr cw h).trans
                    (bucketHeights_update3 bs (ld + lb) px pz0 pz1 pz2 cw
                      (by simpa [beq_iff_eq] using hbu))

private theorem bucketHeights_openBatch2pt :
    ∀ (bs : BucketList) (lb : Nat) (lds : NatList) (rows : U64ListList) (op : OpenedRound)
      (cw : ExtGlList),
      (openBatch2pt bs lb lds rows op cw).ok ≠ 0 →
      bucketHeights' (openBatch2pt bs lb lds rows op cw).buckets = bucketHeights' bs
  | bs, _, .nil, rows, op, _, h => by
    cases rows <;> cases op <;> simp_all [openBatch2pt]
  | bs, lb, .cons ld ldr, rows, op, cw, h => by
    cases rows with
    | nil => cases op <;> simp [openBatch2pt] at h
    | cons px br =>
      cases op with
      | nil => simp [openBatch2pt] at h
      | cons mat opr =>
        cases mat with
        | nil => simp [openBatch2pt] at h
        | cons pz0 m1 =>
          cases m1 with
          | nil => simp [openBatch2pt] at h
          | cons pz1 m2 =>
            cases m2 with
            | cons _ _ => simp [openBatch2pt] at h
            | nil =>
              simp only [openBatch2pt] at h ⊢
              split at h
              · exact absurd rfl h
              · rename_i hbu
                rw [ite_eq_right hbu]
                exact (bucketHeights_openBatch2pt _ lb ldr br opr cw h).trans
                  (bucketHeights_update2 bs (ld + lb) px pz0 pz1 cw
                    (by simpa [beq_iff_eq] using hbu))

private theorem bucketHeights_openQuotient :
    ∀ (bs : BucketList) (lb : Nat) (lds : NatList) (rows : U64ListList) (op : OpenedRound)
      (cw : ExtGlList),
      (openQuotient bs lb lds rows op cw).ok ≠ 0 →
      bucketHeights' (openQuotient bs lb lds rows op cw).buckets = bucketHeights' bs
  | bs, _, .nil, rows, op, _, h => by
    cases rows <;> cases op <;> simp_all [openQuotient]
  | bs, lb, .cons ld ldr, rows, op, cw, h => by
    cases rows with
    | nil => cases op <;> simp [openQuotient] at h
    | cons px br =>
      cases op with
      | nil => simp [openQuotient] at h
      | cons mat opr =>
        cases mat with
        | nil => simp [openQuotient] at h
        | cons pz0 m1 =>
          cases m1 with
          | cons _ _ => simp [openQuotient] at h
          | nil =>
            simp only [openQuotient] at h ⊢
            split at h
            · exact absurd rfl h
            · rename_i hbu
              rw [ite_eq_right hbu]
              exact (bucketHeights_openQuotient _ lb ldr br opr cw h).trans
                (bucketHeights_update1 bs (ld + lb) px pz0 cw (by simpa [beq_iff_eq] using hbu))

private theorem bucketHeights_openPrep3pt :
    ∀ (bs : BucketList) (lb : Nat) (lds : NatList) (pis : OptIdxList) (rows : U64ListList)
      (op : OpenedRound) (cw : ExtGlList),
      (openPrep3pt bs lb lds pis rows op cw).ok ≠ 0 →
      bucketHeights' (openPrep3pt bs lb lds pis rows op cw).buckets = bucketHeights' bs
  | bs, _, .nil, pis, rows, op, _, h => by
    cases pis <;> cases rows <;> cases op <;> simp_all [openPrep3pt]
  | bs, lb, .cons ld ldr, pis, rows, op, cw, h => by
    cases pis with
    | nil => simp [openPrep3pt] at h
    | cons pi pir =>
      cases pi with
      | noIdx =>
        simp only [openPrep3pt] at h ⊢
        exact bucketHeights_openPrep3pt bs lb ldr pir rows op cw h
      | someIdx _ =>
        cases rows with
        | nil => cases op <;> simp [openPrep3pt] at h
        | cons px br =>
          cases op with
          | nil => simp [openPrep3pt] at h
          | cons mat opr =>
            cases mat with
            | nil => simp [openPrep3pt] at h
            | cons pz0 m1 =>
              cases m1 with
              | nil => simp [openPrep3pt] at h
              | cons pz1 m2 =>
                cases m2 with
                | nil => simp [openPrep3pt] at h
                | cons pz2 m3 =>
                  cases m3 with
                  | cons _ _ => simp [openPrep3pt] at h
                  | nil =>
                    simp only [openPrep3pt] at h ⊢
                    split at h
                    · exact absurd rfl h
                    · rename_i hbu
                      rw [ite_eq_right hbu]
                      exact (bucketHeights_openPrep3pt _ lb ldr pir br opr cw h).trans
                        (bucketHeights_update3 bs (ld + lb) px pz0 pz1 pz2 cw
                          (by simpa [beq_iff_eq] using hbu))

private theorem rollBucketHeights_finalize (lb : Nat) (zeta : ExtGl) (pinning : Nat) (z0 : ExtGl) :
    ∀ (bs : BucketList) (infos : HeightInfoList) (bits : BitList) (prevH : Nat),
      (finalizeBuckets bs infos bits prevH lb zeta pinning z0).ok ≠ 0 →
      rollBucketHeights (finalizeBuckets bs infos bits prevH lb zeta pinning z0).rollBuckets =
        bucketHeights' bs
  | .nil, .nil, _, _, _ => rfl
  | .nil, .cons _ _, _, _, h => by simp [finalizeBuckets] at h
  | .cons _ _, .nil, _, _, h => by simp [finalizeBuckets] at h
  | .cons b brest, .cons info irest, bits, prevH, h => by
    unfold finalizeBuckets at h ⊢
    dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hdiv
      rw [ite_eq_right hdiv]
      have htail : (finalizeBuckets brest irest (bitListDrop (prevH - b.height) bits) b.height
          lb zeta pinning z0).ok ≠ 0 := by
        intro hz; apply h; simp [hz]
      simp only [rollBucketHeights, bucketHeights',
        rollBucketHeights_finalize lb zeta pinning z0 brest irest _ b.height htail]

private theorem mem_collectHeightsDesc_to_heightsAll :
    ∀ (lds acc : NatList) (lb h : Nat),
      h ∈ natListToList (collectHeightsDesc lds lb acc) →
      h ∈ natListToList acc ∨ h ∈ natListToList (heightsAll lds lb)
  | .nil, acc, _, h, hm => Or.inl hm
  | .cons ld rest, acc, lb, h, hm => by
    unfold collectHeightsDesc at hm
    rcases mem_collectHeightsDesc_to_heightsAll rest (insertHeightDesc acc (ld + lb)) lb h hm with
      h1 | h2
    · have hins : ∀ (xs : NatList) (v : Nat),
          h ∈ natListToList (insertHeightDesc xs v) → h = v ∨ h ∈ natListToList xs := by
        intro xs v
        induction xs with
        | nil => intro hm'; simpa [insertHeightDesc, natListToList] using hm'
        | cons y ys ih =>
          intro hm'
          unfold insertHeightDesc at hm'
          split at hm'
          · exact Or.inr hm'
          · split at hm'
            · simp only [natListToList, List.mem_cons] at hm' ⊢
              exact hm'
            · simp only [natListToList, List.mem_cons] at hm' ⊢
              rcases hm' with rfl | hm'
              · exact Or.inr (Or.inl rfl)
              · rcases ih hm' with rfl | hys
                · exact Or.inl rfl
                · exact Or.inr (Or.inr hys)
      rcases hins acc (ld + lb) h1 with rfl | hacc
      · exact Or.inr (by simp [heightsAll, natListToList])
      · exact Or.inl hacc
    · exact Or.inr (by simp [heightsAll, natListToList, h2])

private theorem verifyOneQuery_logGmax_mem {idxBits : BitList}
    {rowsS1 rowsS2 rowsQ rowsP : U64ListList} {qSibs : ExtGlListList} {arities : NatList}
    {openWs : ExtGlList} {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl} {logBlowup logGmax logFinal maxLogArity : Nat}
    {betas finalPoly : ExtGlList} {z0 : ExtGl}
    (h : (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities
      (buildInitBuckets (collectHeightsDesc logDegrees logBlowup .nil) openWs) heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly 1 z0).ok ≠ 0) :
    logGmax ∈ natListToList (heightsAll logDegrees logBlowup) := by
  unfold verifyOneQuery at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  generalize hb1 : openBatch3pt (buildInitBuckets (collectHeightsDesc logDegrees logBlowup .nil) openWs)
    logBlowup logDegrees rowsS1 stage1 colWs = b1 at h
  by_cases c1 : b1.ok = 0; · simp [c1] at h
  simp only [show (b1.ok == 0) = false by simpa [beq_iff_eq] using c1, Bool.false_eq_true, ↓reduceIte] at h
  generalize hb2 : openBatch2pt b1.buckets logBlowup logDegrees rowsS2 stage2 colWs = b2 at h
  by_cases c2 : b2.ok = 0; · simp [c2] at h
  simp only [show (b2.ok == 0) = false by simpa [beq_iff_eq] using c2, Bool.false_eq_true, ↓reduceIte] at h
  generalize hb3 : openQuotient b2.buckets logBlowup logDegrees rowsQ qOpened colWs = b3 at h
  by_cases c3 : b3.ok = 0; · simp [c3] at h
  simp only [show (b3.ok == 0) = false by simpa [beq_iff_eq] using c3, Bool.false_eq_true, ↓reduceIte] at h
  generalize hb4 : openPrepBatch b3.buckets rowsP prepOpt prepIndices logDegrees logBlowup colWs 1 = b4 at h
  by_cases c4 : b4.ok = 0; · simp [c4] at h
  simp only [show (b4.ok == 0) = false by simpa [beq_iff_eq] using c4, Bool.false_eq_true, ↓reduceIte] at h
  generalize hfin : finalizeBuckets b4.buckets heightInfos idxBits logGmax logBlowup zeta 1 z0 = fin at h
  by_cases c5 : fin.ok = 0; · simp [c5] at h
  simp only [show (fin.ok == 0) = false by simpa [beq_iff_eq] using c5, Bool.false_eq_true, ↓reduceIte] at h
  cases hrb : fin.rollBuckets with
  | nil => simp [hrb] at h
  | cons b0 roRest =>
    simp only [hrb] at h
    by_cases c6 : b0.height = logGmax
    · have hbh : rollBucketHeights fin.rollBuckets =
          natListToList (collectHeightsDesc logDegrees logBlowup .nil) := by
        rw [← hfin, rollBucketHeights_finalize logBlowup zeta 1 z0 b4.buckets heightInfos idxBits
          logGmax (by rwa [hfin])]
        have h4 : bucketHeights' b4.buckets = bucketHeights' b3.buckets := by
          rw [← hb4]
          cases hpo : prepOpt with
          | noPreprocessed => rfl
          | somePreprocessed r =>
            have c4' : (openPrep3pt b3.buckets logBlowup logDegrees prepIndices rowsP r colWs).ok ≠ 0 := by
              rw [← hb4, hpo] at c4
              simpa [openPrepBatch] using c4
            simp only [openPrepBatch, beq_self_eq_true, ↓reduceIte]
            exact bucketHeights_openPrep3pt _ _ _ _ _ _ _ c4'
        rw [h4, ← hb3, bucketHeights_openQuotient _ _ _ _ _ _ (by rwa [hb3]),
          ← hb2, bucketHeights_openBatch2pt _ _ _ _ _ _ (by rwa [hb2]),
          ← hb1, bucketHeights_openBatch3pt _ _ _ _ _ _ (by rwa [hb1]),
          bucketHeights_buildInit]
      have hmemD : logGmax ∈ natListToList (collectHeightsDesc logDegrees logBlowup .nil) := by
        rw [← hbh, hrb, ← c6]; simp [rollBucketHeights]
      rcases mem_collectHeightsDesc_to_heightsAll logDegrees .nil logBlowup logGmax hmemD with
        hnil | hmem
      · simp [natListToList] at hnil
      · exact hmem
    · simp [c6] at h

private theorem queryLoop_logGmax_mem {idxBits : BitList} {irest : BitListList}
    {s1rows s2rows qrows prows : U64List3} {stepSibs : OpenedRound} {arities : NatList}
    {openWs : ExtGlList} {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl} {logBlowup logGmax logFinal maxLogArity : Nat}
    {betas finalPoly : ExtGlList} {z0 : ExtGl}
    (h : (queryLoop (.cons idxBits irest) s1rows s2rows qrows prows stepSibs arities
      (buildInitBuckets (collectHeightsDesc logDegrees logBlowup .nil) openWs) heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly 1 z0).ok ≠ 0) :
    logGmax ∈ natListToList (heightsAll logDegrees logBlowup) := by
  cases s1rows with
  | nil => simp [queryLoop] at h
  | cons rS1 s1rest =>
  cases s2rows with
  | nil => simp [queryLoop] at h
  | cons rS2 s2rest =>
  cases qrows with
  | nil => simp [queryLoop] at h
  | cons rQ qrest =>
  cases hpo : prepOpt with
  | noPreprocessed =>
    have hq : (verifyOneQuery idxBits rS1 rS2 rQ .nil (peelStepSibs stepSibs).qSibs arities
        (buildInitBuckets (collectHeightsDesc logDegrees logBlowup .nil) openWs) heightInfos
        colWs stage1 stage2 qOpened .noPreprocessed prepIndices logDegrees zeta logBlowup logGmax
        logFinal maxLogArity betas finalPoly 1 z0).ok ≠ 0 := by
      intro hz; apply h; simp [queryLoop, hpo, hz]
    exact verifyOneQuery_logGmax_mem hq
  | somePreprocessed round =>
    cases prows with
    | nil => exfalso; apply h; simp [queryLoop, hpo]
    | cons rp rpr =>
      have hq : (verifyOneQuery idxBits rS1 rS2 rQ rp (peelStepSibs stepSibs).qSibs arities
          (buildInitBuckets (collectHeightsDesc logDegrees logBlowup .nil) openWs) heightInfos
          colWs stage1 stage2 qOpened (.somePreprocessed round) prepIndices logDegrees zeta
          logBlowup logGmax logFinal maxLogArity betas finalPoly 1 z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hpo, hz]
      exact verifyOneQuery_logGmax_mem hq

/-- `shardMirrorShapeOk` follows from mirror acceptance and key parameters (`logFinalPolyLen = 0`,
`maxLogArity = 1`, `numQueries ≥ 1`, `pinning = 1`). -/
theorem shardMirrorShapeOk_of_verifyShard {m : SysKey} {k : Key}
    (hrel : SysKeyRel m k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0 pins).ok = 1) :
    shardMirrorShapeOk m p = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0 pins).ok = 1
    from hok)
  obtain ⟨-, -, -, -, hood, -⟩ := verifyShard_ood hok
  obtain ⟨hpinK, -, hfpK, hmaK, -, -, hnqK⟩ := keyOk_params hkey
  have hpin : m.params.pinning = 1 := by rw [hrel.1.2.2.2.2.2.2.2, hpinK]; rfl
  have hfp : m.params.logFinalPolyLen = 0 := by rw [hrel.1.2.2.1, hfpK]
  have hma : m.params.maxLogArity = 1 := by rw [hrel.1.2.2.2.1, hmaK]
  have hnq : 0 < m.params.numQueries := by rw [hrel.1.2.2.2.2.1]; exact hnqK
  obtain ⟨hw1, hw2, hwQ, hwP⟩ := oodLoop_openedWidths _ _ _ _ _ _ _ _ _ _ _ _ _ hood
  set ac := selectActiveCircuits m.circuits p.active
  set ap := selectActivePrep m.prepIndices p.active
  set po := pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
    ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened
  have hpoOk : po.ok = 1 := hsa.pinned_openings_ok
  have hpo1 : (pinnedOpenings 1 z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).ok = 1 := by
    simpa [po, hpin] using hpoOk
  have hpoStage1 : Opened3Widths (keyMainWidths ac.circuits) po.stage1 := by
    change Opened3Widths _ (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).stage1
    rw [hpin]
    unfold pinnedOpenings at hpo1 ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpo1 ⊢
    split at hpo1; · cases hpo1
    · rename_i hpp; rw [ite_eq_right hpp]
      generalize hsp : splitPins ac.circuits ap.prepIndices pins = sp at hpo1 ⊢
      split at hpo1; · cases hpo1
      · rename_i hsp0; rw [ite_eq_right hsp0]
        generalize hs1 : appendPinRows p.stage1Opened sp.mains = s1 at hpo1 ⊢
        split at hpo1; · cases hpo1
        · rename_i hs10; rw [ite_eq_right hs10]
          have h3 := appendPinRows_opened3Widths (keyMainWidths ac.circuits) p.stage1Opened
            sp.mains hw1 (by rw [hs1]; simpa [beq_iff_eq] using hs10)
          rw [hs1] at h3
          cases hpr : p.preprocessedOpened with
          | noPreprocessed =>
            cases hfx : sp.fixeds with
            | nil => exact h3
            | cons _ _ => simp [hpr, hfx] at hpo1
          | somePreprocessed r =>
            simp only [hpr] at hpo1 ⊢
            split at hpo1
            · cases hpo1
            · rename_i hpr0; rw [ite_eq_right hpr0]; exact h3
  have hpoPrep : ∀ r, po.prepOpt = .somePreprocessed r →
      Opened3Widths (keyPrepWidths ac.circuits ap.prepIndices) r := by
    intro r hr
    change (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).prepOpt =
      .somePreprocessed r at hr
    rw [hpin] at hr
    unfold pinnedOpenings at hpo1 hr
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpo1 hr
    split at hpo1; · cases hpo1
    · rename_i hpp; rw [ite_eq_right hpp] at hr
      generalize hsp : splitPins ac.circuits ap.prepIndices pins = sp at hpo1 hr
      split at hpo1; · cases hpo1
      · rename_i hsp0; rw [ite_eq_right hsp0] at hr
        generalize hs1 : appendPinRows p.stage1Opened sp.mains = s1 at hpo1 hr
        split at hpo1; · cases hpo1
        · rename_i hs10; rw [ite_eq_right hs10] at hr
          cases hpr : p.preprocessedOpened with
          | noPreprocessed =>
            cases hfx : sp.fixeds with
            | nil => simp [hpr, hfx] at hr
            | cons _ _ => simp [hpr, hfx] at hpo1
          | somePreprocessed r0 =>
            simp only [hpr] at hpo1 hr hwP
            split at hpo1
            · cases hpo1
            · rename_i hpr0
              rw [ite_eq_right hpr0] at hr
              cases hr
              exact appendPinRows_opened3Widths _ r0 sp.fixeds hwP
                (by simpa [beq_iff_eq] using hpr0)
  have hpcs := hsa.pcs_accepted
  have hraw := hpcs.raw_accepted
  rw [hpin, hfp, hma] at hraw
  unfold pcsFriVerify at hraw
  dsimp only at hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨hstepLen, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  cases hio : p.openingProof.inputOpenings with
  | nil => simp [hio] at hraw
  | cons boS1 io1 =>
  cases io1 with
  | nil => simp [hio] at hraw
  | cons boS2 io2 =>
  cases io2 with
  | nil => simp [hio] at hraw
  | cons boQ io3 =>
  simp only [hio] at hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨-, hraw⟩ := ite_one_nat hraw
  obtain ⟨hpck, hraw⟩ := ite_one_nat hraw
  obtain ⟨hqloop, hcomm⟩ := ite_one_nat hraw
  have hqloopNe := hqloop
  simp only [beq_iff_eq] at hqloopNe
  have hstepBin := verifyCommitMulti_binary _ _ _ _ _ hcomm
  have harAll1 : ∀ a ∈ natListToList (extractStepArities p.openingProof.commitPhaseOpenings),
      a = 1 := by
    intro a ha
    have hmap : natListToList (extractStepArities p.openingProof.commitPhaseOpenings) =
        (commitStepListToList p.openingProof.commitPhaseOpenings).map (·.logArity) := by
      clear hstepBin
      induction p.openingProof.commitPhaseOpenings with
      | nil => rfl
      | cons st rest ih => simp [extractStepArities, natListToList, commitStepListToList, ih]
    rw [hmap] at ha
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp ha
    exact (hstepBin st hst).1
  have hsibBin := queryLoop_siblingsBinary _ harAll1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun s hs => by
      rw [openedRoundToList_extractStepSibs] at hs
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hs
      exact (hstepBin st hst).2)
    hqloopNe
  have hstepsOk : stepsBinaryOk p.openingProof.commitPhaseOpenings = true := by
    refine stepsBinaryOk_of_forall _ fun st hst => ⟨(hstepBin st hst).1, ?_⟩
    exact hsibBin st.siblingValues (by
      rw [openedRoundToList_extractStepSibs]
      exact List.mem_map.mpr ⟨st, hst, rfl⟩)
  have hfold : foldScheduleOk m.params.maxLogArity p.openingProof = true := by
    rw [hma]
    simp only [foldScheduleOk, proofNumRounds, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨trivial, hpcs.commitOpen_count⟩, hstepsOk⟩
  have hfin : finalPolyConstOk m.params.logFinalPolyLen p.openingProof = true := by
    rw [hfp]
    simp only [finalPolyConstOk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨trivial, by simpa [hfp] using hpcs.finalPoly_len⟩
  have hpoEq : pinnedOpenings 1 z0 p.logDegrees m.params.logBlowup ac.circuits ap.prepIndices pins
      p.stage1Opened p.preprocessedOpened = po := by
    simp [po, hpin]
  have hdepth : treeDepthOk p.logDegrees m.params.logBlowup p.openingProof = true := by
    unfold treeDepthOk depthOk
    rw [beq_iff_eq]
    have hlogGmax : sumNatList (extractStepArities p.openingProof.commitPhaseOpenings) +
        (m.params.logBlowup + 0) = proofNumRounds p.openingProof + m.params.logBlowup := by
      have := logGmax_of_shape (logBlowup := m.params.logBlowup) hfold hfin
      simpa [hfp] using this
    apply Nat.le_antisymm
    · apply foldr_max_le
      intro h hm
      rw [natListToList_heightsAll] at hm
      obtain ⟨ld, hld, rfl⟩ := List.mem_map.mp hm
      have hfit := hpcs.heights_fit ld (natInList_of_mem' hld)
      rw [hfp] at hfit
      omega
    · apply le_foldr_max
      rw [← hlogGmax]
      cases hnq' : m.params.numQueries with
      | zero => omega
      | succ n' =>
        simp only [hnq', sampleQueryIndices] at hqloopNe
        exact queryLoop_logGmax_mem hqloopNe
  have hwidths : inputWidthsOk (keyMainWidths ac.circuits) (keyStage2Widths ac.circuits)
      (keyQuotientWidths ac.circuits) (keyPrepWidths ac.circuits ap.prepIndices)
      p.openingProof.inputOpenings = true := by
    rw [hpoEq] at hqloopNe hpck
    obtain ⟨hrw1, hrw2, hrwQ, hrwP⟩ := queryLoop_rowWidths _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hpoStage1 hw2 hwQ hpoPrep _ _ _ _ _ _ hqloopNe
    rw [hio]
    cases hpo' : po.prepOpt with
    | noPreprocessed =>
      cases io3 with
      | nil => simp [inputWidthsOk, hrw1, hrw2, hrwQ]
      | cons _ _ => simp [hpo'] at hpck
    | somePreprocessed round =>
      cases io3 with
      | nil => simp [hpo'] at hpck
      | cons boP io4 =>
        cases io4 with
        | nil =>
          have h4 := hrwP round hpo'
          simp only [hpo'] at h4
          simp [inputWidthsOk, hrw1, hrw2, hrwQ, h4]
        | cons _ _ => simp [hpo'] at hpck
  unfold shardMirrorShapeOk mirrorShapeOk
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hwidths, hdepth⟩, hfin⟩, hfold⟩

/-! ## Section 5: Pinning point (`Stark.pinningPointOk`) -/

private theorem pinningPointOk_of_pinnedOpenings {z0 : ExtGl} {lds : NatList} {lb : Nat}
    {acirc : SysCircuitList} {aprep : OptIdxList} {pins : ExtGlListList}
    {stage1 : OpenedRound} {prepOpt : PreprocessedOpt}
    (hok : (pinnedOpenings 1 z0 lds lb acirc aprep pins stage1 prepOpt).ok = 1) :
    CompressWrapPure.pinningPointOk z0 lds lb = 1 := by
  unfold pinnedOpenings at hok
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
  split at hok
  · cases hok
  · rename_i hne
    have h01 : CompressWrapPure.pinningPointOk z0 lds lb = 0 ∨
        CompressWrapPure.pinningPointOk z0 lds lb = 1 := by
      unfold CompressWrapPure.pinningPointOk
      split
      · exact Or.inl rfl
      · generalize collectHeightsDesc lds 0 .nil = hs
        induction hs with
        | nil => exact Or.inr rfl
        | cons k rest ih =>
          unfold pinningHeightsOk
          split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · exact ih
    exact h01.resolve_left (by simpa [beq_iff_eq] using hne)

/-! ## Section 6: Deriving `restDerivedBQ (fun _ => 0)` from mirror acceptance and stream guards -/

/-- **Complete derivation of `restDerivedBQ (fun _ => 0)`**: mirror root acceptance, 40-bit stream
guards (`VerifierEntries.streamsFit`), and key checks (`decodeKey`, `Pinned.keyOk`,
`FixedTables.programKeyBoundsOk`) imply every per-batch and per-shard obligation of
`restDerivedBQ (fun _ => 0)`. -/
theorem restDerivedBQ_weak_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hfit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    restDerivedBQ (fun _ => 0) kb pb k = true := by
  obtain ⟨hpin, -, S, hS, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hba1 hvb
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨-, hbeq⟩ := batchChallenges_pinned hp1 hbch
  have hbch' := hbch
  rw [hbeq] at hbch'
  have hfirst := TranscriptBuffers.firstSize_of_streamsFit hk hS ha hfit
  have hpinned := TranscriptBuffers.pinnedSize_of_streamsFit hk hS ha hfit
  obtain ⟨hz0, -, -, hch⟩ := pinnedFiatShamir_of_bytes kb pb hk hS hsys1 hba1 hrelB
    hfirst hpinned hbch'
  rw [← hbeq] at hch hz0
  have hch2 : ChallengerRel
      { input := (batchChallenges (readSystem (ofBytes kb.data.toList)).val
          (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
          (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
          (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).input, output := .nil }
      (lcOf (v6BatchInit k) S a).2.2 := by
    unfold lcOf zOf; exact hch
  have hz0' : ExtRel (batchChallenges (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      (readBatchProof 1 (ofBytes pb.data.toList)).val.messages
      (readBatchProof 1 (ofBytes pb.data.toList)).val.pinned).z0 (zOf (v6BatchInit k) S a).1 := by
    unfold zOf; exact hz0
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := by
    intro c hc
    have htr0 := readSystem_trailer (ofBytes kb.data.toList) hsys1
    rw [hc] at htr0
    exact rankedCount_of_trailerOk htr0
  have hbytesAll := readBatchProof_bytesOk hba1
  have htb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true := by
    unfold Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk at hbounds
    simp only [hk, hS] at hbounds
    exact hbounds
  unfold restDerivedBQ
  rw [ha, hS]
  unfold restDerivedAtBQ
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  have hlenEq : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length =
      a.batch.proofs.size := by
    rw [hrelB.1.2.2.length_eq, Array.length_toList]
  refine ⟨⟨⟨hfirst, hpinned⟩, hlenEq⟩, fun i hi => ?_⟩
  have hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some ((shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]'hi) :=
    List.getElem?_eq_getElem hi
  set p := (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]'hi
  obtain ⟨P, hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP : a.batch.proofs[i]? = some P := by
    rw [← Array.getElem?_toList]; exact hP1
  simp only [hp, hP]
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hi
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  have hsh : i < 2 ^ 32 := by
    have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
    omega
  have hbuf : (challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size
      ≤ 1024 * 2 ^ 64 :=
    TranscriptBuffers.shardSize_of_streamsFit i hk hS ha (Array.mem_of_getElem? hP) hfit
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_root hacc hk hkey ha hS i p P hp hP
  have hshape : Stark.shapeOkWith (fun _ => 0) S P = true :=
    shapeOkWeak_of_verifyShard hrel hS (decodeKey_check hk) hkey hrank htr hok hPrel hfa
  have hcount : (activeIndices P.active).length ≤ P.logDegrees.size := by
    unfold Stark.shapeOkWith at hshape
    simp only [Bool.and_eq_true, beq_iff_eq] at hshape
    omega
  have hzeta : zetaOk P (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta = true :=
    zetaOk_of_verifyShard hok hPrel hch2 hsh hbuf hcount
  have hpp : Cryptix.CertiFRI.Stark.pinningPointOk S.fri.logBlowup P (zOf (v6BatchInit k) S a).1 = true := by
    have hsa := verifyShard_core_sound (show (verifyShard _ _ _ _ _ _ _ _ _).ok = 1 from hok)
    have hpo1 := hsa.pinned_openings_ok
    rw [hp1] at hpo1
    have hlbEq : S.fri.logBlowup = (readSystem (ofBytes kb.data.toList)).val.params.logBlowup := by
      rw [toPinnedSystem_fri hS, hrel.1.1]; rfl
    rw [hlbEq]
    exact pinningPointOk_bridge hz0' (lrel_eq hPrel.2.2.2.2.2.1) hcount
      (pinningPointOk_of_pinnedOpenings hpo1)
  have hmshape : shardMirrorShapeOk (readSystem (ofBytes kb.data.toList)).val p = true :=
    shardMirrorShapeOk_of_verifyShard hrel hkey hok
  have hmemp : p ∈ shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs :=
    List.mem_of_getElem? hp
  obtain ⟨hwit, hopen⟩ := hbytesAll p hmemp
  have htc : tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true :=
    tensorCap_of_bounds hacc hk hkey ha hS htb hp hP hshape
  have hpcsBuf : pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
      (shardClaims k S a i P) P.openingProof = true :=
    TranscriptBuffers.pcsBufferOk_of_streamsFit hk hS ha hP hfit hshape hfixed hpins htc
  unfold shardCoreBQ
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hbuf, hshape⟩, hzeta⟩, hpp⟩, hmshape⟩, hwit⟩, hpcsBuf⟩, hopen⟩

/-! ## Section 7: Headlines -/

theorem canonicalBytes_ofBytes (bs : List UInt8) :
    VerifierEntries.canonicalBytes (ofBytes bs) := by
  induction bs with
  | nil => trivial
  | cons b rest ih => exact ⟨b.toNat_lt, ih⟩

theorem streamFits_ofBytes_of_lt {bs : List UInt8} (h : bs.length < 2 ^ 40) :
    VerifierEntries.streamFits (ofBytes bs) VerifierEntries.streamLimit = true :=
  VerifierEntries.streamFits_of_len_lt (by simpa [byteListLen_ofBytes] using h)
    (canonicalBytes_ofBytes bs)

/-- **Compiled recursive verifier to CertiFRI's weak pinned verifier.**
If `VerifierEntries.verifyRecursive` accepts the serialized key, claims, and proof bytes under
the public digests `sysDig` and `claimDig`, the three byte streams satisfy the 40-bit length
bound (`VerifierEntries.streamsFit`, enforced at compiled `StarkIO` ingress by the 1-row
`checkU32` length guard), the claims pass the single-claim consumer bound `claimsAtMostOneOk`,
and the key passes `decodeKey`, `Pinned.keyOk`, and `FixedTables.programKeyBoundsOk`, then:
1. CertiFRI's weak pinned byte verifier `Pinned.verifyBatchBytesPinnedWeak kb cb pb` accepts;
2. `sysDig` and `claimDig` are the mirror's packed BLAKE3 digests of `kb` and `cb`;
3. `packDigest8V05 (AddressV05.blake3Pure kb)` and `packDigest8V05 (AddressV05.blake3Pure cb)` match
   `digest8OfWords sysDig` and `digest8OfWords claimDig`. -/
theorem verifyBatchBytesPinnedWeak_of_verifyRecursive
    {sysDig claimDig : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : VerifierEntries.verifyRecursive sysDig claimDig
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hfit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sysDig ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = claimDig ∧
      packDigest8V05 (AddressV05.blake3Pure kb) = digest8OfWords sysDig ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = digest8OfWords claimDig := by
  have hentry := (VerifierEntries.verifyRecursive_accepts _ _ _ _ _).mp hacc
  obtain ⟨hsd, hcd, -⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.mp hentry
  have hroot := recursionEntry_mirrorAccepts hentry
  have hrest := restDerivedBQ_weak_of_root hroot hfit hk hkey hbounds
  have hstrict : verifyRootBytesStrictDerivedWeak 0 0 0 0 0 0 0 0
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w0
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w1
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w2
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w3
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w4
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w5
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w6
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w7
      kb cb pb = true := by
    simp only [verifyRootBytesStrictDerivedWeak, verifyRootBytesStrictDerivedQ, hk, hroot, hone,
      hrest, beq_self_eq_true, Bool.and_self]
  have hfit' := hfit
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hfit'
  have hks : kb.size < 2 ^ 64 := by
    have h1 := ((VerifierEntries.inputFits_iff _).mp hfit'.1.1).1
    simp only [byteListLen_ofBytes, Array.length_toList] at h1
    change kb.data.size < 2 ^ 64
    omega
  have hcs : cb.size < 2 ^ 64 := by
    have h2 := ((VerifierEntries.inputFits_iff _).mp hfit'.1.2).1
    simp only [byteListLen_ofBytes, Array.length_toList] at h2
    change cb.data.size < 2 ^ 64
    omega
  obtain ⟨hpd1, hpd2⟩ := recursionEntry_digests hentry hks hcs
  exact ⟨verifyBatchBytesPinnedWeak_of_strictDerived hstrict hk hkey hunseg hwt hbounds, hsd, hcd, hpd1, hpd2⟩

/-- Consumer-claim variant of `verifyBatchBytesPinnedWeak_of_verifyRecursive` taking
`AggregatePure.aggrOnlyClaim` and `KeyBounds.claimLenOk` in place of `claimsAtMostOneOk`. -/
theorem verifyBatchBytesPinnedWeak_of_verifyRecursive_onlyClaim
    {sysDig claimDig : Digest32Words} {kb cb pb : ByteArray} {k : Key} {len : Nat}
    (hacc : VerifierEntries.verifyRecursive sysDig claimDig
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hfit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = true)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sysDig ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = claimDig ∧
      packDigest8V05 (AddressV05.blake3Pure kb) = digest8OfWords sysDig ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = digest8OfWords claimDig := by
  have hentry := (VerifierEntries.verifyRecursive_accepts _ _ _ _ _).mp hacc
  obtain ⟨hrel, -, -, -⟩ := verifyRootBytesWithFloor_decoders (recursionEntry_mirrorAccepts hentry) hk
  exact verifyBatchBytesPinnedWeak_of_verifyRecursive hacc hfit
    (claimsAtMostOneOk_of_onlyClaim hrel hone hlen hclaim) hk hkey hunseg hwt hbounds

/-- Aggregator-child variant with `restDerivedBQ` eliminated: `aggrVerifyChildBytes`,
`VerifierEntries.streamsFit`, the one-claim check, and the key checks give
`Pinned.verifyBatchBytesPinnedWeak`. -/
theorem verifyBatchBytesPinnedWeak_of_aggrChild_streamsFit {dV dA : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {len : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List kb.data.toList)
      (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1)
    (hfit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = true)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true := by
  obtain ⟨kind, hchild⟩ := hacc
  have hchild' : aggrVerifyChildBytes kind dV dA (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
    simpa only [← ofBytes_eq_ofUInt8List] using hchild
  rw [aggrVerifyChildBytes_eq_entry] at hchild'
  have hroot := recursionEntry_mirrorAccepts hchild'
  have hrest := restDerivedBQ_weak_of_root hroot hfit hk hkey hbounds
  exact verifyBatchBytesPinnedWeak_of_childAccepted ⟨kind, hchild⟩ hone hlen hk hkey hunseg hwt hbounds
    hclaim hrest

end WireBridge

namespace WireBridge.MirrorFixture

open StarkWire CompressWrapPure

/-! ## Non-vacuity

On all three real pinned fixtures (`grouped_prep`, `memseg_two_shard`, `prep_first`), every
hypothesis of `verifyBatchBytesPinnedWeak_of_verifyRecursive` holds jointly, and mutating a
claimed value is rejected. -/

def recursiveClosedHypotheses (f : Fixture) : Bool :=
  let kb := ofBytes f.key.data.toList
  let cb := ofBytes f.claims.data.toList
  let pb := ofBytes f.proof.data.toList
  let sd := packDigest (blake3HashBytes kb)
  let cd := packDigest (blake3HashBytes cb)
  (VerifierEntries.verifyRecursive sd cd kb cb pb == 1)
    && (claimsAtMostOneOk (readSystem kb).val (readClaims cb).val == 1)
    && match Cryptix.CertiFRI.P3.Wire.decodeKey f.key with
      | some k => Ix.Cert.MultiStark.Pinned.keyOk k && WireBridge.keyRowWeightsMirrorOk k
      | none => false
    && Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk f.key

#guard fixtures.all recursiveClosedHypotheses

#guard fixtures.all fun f => !recursiveClosedHypotheses (changedPin f)

end WireBridge.MirrorFixture

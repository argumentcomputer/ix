import IxCCAiur.Compression.WireBridge.RecursiveClosed
import IxCCAiur.Compression.WireBridge.TranscriptBuffers
import IxCCAiur.Compression.WireBridge.StrictDerived
import IxCCAiur.Compression.WireBridge.ChildWeak
import IxCCAiur.Compression.VerifierEntries

/-! # Row 11 Challenger-Buffer Bounds (`WireBridge.Row11BufferBound`)

Formal closure of **Row 11** of `docs/deployed-verifier-gaps.md`: the four CertiFRI BLAKE3
challenger-buffer bounds (`≤ 1024 · 2^64` bytes):

1. **Batch initialization + preamble buffer** (`RunnableChecksQ.firstSize`, `restDerivedAtBQ` #1):
   `(challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64`
2. **Pinned-values buffer** (`RunnableChecksQ.pinnedSize`, `restDerivedAtBQ` #2):
   `(challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2 (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64`
3. **Per-shard commitment + accumulators buffer** (`RunnableShardQ.bufSize`, `shardCoreBQ` #1):
   `(challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size ≤ 1024 * 2 ^ 64`
4. **Per-shard PCS opening transcript buffer** (`pcsBufferOk`, `shardCoreBQ` #7):
   `pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri (shardClaims k S a i P) P.openingProof = true`

## Main results

1. **Sharp wire-size linear bounds (up to `2^64` bytes, strictly stronger than `< 2^40`):**
   Every decoded batch satisfies all four Row-11 buffer bounds linearly in `kb.size` and `pb.size`:
   - `firstSize ≤ 270 + 224 * kb.size + 32 * pb.size`,
   - `pinnedSize ≤ 270 + 224 * kb.size + 64 * pb.size`,
   - `shardBufSize ≤ 398 + 224 * kb.size + 96 * pb.size`,
   - `pcsBufSize ≤ 766 + 792 * 2^32 + 224 * kb.size + 97 * pb.size` (under `widthsUniform` and
     `tensorCapOk`).
   Hence **any** `kb.size ≤ 2^64 ∧ pb.size ≤ 2^64` unconditionally discharges all four Row-11
   predicates (`Row11BuffersOk.of_wireSizes`, `Row11BuffersOk.of_root_wireSizes`).

2. **Two concrete discharge paths:**
   - **`VerifierEntries` 40-bit stream guards (`< 2^40`):** `VerifierEntries.streamsFit` and
     `VerifierEntries.aggrStreamsFit` imply `kb.size < 2^40 ∧ pb.size < 2^40`, hence `≤ 2^64`
     and `Row11BuffersOk` (`Row11BuffersOk.of_streamsFit`,
     `Row11BuffersOk.of_aggrStreamsFit_child0`, `Row11BuffersOk.of_aggrStreamsFit_child1`).
   - **Aiur trace-height & row-budget bounds (`rows ≤ 2^30`, `rows ≤ MAX_BATCH_ROWS = 2^39`):**
     - Any Goldilocks Aiur trace passing `Pinned.keyOk` has `maxLogDegree = 32 - logBlowup`
       (`≤ 31`, and `≤ 30` for standard `logBlowup ≥ 2`), giving at most `2^30` rows per trace
       (`traceRows_le_2p30_of_keyOk`). Reading at most 8 bytes per word-step (`StarkIO::read_byte_stream`
       yields `len ≤ 8 * rows + 7`) or 1 byte per `Lists` memory row (`len ≤ rows`) bounds the
       stream by `8 * 2^30 + 7 = 2^33 + 7 < 2^40`, which **even satisfies `VerifierEntries.streamFits`**
       (`streamFits_of_traceRows_le_2p30`).
     - Across a full multi-shard batch, `Pinned.batchRowsOk` (proved from mirror acceptance +
       `keyOk`) enforces `rows ≤ MAX_BATCH_ROWS = 2^39`, so `StarkIO::read_byte_stream` reads at
       most `8 * 2^39 + 7 = 2^42 + 7` bytes (`≤ 2^64`). Even though `2^42 + 7 > 2^40` (outside
       `VerifierEntries.streamLimit`), it still discharges all four Row-11 bounds with over 22 bits
       of margin (`Row11BuffersOk.of_root_rowBound`).

3. **Direct bridge into `restDerivedBQ (fun _ => 0)`, `StrictEntry`/`StrictDerived`, and `ChildWeak`:**
   - `restDerivedBQ_weak_of_root_wireSizes`: derives the full `restDerivedBQ (fun _ => 0) kb pb k = true`
     from mirror acceptance + key checks + `kb.size ≤ 2^64 ∧ pb.size ≤ 2^64` (NO `< 2^40`
     `streamsFit` guard required!).
   - `verifyBatchBytesPinnedWeak_of_childAccepted_wireSizes`,
     `verifyBatchBytesPinnedWeak_of_childAccepted_rowBound`, and
     `verifyBatchBytesPinnedWeak_of_childAccepted_traceHeight`: directly discharge the
     `hrest : restDerivedBQ (fun _ => 0) kb pb k = true` hypothesis of
     `ChildWeak.verifyBatchBytesPinnedWeak_of_childAccepted` from wire sizes, `MAX_BATCH_ROWS`
     (`2^39`), or single-trace `logDegree ≤ 30` (`2^30`)!
   - `verifyBatchBytesPinnedWeak_of_strictRoot_wireSizes` and
     `verifyBatchBytesPinnedWeak_of_verifyRecursive_rowBound`: direct bridges to
     `StrictDerived` and `VerifierEntries.verifyRecursive`.
-/

set_option autoImplicit false

namespace WireBridge.Row11

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding
open Ix.Cert.MultiStark (MAX_BATCH_ROWS)

/-! ## Section 1: Exact Row-11 Constants & Predicate Bundle -/

/-- CertiFRI's BLAKE3 chunk-counter buffer bound (`1024 · 2^64 = 2^74` bytes). -/
abbrev blake3BufferLimit : Nat := 1024 * 2 ^ 64

/-- Sufficient wire byte-length cap (`2^64` bytes) under which all four Row-11 challenger-buffer
bounds hold unconditionally. Strictly subsumes both `VerifierEntries.streamLimit` (`< 2^40`)
and `StarkIO::read_byte_stream` at `MAX_BATCH_ROWS = 2^39` (`8 · 2^39 + 7 = 2^42 + 7`). -/
abbrev wireSizeCap : Nat := 2 ^ 64

/-- Exact bundle of the **four Row-11 challenger-buffer predicates** (`docs/deployed-verifier-gaps.md`
Row 11), matching `RunnableChecksQ.firstSize`, `RunnableChecksQ.pinnedSize`,
`RunnableShardQ.bufSize`, and `pcsBufferOk` (`StrictDerived.shardCoreBQ` #7) verbatim. -/
structure Row11BuffersOk (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch) : Prop where
  /-- Predicate 1 (`RunnableChecksQ.firstSize`, `restDerivedAtBQ` conjunct 1). -/
  firstSize :
    (challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ blake3BufferLimit
  /-- Predicate 2 (`RunnableChecksQ.pinnedSize`, `restDerivedAtBQ` conjunct 2). -/
  pinnedSize :
    (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ blake3BufferLimit
  /-- Predicate 3 (`RunnableShardQ.bufSize`, `shardCoreBQ` conjunct 1). -/
  shardBufSize : ∀ (i : Nat) (P : Wire.ShardProof),
    a.batch.proofs[i]? = some P →
    (challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size
      ≤ blake3BufferLimit
  /-- Predicate 4 (`pcsBufferOk`, `shardCoreBQ` conjunct 7). -/
  pcsBufOk : ∀ (i : Nat) (P : Wire.ShardProof),
    a.batch.proofs[i]? = some P →
    pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
      (shardClaims k S a i P) P.openingProof = true

/-! ## Section 2: Sharp Linear Wire-Size Bounds for All 4 Buffers -/

private theorem encLE_length (k n : Nat) : (encLE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [encLE, ih]

private theorem encVec_length {α : Type} (enc : α → List UInt8) (xs : Array α) :
    (encVec enc xs).length = 8 + (xs.toList.flatMap enc).length := by
  simp [encVec, encU64, encMany, encLE_length]

private theorem flatMap_length_ge_mul {α β : Type} {enc : α → List β} {c : Nat}
    (h : ∀ x, c ≤ (enc x).length) (xs : List α) :
    c * xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.mul_succ]
    have ha := h a
    omega

private theorem encExt3_length (e : GoldilocksExt3) : (encExt3 e).length = 24 := by
  simp [encExt3, encFelt, encU64, encLE_length]

private theorem encMember_le_flatMap {α β : Type} (enc : α → List β) {x : α} (l : List α)
    (hx : x ∈ l) : (enc x).length ≤ (l.flatMap enc).length := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    simp only [List.mem_cons] at hx
    simp only [List.flatMap_cons, List.length_append]
    rcases hx with rfl | hx
    · omega
    · have := ih hx; omega

/-- The serialized final polynomial (`24` bytes per cubic-extension coefficient) fits inside the
serialized shard proof, hence inside the full batch proof `pb`. -/
theorem finalPoly_bytes_le_wire {pb : ByteArray} {a : PinnedBatch} {P : Wire.ShardProof}
    (ha : decodeBatchPinned pb = some a) (hP : P ∈ a.batch.proofs) :
    24 * P.openingProof.finalPoly.size ≤ pb.size := by
  have hfp : 24 * P.openingProof.finalPoly.size ≤ (encVec encExt3 P.openingProof.finalPoly).length := by
    have hmul := flatMap_length_ge_mul (enc := encExt3) (c := 24)
      (fun e => by rw [encExt3_length]) P.openingProof.finalPoly.toList
    simp only [Array.length_toList] at hmul
    rw [encVec_length]
    omega
  have hsh : (encVec encExt3 P.openingProof.finalPoly).length ≤
      (encShardProofWith encPrunedPaths P).length := by
    simp only [encShardProofWith, encFriProofWith, List.length_append]
    omega
  have hmem := encMember_le_flatMap (encShardProofWith encPrunedPaths) a.batch.proofs.toList
    (by simpa using hP)
  have hbytes := TranscriptBuffers.pinnedBytesOfDecode ha
  rw [← hbytes]
  change _ ≤ (encPinnedBatch a).toArray.size
  simp only [List.size_toArray, encPinnedBatch, encBatch, encBatchWith, List.length_append,
    encVec_length]
  omega

private theorem sampleByte_input_size (s : Cryptix.CertiFRI.P3.ChallengerState) {m : Nat} (hm : 32 ≤ m)
    (hs : s.input.size ≤ m) :
    (s.sampleByte (blake3Transcript .v6Batch)).2.input.size ≤ m := by
  unfold ChallengerState.sampleByte
  split
  · exact hs
  · dsimp only; split <;> simpa only [blake3Transcript, digest_toBytes_size] using hm

private theorem sampleBytes_input_size (count : Nat) (shift acc : UInt64)
    (s : Cryptix.CertiFRI.P3.ChallengerState) {m : Nat} (hm : 32 ≤ m) (hs : s.input.size ≤ m) :
    (ChallengerState.sampleBytes (blake3Transcript .v6Batch) count shift acc s).2.input.size ≤ m := by
  induction count generalizing shift acc s with
  | zero => exact hs
  | succ n ih => exact ih _ _ _ (sampleByte_input_size s hm hs)

private theorem sampleBase_input_size (fuel : Nat) {s t : Cryptix.CertiFRI.P3.ChallengerState}
    {x : Goldilocks} {m : Nat} (hm : 32 ≤ m) (hs : s.input.size ≤ m)
    (h : ChallengerState.sampleBaseWith (blake3Transcript .v6Batch) fuel s = some (x, t)) :
    t.input.size ≤ m := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ f ih =>
    simp only [ChallengerState.sampleBaseWith] at h
    split at h
    · contradiction
    · split at h
      · cases h
        exact sampleBytes_input_size 8 0 0 _ hm hs
      · exact ih (sampleBytes_input_size 8 0 0 _ hm hs) h

private theorem sampleExt_input_size (s : Cryptix.CertiFRI.P3.ChallengerState) {m : Nat} (hm : 32 ≤ m)
    (hs : s.input.size ≤ m) :
    (challenger3V6Batch.sampleExt s).2.input.size ≤ m := by
  change (ChallengerState.sampleExt3 (blake3Transcript .v6Batch) s).2.input.size ≤ m
  unfold ChallengerState.sampleExt3
  split
  · rename_i res h
    rcases res with ⟨x, t⟩
    simp only [ChallengerState.sampleExt3?] at h
    split at h
    · contradiction
    · next a s1 h1 =>
      have h1s := sampleBase_input_size ChallengerState.rejectionFuel hm hs h1
      split at h
      · contradiction
      · next b s2 h2 =>
        have h2s := sampleBase_input_size ChallengerState.rejectionFuel hm h1s h2
        split at h
        · contradiction
        · next c s3 h3 =>
          cases h
          exact sampleBase_input_size ChallengerState.rejectionFuel hm h2s h3
  · exact hs

private theorem observe_digest_input_size (s : Cryptix.CertiFRI.P3.ChallengerState) (d : Digest) :
    (challenger3V6Batch.observe s (.digest d)).input.size = s.input.size + 32 := by
  change (s.observe3 (.digest d)).input.size = _
  rw [observe3_eq, ChallengerState.observeBytes, ByteArray.size_append, obs3Bytes_size]
  rfl

private theorem observeAll_ext_input_size (s : Cryptix.CertiFRI.P3.ChallengerState)
    (xs : List GoldilocksExt3) :
    (challenger3V6Batch.observeAll s (xs.map Observation.ext)).input.size =
      s.input.size + 24 * xs.length := by
  induction xs generalizing s with
  | nil => simp [Challenger.observeAll]
  | cons x rest ih =>
    change (challenger3V6Batch.observeAll (s.observe3 (.ext x)) (rest.map Observation.ext)).input.size = _
    rw [ih]
    have hx : (s.observe3 (.ext x)).input.size = s.input.size + 24 := by
      rw [observe3_eq, ChallengerState.observeBytes, ByteArray.size_append, obs3Bytes_size]
      rfl
    rw [hx]
    simp only [List.length_cons]
    omega

private theorem mainState_input_size (P : Wire.ShardProof) (s : Cryptix.CertiFRI.P3.ChallengerState)
    {m : Nat} (hm : 32 ≤ m)
    (hs : (challenger3V6Batch.observeAll s (secondMessage P)).input.size ≤ m) :
    (mainChallenges challenger3V6Batch s P).state.input.size ≤ m + 32 := by
  have halpha : (challenger3V6Batch.sampleExt
      (challenger3V6Batch.observeAll s (secondMessage P))).2.input.size ≤ m :=
    sampleExt_input_size _ hm hs
  apply sampleExt_input_size _ (by omega)
  rw [observe_digest_input_size]
  omega

/-- **Exact linear wire-size bound for Buffer 4 (PCS opening transcript)**:
under `widthsUniform` and `tensorCapOk`, the full PCS buffer expression (state + claimed values +
final polynomial + folding rounds + 80) is bounded linearly in `kb.size` and `pb.size` with
coefficients `224` and `97`. -/
theorem pcsBufSize_le_wire {kb pb : ByteArray} {k : Key} {S : System Goldilocks Digest}
    {a : PinnedBatch} {P : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned pb = some a) (hP : P ∈ a.batch.proofs)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (hw : widthsUniform claims = true)
    (ht : tensorCapOk S.fri (claimShape claims) = true) :
    (challenger3V6Batch.observeAll (mainChallenges challenger3V6Batch (shardState k S a i) P).state
        ((claimValues claims).toList.map Observation.ext)).input.size +
      24 * P.openingProof.finalPoly.size + 8 * numRounds S.fri (claimShape claims) + 80 ≤
      766 + 792 * 2 ^ 32 + 224 * kb.size + 97 * pb.size := by
  have hsh : (challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size ≤
      398 + 224 * kb.size + 96 * pb.size :=
    TranscriptBuffers.shardSize_le_wire i hk hs ha hP
  have hstate := mainState_input_size P (shardState k S a i)
    (m := 398 + 224 * kb.size + 96 * pb.size) (by omega) hsh
  have hobs := observeAll_ext_input_size
    (mainChallenges challenger3V6Batch (shardState k S a i) P).state (claimValues claims).toList
  have hcv := TranscriptBuffers.claimValuesSize_of_tensorCap hw ht
  have hfp := finalPoly_bytes_le_wire ha hP
  have hheight : logMaxHeight S.fri.logBlowup (claimShape claims) ≤ 32 := by
    simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1
  have hround : numRounds S.fri (claimShape claims) ≤ 32 :=
    (Nat.sub_le _ _).trans hheight
  simp only [Array.length_toList] at hobs
  omega

/-- **All 4 Row-11 challenger-buffer bounds from `kb.size ≤ 2^64` and `pb.size ≤ 2^64`**
(plus per-shard shape/fixed/pin/tensor conditions). -/
theorem Row11BuffersOk.of_wireSizes {qlog : Circuit Goldilocks → Nat}
    {kb pb : ByteArray} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned pb = some a)
    (hkb : kb.size ≤ wireSizeCap) (hpb : pb.size ≤ wireSizeCap)
    (hfixed : S.FixedOk)
    (hshards : ∀ (i : Nat) (P : Wire.ShardProof), a.batch.proofs[i]? = some P →
      shapeOkWith qlog S P = true ∧
      shardPinsOk S P.active (a.pinned.getD i #[]) = true ∧
      tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true) :
    Row11BuffersOk k S a where
  firstSize := by
    have h := TranscriptBuffers.firstSize_le_wire hk hs ha
    dsimp only [blake3BufferLimit, wireSizeCap] at hkb hpb ⊢
    omega
  pinnedSize := by
    have h : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
        (pinnedMessage a.pinned)).input.size ≤ 270 + 224 * kb.size + 64 * pb.size :=
      TranscriptBuffers.pinSize_le_wire hk hs ha
    dsimp only [blake3BufferLimit, wireSizeCap] at hkb hpb ⊢
    omega
  shardBufSize := fun i P hP => by
    have h : (challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size ≤
        398 + 224 * kb.size + 96 * pb.size :=
      TranscriptBuffers.shardSize_le_wire i hk hs ha (Array.mem_of_getElem? hP)
    dsimp only [blake3BufferLimit, wireSizeCap] at hkb hpb ⊢
    omega
  pcsBufOk := fun i P hP => by
    obtain ⟨hshape, hpins, htc⟩ := hshards i P hP
    have hw := Exec.Stark.widthsUniform_openingClaimsPinnedWith S P hshape hfixed
      (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta
      (zOf (v6BatchInit k) S a).1 (a.pinned.getD i #[]) hpins
    have h := pcsBufSize_le_wire i hk hs ha (Array.mem_of_getElem? hP) (shardClaims k S a i P)
      hw htc
    dsimp only [wireSizeCap] at hkb hpb
    exact decide_eq_true (by omega)

/-! ## Section 3: Trace-Height & Stream-Guard Lemmas (`< 2^40`, `2^30`, `2^39`) -/

/-- Under `Pinned.keyOk k`, the pinned system's `maxLogDegree` is at most `31` (since `logBlowup ≥ 1`),
and under standard `logBlowup ≥ 2`, `maxLogDegree ≤ 30` (so every active trace has `≤ 2^30` rows). -/
theorem traceRows_le_of_keyOk {k : Key} {S : System Goldilocks Digest}
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hS : k.toPinnedSystem = some S) :
    S.maxLogDegree ≤ 31 ∧ (2 ≤ S.fri.logBlowup → S.maxLogDegree ≤ 30) := by
  have hmax := toPinnedSystem_maxLogDegree hS
  have hparams := keyOk_params hkey
  have hlb : S.fri.logBlowup = k.params.logBlowup := by
    rw [toPinnedSystem_fri hS]; rfl
  rw [hlb] at hmax ⊢
  omega

/-- An active trace whose `logDegree ≤ S.maxLogDegree` has at most `2^30` rows when `logBlowup ≥ 2`
(and at most `2^31` rows for any `keyOk` key). -/
theorem activeTraceRows_le_2p30 {k : Key} {S : System Goldilocks Digest} {ld : Nat}
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hS : k.toPinnedSystem = some S)
    (hlb : 2 ≤ S.fri.logBlowup) (hld : ld ≤ S.maxLogDegree) :
    2 ^ ld ≤ 2 ^ 30 :=
  Nat.pow_le_pow_right (by decide) (le_trans hld ((traceRows_le_of_keyOk hkey hS).2 hlb))

/-- Any byte stream read in `rows ≤ 2^30` word steps (`8` bytes/row + up to `7` tail bytes, as in
`StarkIO::read_byte_stream`) has length `< 2^40` and therefore **even passes
`VerifierEntries.streamFits ... streamLimit`**! -/
theorem streamFits_of_traceRows_le_2p30 {bs : ByteArray} {rows : Nat}
    (hrows : rows ≤ 2 ^ 30) (hlen : bs.size ≤ 8 * rows + 7) :
    VerifierEntries.streamFits (ofBytes bs.data.toList) VerifierEntries.streamLimit = true := by
  apply streamFits_ofBytes_of_lt
  rw [Array.length_toList]
  change bs.size < 2 ^ 40
  omega

/-- Even up to Goldilocks full two-adicity (`rows ≤ 2^32` per single trace), reading `≤ 8 * rows + 7`
bytes still has length `< 2^40` and passes `VerifierEntries.streamFits`. -/
theorem streamFits_of_traceRows_le_2p32 {bs : ByteArray} {rows : Nat}
    (hrows : rows ≤ 2 ^ 32) (hlen : bs.size ≤ 8 * rows + 7) :
    VerifierEntries.streamFits (ofBytes bs.data.toList) VerifierEntries.streamLimit = true := by
  apply streamFits_ofBytes_of_lt
  rw [Array.length_toList]
  change bs.size < 2 ^ 40
  omega

/-- Under the full Aiur batch row bound (`MAX_BATCH_ROWS = 2^39`, matching `Pinned.batchRowsOk`
and `Refine.callBound`), any stream read by `StarkIO::read_byte_stream` (`≤ 8 * rows + 7` bytes)
fits comfortably inside `wireSizeCap = 2^64` (specifically `≤ 2^42 + 7 << 2^64`). -/
theorem wireSize_of_batchRowBound {bs : ByteArray} {rows : Nat}
    (hrows : rows ≤ MAX_BATCH_ROWS) (hlen : bs.size ≤ 8 * rows + 7) :
    bs.size ≤ wireSizeCap := by
  have hmax : MAX_BATCH_ROWS = 2 ^ 39 := by decide
  dsimp only [wireSizeCap]
  omega

/-- Generalized bytes-per-row lemma: for any circuit stream reader emitting at most `bytesPerRow ≤ 2^20`
bytes per trace row (e.g. `1` for `Lists` byte cells, `8` for `StarkIO::read_byte_stream`, `64`
for BLAKE3 blocks) and `rows ≤ MAX_BATCH_ROWS = 2^39`, the stream fits inside `wireSizeCap = 2^64`. -/
theorem wireSize_of_bytesPerRow {bs : ByteArray} {rows bytesPerRow : Nat}
    (hrows : rows ≤ MAX_BATCH_ROWS) (hc : bytesPerRow ≤ 2 ^ 20)
    (hlen : bs.size ≤ bytesPerRow * rows + bytesPerRow) :
    bs.size ≤ wireSizeCap := by
  have hmax : MAX_BATCH_ROWS = 2 ^ 39 := by decide
  have hmul : bytesPerRow * rows ≤ 2 ^ 20 * 2 ^ 39 := Nat.mul_le_mul hc (hmax ▸ hrows)
  dsimp only [wireSizeCap]
  omega

/-- `VerifierEntries.streamFits` (`< 2^40`) implies `bs.size ≤ wireSizeCap = 2^64`. -/
theorem wireSize_of_streamFits {bs : ByteArray}
    (hf : VerifierEntries.streamFits (ofBytes bs.data.toList) VerifierEntries.streamLimit = true) :
    bs.size < 2 ^ 40 ∧ bs.size ≤ wireSizeCap := by
  have hlt := ((VerifierEntries.inputFits_iff _).mp hf).1
  simp only [byteListLen_ofBytes, Array.length_toList] at hlt
  change bs.size < 2 ^ 40 at hlt
  dsimp only [wireSizeCap]
  exact ⟨hlt, by omega⟩

/-- `VerifierEntries.streamsFit` implies `kb.size < 2^40 ∧ pb.size < 2^40` (hence both `≤ 2^64`). -/
theorem wireSizes_of_streamsFit {kb pb : ByteArray} {claims : StarkWire.ByteList}
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) claims (ofBytes pb.data.toList) = true) :
    kb.size ≤ wireSizeCap ∧ pb.size ≤ wireSizeCap := by
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hf
  exact ⟨(wireSize_of_streamFits hf.1.1).2, (wireSize_of_streamFits hf.2).2⟩

/-- `VerifierEntries.aggrStreamsFit` implies `VerifierEntries.streamsFit` on both child witnesses. -/
theorem childStreamsFit_of_aggrStreamsFit {w : AggregatePure.AggrStepWitness}
    (hf : VerifierEntries.aggrStreamsFit w = true) :
    VerifierEntries.streamsFit w.child0.vkBytes w.child0.claimsBytes w.child0.proofBytes = true ∧
    VerifierEntries.streamsFit w.child1.vkBytes w.child1.claimsBytes w.child1.proofBytes = true := by
  simp only [VerifierEntries.aggrStreamsFit, VerifierEntries.childStreamsFit, Bool.and_eq_true] at hf
  exact ⟨hf.1.1, hf.1.2⟩

/-! ## Section 4: Deriving `Row11BuffersOk` & `restDerivedBQ (fun _ => 0)` Directly from Mirror + Wire/Row Bounds -/

private theorem pinningPointOk_of_pinnedOpenings' {z0 : ExtGl} {lds : NatList} {lb : Nat}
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

/-- **All 4 Row-11 challenger-buffer bounds AND the full `restDerivedBQ (fun _ => 0)` from mirror
root acceptance + key checks + `kb.size ≤ 2^64` + `pb.size ≤ 2^64`** — WITHOUT requiring
`VerifierEntries.streamsFit` (`< 2^40`)! -/
theorem row11_and_restDerivedBQ_weak_of_root_wireSizes
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size ≤ wireSizeCap) (hpb : pb.size ≤ wireSizeCap)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    (∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S → Row11BuffersOk k S a) ∧
      restDerivedBQ (fun _ => 0) kb pb k = true := by
  obtain ⟨hpin, -, S, hS, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  have hfixed : S.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  obtain ⟨hrel, -, hpbDec, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpbDec hpin hcan
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hba1 hvb
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨-, hbeq⟩ := batchChallenges_pinned hp1 hbch
  have hbch' := hbch
  rw [hbeq] at hbch'
  have hfirst : (challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ blake3BufferLimit := by
    have h := TranscriptBuffers.firstSize_le_wire hk hS ha
    dsimp only [blake3BufferLimit, wireSizeCap] at hkb hpb ⊢
    omega
  have hpinned : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ blake3BufferLimit := by
    have h : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
        (pinnedMessage a.pinned)).input.size ≤ 270 + 224 * kb.size + 64 * pb.size :=
      TranscriptBuffers.pinSize_le_wire hk hS ha
    dsimp only [blake3BufferLimit, wireSizeCap] at hkb hpb ⊢
    omega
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
  have hlenEq : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length =
      a.batch.proofs.size := by
    rw [hrelB.1.2.2.length_eq, Array.length_toList]
  have hperShard : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      (Stark.shapeOkWith (fun _ => 0) S P = true ∧
        shardPinsOk S P.active (a.pinned.getD i #[]) = true ∧
        tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true) ∧
      shardCoreBQ (fun _ => 0) k (readSystem (ofBytes kb.data.toList)).val S a i p P = true := by
    intro i p P hp hP
    have hi : i < (shardProofListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
      (List.getElem?_eq_some_iff.mp hp).1
    obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
    have hP'' : a.batch.proofs.toList[i]? = some P := by
      rw [Array.getElem?_toList]; exact hP
    rw [hP''] at hP1
    cases hP1
    have hih : i < (shardHeaderListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
      rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hi
    have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
    rw [Nat.zero_add] at hok
    have hsh : i < 2 ^ 32 := by
      have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      omega
    have hbuf : (challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size
        ≤ blake3BufferLimit := by
      have h : (challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size ≤
          398 + 224 * kb.size + 96 * pb.size :=
        TranscriptBuffers.shardSize_le_wire i hk hS ha (Array.mem_of_getElem? hP)
      dsimp only [blake3BufferLimit, wireSizeCap] at hkb hpb ⊢
      omega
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
        (pinningPointOk_of_pinnedOpenings' hpo1)
    have hmshape : shardMirrorShapeOk (readSystem (ofBytes kb.data.toList)).val p = true :=
      shardMirrorShapeOk_of_verifyShard hrel hkey hok
    have hmemp : p ∈ shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs :=
      List.mem_of_getElem? hp
    obtain ⟨hwit, hopen⟩ := hbytesAll p hmemp
    have htc : tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true :=
      tensorCap_of_bounds hacc hk hkey ha hS htb hp hP hshape
    have hwUnif := Exec.Stark.widthsUniform_openingClaimsPinnedWith S P hshape hfixed
      (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta
      (zOf (v6BatchInit k) S a).1 (a.pinned.getD i #[]) hpins
    have hpcsBuf : pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
        (shardClaims k S a i P) P.openingProof = true := by
      have h := pcsBufSize_le_wire i hk hS ha (Array.mem_of_getElem? hP) (shardClaims k S a i P)
        hwUnif htc
      dsimp only [wireSizeCap] at hkb hpb
      exact decide_eq_true (by omega)
    refine ⟨⟨hshape, hpins, htc⟩, ?_⟩
    unfold shardCoreBQ
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hbuf, hshape⟩, hzeta⟩, hpp⟩, hmshape⟩, hwit⟩, hpcsBuf⟩, hopen⟩
  constructor
  · intro a' S' ha' hS'
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
    obtain rfl : S = S' := Option.some.inj (hS.symm.trans hS')
    refine Row11BuffersOk.of_wireSizes (qlog := fun _ => 0) hk hS ha hkb hpb hfixed fun i P hP => ?_
    have hiA : i < a.batch.proofs.size := (Array.getElem?_eq_some_iff.mp hP).1
    have hiM : i < (shardProofListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length := hlenEq.symm ▸ hiA
    exact (hperShard i _ P (List.getElem?_eq_getElem hiM) hP).1
  · unfold restDerivedBQ
    rw [ha, hS]
    unfold restDerivedAtBQ
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨hfirst, hpinned⟩, hlenEq⟩, fun i hi => ?_⟩
    have hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
        some ((shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]'hi) :=
      List.getElem?_eq_getElem hi
    have hiA : i < a.batch.proofs.size := hlenEq ▸ hi
    have hP : a.batch.proofs[i]? = some (a.batch.proofs[i]'hiA) := Array.getElem?_eq_getElem hiA
    simp only [hp, hP]
    exact (hperShard i _ _ hp hP).2

/-- All 4 Row-11 challenger-buffer bounds from mirror root acceptance, key checks, and `≤ 2^64`
wire sizes. -/
theorem Row11BuffersOk.of_root_wireSizes
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size ≤ wireSizeCap) (hpb : pb.size ≤ wireSizeCap)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    {a : PinnedBatch} {S : System Goldilocks Digest}
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S) :
    Row11BuffersOk k S a :=
  (row11_and_restDerivedBQ_weak_of_root_wireSizes hacc hkb hpb hk hkey hbounds).1 a S ha hS

/-- All 4 Row-11 challenger-buffer bounds from `VerifierEntries.streamsFit` (`< 2^40`). -/
theorem Row11BuffersOk.of_root_streamsFit
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hfit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    {a : PinnedBatch} {S : System Goldilocks Digest}
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S) :
    Row11BuffersOk k S a :=
  have ⟨hkb, hpb⟩ := wireSizes_of_streamsFit hfit
  Row11BuffersOk.of_root_wireSizes hacc hkb hpb hk hkey hbounds ha hS

/-- All 4 Row-11 challenger-buffer bounds from Aiur batch row bounds (`rows ≤ MAX_BATCH_ROWS = 2^39`,
8 bytes per `StarkIO::read_byte_stream` step + up to 7 tail bytes). -/
theorem Row11BuffersOk.of_root_rowBound
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {rowsK rowsP : Nat}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hrowsK : rowsK ≤ MAX_BATCH_ROWS) (hkb : kb.size ≤ 8 * rowsK + 7)
    (hrowsP : rowsP ≤ MAX_BATCH_ROWS) (hpb : pb.size ≤ 8 * rowsP + 7)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    {a : PinnedBatch} {S : System Goldilocks Digest}
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S) :
    Row11BuffersOk k S a :=
  Row11BuffersOk.of_root_wireSizes hacc (wireSize_of_batchRowBound hrowsK hkb)
    (wireSize_of_batchRowBound hrowsP hpb) hk hkey hbounds ha hS

/-- All 4 Row-11 challenger-buffer bounds from single-trace Goldilocks height (`logDegree ≤ 30`,
`rows ≤ 2^30`, 8 bytes per `StarkIO::read_byte_stream` step + up to 7 tail bytes). -/
theorem Row11BuffersOk.of_root_traceHeight
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {logK logP : Nat}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hlogK : logK ≤ 30) (hkb : kb.size ≤ 8 * 2 ^ logK + 7)
    (hlogP : logP ≤ 30) (hpb : pb.size ≤ 8 * 2 ^ logP + 7)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    {a : PinnedBatch} {S : System Goldilocks Digest}
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S) :
    Row11BuffersOk k S a :=
  have hrK : 2 ^ logK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hlogK
  have hrP : 2 ^ logP ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hlogP
  Row11BuffersOk.of_root_wireSizes hacc
    (wireSize_of_streamFits (streamFits_of_traceRows_le_2p30 hrK hkb)).2
    (wireSize_of_streamFits (streamFits_of_traceRows_le_2p30 hrP hpb)).2
    hk hkey hbounds ha hS

/-- All 4 Row-11 challenger-buffer bounds for a pinned range leaf (`TranscriptBuffers.RangeWire`)
whose key, preamble, and local shard-proof streams each come from traces of height `logDegree ≤ 30`
(`rows ≤ 2^30`, `≤ 8 * 2^30 + 7 < 2^40` bytes). -/
theorem rangeRow11_of_traceHeight {qlog : Circuit Goldilocks → Nat}
    {kb : ByteArray} {preBytes shardBytes : List UInt8} {k : Key} {S : System Goldilocks Digest}
    {a : PinnedBatch} {P : Wire.ShardProof} (i : Nat) {logK logPre logSh : Nat}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hr : TranscriptBuffers.RangeWire preBytes shardBytes a) (hP : P ∈ a.batch.proofs)
    (hlogK : logK ≤ 30) (hkb : kb.size ≤ 8 * 2 ^ logK + 7)
    (hlogPre : logPre ≤ 30) (hpre : preBytes.length ≤ 8 * 2 ^ logPre + 7)
    (hlogSh : logSh ≤ 30) (hsh : shardBytes.length ≤ 8 * 2 ^ logSh + 7)
    (hshape : shapeOkWith qlog S P = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S P.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true) :
    (challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage S a.batch.preamble)).input.size
        ≤ blake3BufferLimit ∧
      (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2 (pinnedMessage a.pinned)).input.size
        ≤ blake3BufferLimit ∧
      (challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size
        ≤ blake3BufferLimit ∧
      pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
        (shardClaims k S a i P) P.openingProof = true := by
  have hfK : VerifierEntries.streamFits (ofBytes kb.data.toList) VerifierEntries.streamLimit = true :=
    streamFits_of_traceRows_le_2p30 (Nat.pow_le_pow_right (by decide) hlogK) hkb
  have hfPre : VerifierEntries.streamFits (ofBytes preBytes) VerifierEntries.streamLimit = true := by
    have hlt : preBytes.length < 2 ^ 40 := by
      have : 2 ^ logPre ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hlogPre
      omega
    exact streamFits_ofBytes_of_lt hlt
  have hfSh : VerifierEntries.streamFits (ofBytes shardBytes) VerifierEntries.streamLimit = true := by
    have hlt : shardBytes.length < 2 ^ 40 := by
      have : 2 ^ logSh ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hlogSh
      omega
    exact streamFits_ofBytes_of_lt hlt
  have hfit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes preBytes)
      (ofBytes shardBytes) = true := by
    simp [VerifierEntries.streamsFit, hfK, hfPre, hfSh]
  exact TranscriptBuffers.rangeSizes_of_streamsFit i hk hs hr hP hfit hshape hfixed hpins ht

/-- Direct derivation of `restDerivedBQ (fun _ => 0)` from mirror acceptance, key checks, and
`kb.size ≤ 2^64 ∧ pb.size ≤ 2^64` (strictly generalizing `restDerivedBQ_weak_of_root`). -/
theorem restDerivedBQ_weak_of_root_wireSizes
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size ≤ wireSizeCap) (hpb : pb.size ≤ wireSizeCap)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    restDerivedBQ (fun _ => 0) kb pb k = true :=
  (row11_and_restDerivedBQ_weak_of_root_wireSizes hacc hkb hpb hk hkey hbounds).2

/-! ## Section 5: Direct Bridges to `StrictDerived`, `ChildWeak`, and `VerifierEntries` -/

/-- **Bridge into `StrictDerived` (`verifyRootBytesStrictDerivedWeak` → `verifyBatchBytesPinnedWeak`)**
from wire-size bounds `≤ 2^64` (discharging all 4 Row-11 bounds and all other `restDerivedBQ`
obligations). -/
theorem verifyBatchBytesPinnedWeak_of_strictRoot_wireSizes
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hkb : kb.size ≤ wireSizeCap) (hpb : pb.size ≤ wireSizeCap)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    verifyRootBytesStrictDerivedWeak r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb =
        true ∧
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true := by
  have hrest := restDerivedBQ_weak_of_root_wireSizes hacc hkb hpb hk hkey hbounds
  have hstrict : verifyRootBytesStrictDerivedWeak r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb = true := by
    simp only [verifyRootBytesStrictDerivedWeak, verifyRootBytesStrictDerivedQ, hk, hacc, hone,
      hrest, beq_self_eq_true, Bool.and_self]
  exact ⟨hstrict, verifyBatchBytesPinnedWeak_of_strictDerived hstrict hk hkey hunseg hwt hbounds⟩

/-- **Bridge into `ChildWeak` with `restDerivedBQ` discharged by `kb.size ≤ 2^64 ∧ pb.size ≤ 2^64`**:
takes the exact hypotheses of `ChildWeak.verifyBatchBytesPinnedWeak_of_childAccepted` with
`hrest : restDerivedBQ (fun _ => 0) kb pb k = true` replaced by `kb.size ≤ 2^64` and `pb.size ≤ 2^64`. -/
theorem verifyBatchBytesPinnedWeak_of_childAccepted_wireSizes {dV dA : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {len : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List kb.data.toList)
      (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1)
    (hkb : kb.size ≤ wireSizeCap) (hpb : pb.size ≤ wireSizeCap)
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
  have hrest := restDerivedBQ_weak_of_root_wireSizes hroot hkb hpb hk hkey hbounds
  exact verifyBatchBytesPinnedWeak_of_childAccepted ⟨kind, hchild⟩ hone hlen hk hkey hunseg hwt hbounds
    hclaim hrest

/-- **Bridge into `ChildWeak` from Aiur batch row bounds (`rows ≤ MAX_BATCH_ROWS = 2^39`)**:
connects `StarkIO::read_byte_stream`'s `8 * rows + 7` byte bound (`rows ≤ 2^39`) directly to
`ChildWeak` and `Pinned.verifyBatchBytesPinnedWeak`, without needing `< 2^40` `streamsFit`. -/
theorem verifyBatchBytesPinnedWeak_of_childAccepted_rowBound {dV dA : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {len rowsK rowsP : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List kb.data.toList)
      (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1)
    (hrowsK : rowsK ≤ MAX_BATCH_ROWS) (hkb : kb.size ≤ 8 * rowsK + 7)
    (hrowsP : rowsP ≤ MAX_BATCH_ROWS) (hpb : pb.size ≤ 8 * rowsP + 7)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true :=
  verifyBatchBytesPinnedWeak_of_childAccepted_wireSizes hacc
    (wireSize_of_batchRowBound hrowsK hkb) (wireSize_of_batchRowBound hrowsP hpb)
    hone hlen hk hkey hunseg hwt hbounds hclaim

/-- **Bridge into `ChildWeak` from single-trace Goldilocks height (`logDegree ≤ 30`, `rows ≤ 2^30`)**:
proves both `VerifierEntries.streamFits` (`< 2^40`) for `kb`/`pb` and `Pinned.verifyBatchBytesPinnedWeak`. -/
theorem verifyBatchBytesPinnedWeak_of_childAccepted_traceHeight {dV dA : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {len logK logP : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List kb.data.toList)
      (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1)
    (hlogK : logK ≤ 30) (hkb : kb.size ≤ 8 * 2 ^ logK + 7)
    (hlogP : logP ≤ 30) (hpb : pb.size ≤ 8 * 2 ^ logP + 7)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) :
    VerifierEntries.streamFits (ofBytes kb.data.toList) VerifierEntries.streamLimit = true ∧
      VerifierEntries.streamFits (ofBytes pb.data.toList) VerifierEntries.streamLimit = true ∧
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true := by
  have hrK : 2 ^ logK ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hlogK
  have hrP : 2 ^ logP ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hlogP
  have hfitK := streamFits_of_traceRows_le_2p30 hrK hkb
  have hfitP := streamFits_of_traceRows_le_2p30 hrP hpb
  exact ⟨hfitK, hfitP, verifyBatchBytesPinnedWeak_of_childAccepted_wireSizes hacc
    (wireSize_of_streamFits hfitK).2 (wireSize_of_streamFits hfitP).2
    hone hlen hk hkey hunseg hwt hbounds hclaim⟩

/-- **Bridge from `VerifierEntries.verifyRecursive` under Aiur `MAX_BATCH_ROWS = 2^39` row bounds**
(discharging all 4 Row-11 bounds even without an explicit `< 2^40` `streamsFit` guard). -/
theorem verifyBatchBytesPinnedWeak_of_verifyRecursive_rowBound
    {sysDig claimDig : Digest32Words} {kb cb pb : ByteArray} {k : Key} {rowsK rowsP : Nat}
    (hacc : VerifierEntries.verifyRecursive sysDig claimDig
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hrowsK : rowsK ≤ MAX_BATCH_ROWS) (hkb : kb.size ≤ 8 * rowsK + 7)
    (hrowsP : rowsP ≤ MAX_BATCH_ROWS) (hpb : pb.size ≤ 8 * rowsP + 7)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true := by
  have hentry := (VerifierEntries.verifyRecursive_accepts _ _ _ _ _).mp hacc
  have hroot := recursionEntry_mirrorAccepts hentry
  exact (verifyBatchBytesPinnedWeak_of_strictRoot_wireSizes hroot hone
    (wireSize_of_batchRowBound hrowsK hkb) (wireSize_of_batchRowBound hrowsP hpb)
    hk hkey hunseg hwt hbounds).2

/-! ## Section 6: Non-Vacuity on Real Pinned Fixtures & Axiom Audit -/

/- All three real pinned fixtures (`MirrorFixture.fixtures`) satisfy the single-trace `2^30`
row bound, `VerifierEntries.streamsFit`, and `strictDerivedAccepts`. -/
#guard MirrorFixture.fixtures.all fun f =>
  decide (f.key.size ≤ 8 * 2 ^ 30 + 7)
    && decide (f.proof.size ≤ 8 * 2 ^ 30 + 7)
    && VerifierEntries.streamsFit (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList)
      (ofBytes f.proof.data.toList)
    && MirrorFixture.strictDerivedAccepts f

/-- info: 'WireBridge.Row11.finalPoly_bytes_le_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finalPoly_bytes_le_wire

/-- info: 'WireBridge.Row11.pcsBufSize_le_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsBufSize_le_wire

/-- info: 'WireBridge.Row11.Row11BuffersOk.of_wireSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row11BuffersOk.of_wireSizes

/-- info: 'WireBridge.Row11.traceRows_le_of_keyOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms traceRows_le_of_keyOk

/-- info: 'WireBridge.Row11.activeTraceRows_le_2p30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeTraceRows_le_2p30

/-- info: 'WireBridge.Row11.streamFits_of_traceRows_le_2p30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamFits_of_traceRows_le_2p30

/-- info: 'WireBridge.Row11.streamFits_of_traceRows_le_2p32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms streamFits_of_traceRows_le_2p32

/-- info: 'WireBridge.Row11.wireSize_of_batchRowBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireSize_of_batchRowBound

/-- info: 'WireBridge.Row11.wireSize_of_bytesPerRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireSize_of_bytesPerRow

/-- info: 'WireBridge.Row11.wireSize_of_streamFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireSize_of_streamFits

/-- info: 'WireBridge.Row11.wireSizes_of_streamsFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wireSizes_of_streamsFit

/-- info: 'WireBridge.Row11.childStreamsFit_of_aggrStreamsFit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms childStreamsFit_of_aggrStreamsFit

/-- info: 'WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms row11_and_restDerivedBQ_weak_of_root_wireSizes

/-- info: 'WireBridge.Row11.Row11BuffersOk.of_root_wireSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row11BuffersOk.of_root_wireSizes

/-- info: 'WireBridge.Row11.Row11BuffersOk.of_root_streamsFit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row11BuffersOk.of_root_streamsFit

/-- info: 'WireBridge.Row11.Row11BuffersOk.of_root_rowBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row11BuffersOk.of_root_rowBound

/-- info: 'WireBridge.Row11.Row11BuffersOk.of_root_traceHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row11BuffersOk.of_root_traceHeight

/-- info: 'WireBridge.Row11.rangeRow11_of_traceHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeRow11_of_traceHeight

/-- info: 'WireBridge.Row11.restDerivedBQ_weak_of_root_wireSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms restDerivedBQ_weak_of_root_wireSizes

/-- info: 'WireBridge.Row11.verifyBatchBytesPinnedWeak_of_strictRoot_wireSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedWeak_of_strictRoot_wireSizes

/-- info: 'WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_wireSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedWeak_of_childAccepted_wireSizes

/-- info: 'WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedWeak_of_childAccepted_rowBound

/-- info: 'WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_traceHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedWeak_of_childAccepted_traceHeight

/-- info: 'WireBridge.Row11.verifyBatchBytesPinnedWeak_of_verifyRecursive_rowBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedWeak_of_verifyRecursive_rowBound

end WireBridge.Row11

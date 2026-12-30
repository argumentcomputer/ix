import CryptixProofs.CertiFRI.Exec.Extract
import CryptixProofs.CertiFRI.Exec.TensorExec
import CryptixProofs.CertiFRI.Exec.Stark.PinnedLink
import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard.Nested
import IxCCAiur.Compression.VerifierEntries
import IxCCAiur.Compression.WireBridge.Runnable
import IxCCAiur.Compression.WireBridge.PcsRun
import CryptixProofs.CertiFRI.P3.EncodingInjective
import Cryptix.CertiFRI.P3.VerifyBytes
import CryptixProofs.CertiFRI.P3.KeyCanonical
import Cryptix.CertiFRI.P3.WireBatch

/-! # Challenger buffer sizes bounded by the serialized inputs -/

namespace WireBridge.TranscriptBuffers

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.CertiFRI.P3.Encoding

private theorem vecReads {α : Type} {p : Decoder α} {enc : α → List UInt8} (hp : Reads p enc) :
    Reads (vec p) (encVec enc) := by
  intro bs xs s h
  obtain ⟨n, mid, hn, hs⟩ := bind_eq_some_inv h
  obtain ⟨hsz, he⟩ := many_reads hp hs
  obtain ⟨_, hc⟩ := u64_reads hn
  rw [encVec, hsz, List.append_assoc, he, hc]

private theorem boolReads : Reads Wire.bool encBool := by
  intro bs x s h
  obtain ⟨n, mid, hn, hr⟩ := bind_eq_some_inv h
  obtain ⟨_, he⟩ := u8_reads hn
  split at hr
  · rename_i h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv hr)
    simpa [h0, encBool] using he
  · split at hr
    · rename_i h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv hr)
      simpa [h1, encBool] using he
    · exact (fail_ne_some hr).elim

private theorem capReads : Reads cap1 encCap1 := by
  intro bs d s h
  obtain ⟨n, mid, hn, hd⟩ := bind_eq_some_inv h
  split at hd
  · rename_i h1
    have e := digest_reads hd
    have hcount := (u64_reads hn).2
    rw [encCap1, List.append_assoc, e, ← h1, hcount]
  · exact (fail_ne_some hd).elim

private theorem headerReads : Reads Wire.shardHeader encShardHeader := by
  intro bs x s h
  obtain ⟨act, b1, ha, h⟩ := bind_eq_some_inv h
  obtain ⟨root, b2, hr, h⟩ := bind_eq_some_inv h
  obtain ⟨lds, b3, hl, h⟩ := bind_eq_some_inv h
  obtain ⟨cs, b4, hc, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  have e1 := vecReads boolReads ha
  have e2 := capReads hr
  have e3 := vecReads (p := u8) (enc := encU8) (fun h => (u8_reads h).2) hl
  have e4 := vecReads (vecReads felt_reads) hc
  simp only [encShardHeader, List.append_assoc, e4, e3, e2, e1]

private theorem messageReads : Reads Wire.batchMessage encBatchMessage := by
  intro bs x s h
  obtain ⟨args, b1, ha, h⟩ := bind_eq_some_inv h
  obtain ⟨mult, b2, hm, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encBatchMessage, List.append_assoc, felt_reads hm, vecReads felt_reads ha]

private theorem preambleLength {bs s : List UInt8} {p : PinnedBatch}
    (h : Wire.pinnedBatch bs = some (p, s)) :
    (encVec encShardHeader p.batch.preamble.headers).length +
      (encVec encBatchMessage p.batch.preamble.messages).length ≤ bs.length := by
  obtain ⟨b, _, hb, h⟩ := bind_eq_some_inv h
  obtain ⟨pins, _, _, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  obtain ⟨hs, s1, hh, hb⟩ := bind_eq_some_inv hb
  obtain ⟨ms, s2, hm, hb⟩ := bind_eq_some_inv hb
  obtain ⟨ps, _, _, hb⟩ := bind_eq_some_inv hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv hb)
  have h1 := congrArg List.length (vecReads headerReads hh)
  have h2 := congrArg List.length (vecReads messageReads hm)
  simp only [List.length_append] at h1 h2
  dsimp only
  omega

private theorem wireWordLen (k n : Nat) : (encLE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [encLE, ih]

private theorem vecLen {α : Type} (enc : α → List UInt8) (xs : Array α) :
    (encVec enc xs).length = 8 + (xs.toList.flatMap enc).length := by
  simp [encVec, encU64, encMany, wireWordLen]

private theorem flatLen {α β γ : Type} {f : α → List β} {g : α → List γ}
    (h : ∀ x, (f x).length ≤ (g x).length) (xs : List α) :
    (xs.flatMap f).length ≤ (xs.flatMap g).length := by
  induction xs with
  | nil => exact le_rfl
  | cons a l ih => simpa only [List.flatMap_cons, List.length_append] using Nat.add_le_add (h a) ih

private theorem cardinalLeFlat {α β : Type} {enc : α → List β}
    (h : ∀ x, 1 ≤ (enc x).length) (xs : List α) : xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := h a
    omega

private theorem claimsLen (cs : Array (Array Goldilocks)) :
    (claimsMessage cs : List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤
      (encVec (encVec encFelt) cs).length := by
  have hc (as : Array Goldilocks) :
      (observeNat as.size :: as.toList.map Observation.base :
        List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤ (encVec encFelt as).length := by
    have h := cardinalLeFlat (enc := encFelt) (fun a => by simp [encFelt, encU64, wireWordLen]) as.toList
    simp only [List.length_cons, List.length_map, vecLen]
    omega
  have := flatLen hc cs.toList
  simp only [claimsMessage, List.length_cons, vecLen]
  omega

private theorem headerLength (h : Stark.ShardHeader Goldilocks Digest) :
    (headerObs h).length ≤ (encShardHeader h).length := by
  have ha := cardinalLeFlat (enc := encBool) (fun b => by simp [encBool, encU8, wireWordLen]) h.active.toList
  have hd := cardinalLeFlat (enc := encU8) (fun n => by simp [encU8, wireWordLen]) h.logDegrees.toList
  have hc := claimsLen h.claims
  simp only [headerObs, activeMessage, List.length_append, List.length_map,
    List.length_cons, List.length_nil, encShardHeader, vecLen] at hc ⊢
  omega

private theorem messageLength (m : Stark.BatchMessage Goldilocks) :
    (messageObs m).length ≤ (encBatchMessage m).length := by
  have := cardinalLeFlat (enc := encFelt) (fun a => by simp [encFelt, encU64, wireWordLen]) m.args.toList
  simp only [messageObs, encBatchMessage, vecLen, List.length_cons, List.length_map,
    List.length_nil, List.length_append, encFelt, encU64, wireWordLen]
  omega

private theorem preambleObs_length_le {p : PinnedBatch} {b : ByteArray}
    (hd : decodeBatchPinned b = some p) : (preambleObs p.batch.preamble).length ≤ b.size := by
  unfold decodeBatchPinned run runList at hd
  split at hd
  · rename_i y hy; cases hd
    change _ ≤ b.data.size
    have h := preambleLength hy
    have hh := flatLen headerLength p.batch.preamble.headers.toList
    have hm := flatLen messageLength p.batch.preamble.messages.toList
    simp only [vecLen, Array.length_toList] at h
    simp only [preambleObs, List.length_append, List.length_cons]
    omega
  · cases hd


private theorem circuitLength {kb : ByteArray} {k : Key} (hd : decodeKey kb = some k) :
    k.circuits.size ≤ kb.size := by
  have hn (c : KeyCircuit) : 1 ≤ (encKeyCircuit c).length := by
    simp only [encKeyCircuit, List.length_append, encU16, wireWordLen]
    omega
  have h := cardinalLeFlat hn k.circuits.toList
  rw [← encodeKey_of_decodeKey hd]
  change _ ≤ (encKey k).toArray.size
  simp only [List.size_toArray, encKey, List.length_append, encMany, Array.length_toList] at h ⊢
  omega

private theorem seedSize (p : KeyParams) : (v6Seed p).size ≤ 110 := by
  have htag : "multi-stark/v6".toUTF8.size = 14 := by decide
  unfold v6Seed
  rw [ByteArray.size_append, htag]
  cases hp : p.stage1Pinning <;>
    simp [ByteArray.size, List.length_append, encU64, wireWordLen]

private theorem observeSize (s : Cryptix.CertiFRI.P3.ChallengerState)
    (obs : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (challenger3V6Batch.observeAll s obs).input.size ≤ s.input.size + 32 * obs.length := by
  induction obs generalizing s with
  | nil => simp [Challenger.observeAll]
  | cons o os ih =>
    change (challenger3V6Batch.observeAll (s.observe3 o) os).input.size ≤ _
    have h := ih (s.observe3 o)
    have hsize : (s.observe3 o).input.size = s.input.size + obs3Width o := by
      rw [observe3_eq, ChallengerState.observeBytes, ByteArray.size_append, obs3Bytes_size]
    rw [hsize] at h
    have ho : obs3Width o ≤ 32 := by cases o <;> simp [obs3Width]
    simp only [List.length_cons]
    omega

private theorem initSize (k : Key) : (v6BatchInit k).input.size ≤ 206 := by
  have h := observeSize (ChallengerState.new (v6Seed k.params))
    ([observeNat 3, observeNat 2, .digest k.vkDigest] :
      List (Observation Goldilocks GoldilocksExt3 Digest))
  change _ ≤ (v6Seed k.params).size + 32 * 3 at h
  have := seedSize k.params
  exact h.trans (by omega)

private theorem shapeLength (S : System Goldilocks Digest) :
    (shapeMessage S : List (Observation Goldilocks GoldilocksExt3 Digest)).length =
      1 + 7 * S.circuits.size := by
  simp [shapeMessage, List.length_flatMap, Nat.add_comm, Nat.mul_comm]

private theorem firstSize_of_obs {kb : ByteArray} {n : Nat} {k : Key} {S : System Goldilocks Digest}
    {p : PinnedBatch} (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hp : (preambleObs p.batch.preamble).length ≤ n) :
    (challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage S p.batch.preamble)).input.size
      ≤ 270 + 224 * kb.size + 32 * n := by
  have hcircs : S.circuits.size = k.circuits.size := by
    rw [(pinnedSystem_spec hs).1, Array.size_map]
  have hfix : (fixedMessage S : List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤ 1 := by
    unfold fixedMessage; split <;> simp
  have hmsg := batchFirstMessage_eq S p.batch.preamble
  apply (observeSize (v6BatchInit k) (batchFirstMessage S p.batch.preamble)).trans
  simp only [hmsg, List.length_append, shapeLength, hcircs]
  have := circuitLength hk
  have := initSize k
  omega

/-- The first hash input is bounded by the wire sizes of the accepted key and batch proof.
The activation and height entries use more transcript bytes than wire bytes. -/
theorem firstSize_le_wire {kb b : ByteArray} {k : Key} {S : System Goldilocks Digest}
    {p : PinnedBatch} (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hp : decodeBatchPinned b = some p) :
    (challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage S p.batch.preamble)).input.size
      ≤ 270 + 224 * kb.size + 32 * b.size := firstSize_of_obs hk hs (preambleObs_length_le hp)

/-- Two canonical streams accepted by the 40-bit circuit guard give the first challenger bound
in BLAKE3's chunk-counter model for the decoded key and batch. -/
theorem firstSize_of_streamFits {kb b : ByteArray} {k : Key} {S : System Goldilocks Digest}
    {p : PinnedBatch} (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hp : decodeBatchPinned b = some p)
    (hvk : VerifierEntries.streamFits (ofBytes kb.data.toList) VerifierEntries.streamLimit = true)
    (hpb : VerifierEntries.streamFits (ofBytes b.data.toList) VerifierEntries.streamLimit = true) :
    (challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage S p.batch.preamble)).input.size
      ≤ 1024 * 2 ^ 64 := by
  have h1 := (VerifierEntries.inputFits_iff _).mp hvk |>.1
  have h2 := (VerifierEntries.inputFits_iff _).mp hpb |>.1
  simp only [byteListLen_ofBytes, Array.length_toList] at h1 h2
  have h := firstSize_le_wire hk hs hp
  change _ ≤ 270 + 224 * kb.data.size + 32 * b.data.size at h
  omega


/-- The streams checked by the recursive entry supply the first challenger-buffer bound. -/
theorem firstSize_of_streamsFit {kb b : ByteArray} {claims : StarkWire.ByteList} {k : Key}
    {S : System Goldilocks Digest} {p : PinnedBatch} (hk : decodeKey kb = some k)
    (hs : k.toPinnedSystem = some S) (hp : decodeBatchPinned b = some p)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) claims (ofBytes b.data.toList) =
      true) :
    (challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage S p.batch.preamble)).input.size
      ≤ 1024 * 2 ^ 64 := by
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hf
  exact firstSize_of_streamFits hk hs hp hf.1.1 hf.2


private theorem extReads : Reads ext3 encExt3 := by
  intro bs x s h
  obtain ⟨a, s1, ha, h⟩ := bind_eq_some_inv h
  obtain ⟨b, s2, hb, h⟩ := bind_eq_some_inv h
  obtain ⟨c, _, hc, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encExt3, List.append_assoc, felt_reads hc, felt_reads hb, felt_reads ha]

private theorem prunedReads : Reads prunedPaths encPrunedPaths := by
  intro bs x s h
  obtain ⟨xs, _, hv, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  exact vecReads digest_reads hv

private theorem batchOpeningReads : Reads batchOpening (encBatchOpeningWith encPrunedPaths) := by
  intro bs x s h
  obtain ⟨v, _, hv, h⟩ := bind_eq_some_inv h
  obtain ⟨p, _, hp, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encBatchOpeningWith, List.append_assoc, prunedReads hp, vecReads (vecReads (vecReads felt_reads)) hv]

private theorem commitStepReads : Reads commitPhaseStep (encCommitPhaseStepWith encPrunedPaths) := by
  intro bs x s h
  obtain ⟨n, _, hn, h⟩ := bind_eq_some_inv h
  obtain ⟨v, _, hv, h⟩ := bind_eq_some_inv h
  obtain ⟨p, _, hp, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encCommitPhaseStepWith, List.append_assoc, prunedReads hp,
    vecReads (vecReads extReads) hv, (u8_reads hn).2]

private theorem friReads : Reads friProof (encFriProofWith encPrunedPaths) := by
  intro bs x s h
  obtain ⟨commits, _, h1, h⟩ := bind_eq_some_inv h
  obtain ⟨pow, _, h2, h⟩ := bind_eq_some_inv h
  obtain ⟨inputs, _, h3, h⟩ := bind_eq_some_inv h
  obtain ⟨steps, _, h4, h⟩ := bind_eq_some_inv h
  obtain ⟨fin, _, h5, h⟩ := bind_eq_some_inv h
  obtain ⟨q, _, h6, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encFriProofWith, List.append_assoc, felt_reads h6, vecReads extReads h5,
    vecReads commitStepReads h4, vecReads batchOpeningReads h3, vecReads felt_reads h2, vecReads capReads h1]

private theorem roundReads : Reads openedRound encOpenedRound :=
  vecReads (vecReads (vecReads extReads))

private theorem prepReads : Reads preprocessedRound encPreprocessedRound := by
  intro bs x s h
  obtain ⟨v, mid, hov, hv⟩ := bind_eq_some_inv h
  obtain ⟨tag, m1, htag, h⟩ := bind_eq_some_inv hov
  have he := (u8_reads htag).2
  split at h
  · rename_i hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv hv)
    simpa [hz, encPreprocessedRound] using he
  · split at h
    · rename_i ho
      obtain ⟨r, m2, hr, h⟩ := bind_eq_some_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
      change (if r.size = 0 then Decoder.fail else pure r) _ = some (x,s) at hv
      split at hv
      · exact (fail_ne_some hv).elim
      · rename_i hn
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv hv)
        simp [encPreprocessedRound, Array.isEmpty, hn, List.append_assoc, roundReads hr, ← ho, he]
    · exact (fail_ne_some h).elim

private theorem shardReads : Reads Wire.shardProof (encShardProofWith encPrunedPaths) := by
  intro bs x s h
  obtain ⟨active, _, ha, h⟩ := bind_eq_some_inv h
  obtain ⟨st1, _, h1, h⟩ := bind_eq_some_inv h
  obtain ⟨st2, _, h2, h⟩ := bind_eq_some_inv h
  obtain ⟨quot, _, hq, h⟩ := bind_eq_some_inv h
  obtain ⟨acc, _, he, h⟩ := bind_eq_some_inv h
  obtain ⟨degs, _, hd, h⟩ := bind_eq_some_inv h
  obtain ⟨opening, _, hf, h⟩ := bind_eq_some_inv h
  obtain ⟨oq, _, hoq, h⟩ := bind_eq_some_inv h
  obtain ⟨op, _, hop, h⟩ := bind_eq_some_inv h
  obtain ⟨o1, _, ho1, h⟩ := bind_eq_some_inv h
  obtain ⟨o2, _, ho2, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encShardProofWith, List.append_assoc, roundReads ho2, roundReads ho1, prepReads hop,
    roundReads hoq, friReads hf, vecReads (p := u8) (enc := encU8) (fun h => (u8_reads h).2) hd,
    vecReads extReads he, capReads hq, capReads h2, capReads h1, vecReads boolReads ha]

private theorem batchReads : Reads batch encBatch := by
  intro bs x s h
  obtain ⟨headers, _, hh, h⟩ := bind_eq_some_inv h
  obtain ⟨ms, _, hm, h⟩ := bind_eq_some_inv h
  obtain ⟨ps, _, hp, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encBatch, encBatchWith, List.append_assoc, vecReads shardReads hp,
    vecReads messageReads hm, vecReads headerReads hh]

private theorem pinnedReads : Reads Wire.pinnedBatch encPinnedBatch := by
  intro bs x s h
  obtain ⟨b, _, hb, h⟩ := bind_eq_some_inv h
  obtain ⟨pins, _, hp, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encPinnedBatch, List.append_assoc, vecReads (vecReads (vecReads extReads)) hp,
    batchReads hb]

/-- Successful pinned batch decoding determines the serialized proof, including its opening
rounds and pin values. -/
theorem pinnedBytesOfDecode {blob : ByteArray} {a : PinnedBatch} (h : decodeBatchPinned blob = some a) :
    encodeBatchPinned a = blob := run_reads pinnedReads h

private theorem pinCount (pins : Array (Array (Array GoldilocksExt3))) :
    (pinnedMessage pins : List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤
      (encOpenedRound pins).length := by
  have he (e : GoldilocksExt3) : 1 ≤ (encExt3 e).length := by
    simp [encExt3, encFelt, encU64, wireWordLen]
  have hrow (r : Array GoldilocksExt3) : (r.toList.map Observation.ext :
      List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤ (encVec encExt3 r).length := by
    have := cardinalLeFlat he r.toList
    simp only [List.length_map, vecLen]
    omega
  have hshard (s : Array (Array GoldilocksExt3)) :
      (s.toList.flatMap fun r => r.toList.map Observation.ext :
        List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤ (encVec (encVec encExt3) s).length := by
    have := flatLen hrow s.toList
    simp only [vecLen]; omega
  have := flatLen hshard pins.toList
  simp only [pinnedMessage, encOpenedRound, vecLen]
  omega

theorem pinnedMessage_length_le {b : ByteArray} {a : PinnedBatch} (h : decodeBatchPinned b = some a) :
    (pinnedMessage a.pinned : List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤ b.size := by
  rw [← pinnedBytesOfDecode h]
  change _ ≤ (encPinnedBatch a).toArray.size
  simp only [List.size_toArray, encPinnedBatch, List.length_append]
  exact (pinCount a.pinned).trans (Nat.le_add_left _ _)


private theorem sampleByteSize (s : ChallengerState) {m : Nat} (hm : 32 ≤ m)
    (hs : s.input.size ≤ m) :
    (s.sampleByte (blake3Transcript .v6Batch)).2.input.size ≤ m := by
  unfold ChallengerState.sampleByte
  split
  · exact hs
  · dsimp only; split <;> simpa only [blake3Transcript, digest_toBytes_size] using hm

private theorem sampleBytesSize (count : Nat) (shift acc : UInt64) (s : ChallengerState)
    {m : Nat} (hm : 32 ≤ m) (hs : s.input.size ≤ m) :
    (ChallengerState.sampleBytes (blake3Transcript .v6Batch) count shift acc s).2.input.size ≤ m := by
  induction count generalizing shift acc s with
  | zero => exact hs
  | succ n ih => exact ih _ _ _ (sampleByteSize s hm hs)

private theorem sampleBaseSize (fuel : Nat) {s t : ChallengerState} {x : Goldilocks} {m : Nat}
    (hm : 32 ≤ m) (hs : s.input.size ≤ m)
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
        exact sampleBytesSize 8 0 0 _ hm hs
      · exact ih (sampleBytesSize 8 0 0 _ hm hs) h

private theorem sampleExtSize (s : ChallengerState) {m : Nat} (hm : 32 ≤ m) (hs : s.input.size ≤ m) :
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
      have h1s := sampleBaseSize ChallengerState.rejectionFuel hm hs h1
      split at h
      · contradiction
      · next b s2 h2 =>
        have h2s := sampleBaseSize ChallengerState.rejectionFuel hm h1s h2
        split at h
        · contradiction
        · next c s3 h3 =>
          cases h
          exact sampleBaseSize ChallengerState.rejectionFuel hm h2s h3
  · exact hs

private theorem oneObservationSize (s : ChallengerState) (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (challenger3V6Batch.observe s o).input.size ≤ s.input.size + 32 := by
  have h := observeSize s [o]
  simpa only [Challenger.observeAll, List.foldl_cons, List.foldl_nil,
    List.length_singleton, Nat.mul_one] using h

private theorem lookupSize (s : ChallengerState) {m : Nat} (hm : 32 ≤ m) (hs : s.input.size ≤ m) :
    (lookupChallenges challenger3V6Batch s).2.2.input.size ≤ m + 64 := by
  let b := challenger3V6Batch.sampleExt s
  let sb := challenger3V6Batch.observe b.2 (.ext b.1)
  let g := challenger3V6Batch.sampleExt sb
  have hb : b.2.input.size ≤ m := sampleExtSize s hm hs
  have hsb : sb.input.size ≤ m + 32 := (oneObservationSize b.2 (.ext b.1)).trans (by omega)
  have hg : g.2.input.size ≤ m + 32 := sampleExtSize _ (by omega) hsb
  exact (oneObservationSize g.2 (.ext g.1)).trans (by omega)

abbrev afterPins (k : Key) (sys : System Goldilocks Digest) (a : PinnedBatch) : ChallengerState :=
  let z := challenger3V6Batch.sampleExt
    (challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage sys a.batch.preamble))
  challenger3V6Batch.observeAll z.2 (pinnedMessage a.pinned)

theorem pinSize_le_wire {kb b : ByteArray} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S) (ha : decodeBatchPinned b = some a) :
    (afterPins k S a).input.size ≤ 270 + 224 * kb.size + 64 * b.size := by
  have h1 := firstSize_le_wire hk hs ha
  have h2 := sampleExtSize _ (by omega) h1
  have h3 := pinnedMessage_length_le ha
  apply (observeSize _ (pinnedMessage a.pinned)).trans
  omega

private theorem shardAccCount (p : Wire.ShardProof) :
    p.intermediateAccumulators.size ≤ (encShardProofWith encPrunedPaths p).length := by
  have hf := cardinalLeFlat (enc := encExt3) (fun a => by simp [encExt3, encFelt, encU64, wireWordLen])
    p.intermediateAccumulators.toList
  simp only [Array.length_toList] at hf
  simp only [encShardProofWith, List.length_append, vecLen]
  omega

private theorem encodedMemberSize {p : Wire.ShardProof} (l : List Wire.ShardProof) (h : p ∈ l) :
      (encShardProofWith encPrunedPaths p).length ≤
        (l.flatMap (encShardProofWith encPrunedPaths)).length := by
    induction l with
    | nil => contradiction
    | cons v l ih =>
      simp only [List.mem_cons] at h
      simp only [List.flatMap_cons, List.length_append]
      rcases h with rfl | h
      · omega
      · have := ih h; omega

private theorem shardWireSize {blob : ByteArray} {a : PinnedBatch} {p : Wire.ShardProof}
    (h : decodeBatchPinned blob = some a) (hp : p ∈ a.batch.proofs) :
    (encShardProofWith encPrunedPaths p).length ≤ blob.size := by
  have hm := encodedMemberSize a.batch.proofs.toList (by simpa using hp)
  rw [← pinnedBytesOfDecode h]
  change _ ≤ (encPinnedBatch a).toArray.size
  simp only [List.size_toArray, encPinnedBatch, encBatch, encBatchWith, List.length_append, vecLen]
  omega

abbrev shardInput (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch) (i : Nat) :
    ChallengerState :=
  challenger3V6Batch.observe (lookupChallenges challenger3V6Batch (afterPins k S a)).2.2 (observeNat i)

theorem shardSize_le_wire {kb b : ByteArray} {k : Key} {S : System Goldilocks Digest}
    {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat) (hk : decodeKey kb = some k)
    (hs : k.toPinnedSystem = some S) (ha : decodeBatchPinned b = some a) (hp : p ∈ a.batch.proofs) :
    (challenger3V6Batch.observeAll (shardInput k S a i) (secondMessage p)).input.size ≤
      398 + 224 * kb.size + 96 * b.size := by
  have hb := lookupSize _ (by omega) (pinSize_le_wire hk hs ha)
  have hi := oneObservationSize (lookupChallenges challenger3V6Batch (afterPins k S a)).2.2 (observeNat i)
  have hacc := (shardAccCount p).trans (shardWireSize ha hp)
  apply (observeSize _ (secondMessage p)).trans
  change (shardInput k S a i).input.size + 32 * _ ≤ _
  simp only [shardInput, secondMessage, List.length_cons, List.length_map, Array.length_toList]
  omega


private theorem streamSizes {kb b : ByteArray} {claims : StarkWire.ByteList}
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) claims (ofBytes b.data.toList) = true) :
    kb.size < 2 ^ 40 ∧ b.size < 2 ^ 40 := by
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hf
  have h1 := (VerifierEntries.inputFits_iff _).mp hf.1.1 |>.1
  have h2 := (VerifierEntries.inputFits_iff _).mp hf.2 |>.1
  simpa only [byteListLen_ofBytes, Array.length_toList, ByteArray.size] using And.intro h1 h2

/-- The stream guards also cover the second batch hash input, after the values at the pinning
point have been absorbed. -/
theorem pinnedSize_of_streamsFit {kb b : ByteArray} {claims : StarkWire.ByteList} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} (hk : decodeKey kb = some k)
    (hs : k.toPinnedSystem = some S) (ha : decodeBatchPinned b = some a)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) claims (ofBytes b.data.toList) = true) :
    (afterPins k S a).input.size ≤ 1024 * 2 ^ 64 := by
  have ⟨_, _⟩ := streamSizes hf
  have h := pinSize_le_wire hk hs ha
  omega

/-- After the shard index, its lookup commitment and its accumulators, the challenger buffer
still fits for every decoded shard of the submitted proof. -/
theorem shardSize_of_streamsFit {kb b : ByteArray} {claims : StarkWire.ByteList} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S) (ha : decodeBatchPinned b = some a)
    (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) claims (ofBytes b.data.toList) = true) :
    (challenger3V6Batch.observeAll (shardInput k S a i) (secondMessage p)).input.size ≤ 1024 * 2 ^ 64 := by
  have ⟨_, _⟩ := streamSizes hf
  have h := shardSize_le_wire i hk hs ha hp
  omega


open Cryptix.CertiFRI.Fri

private theorem countLevels (cs : List ClaimRef) (n : Nat) (hn : ∀ c ∈ cs, c.logHeight ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (cs.filter (fun c => c.logHeight + j == n)).length = cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := hn c (by simp)
    have e (j : Nat) :
        ((c :: cs).filter (fun r => r.logHeight + j == n)).length =
          (if j = n - c.logHeight then 1 else 0) +
            (cs.filter (fun r => r.logHeight + j == n)).length := by
      by_cases h : j = n - c.logHeight
      · have he : c.logHeight + j = n := by omega
        rw [ite_eq_left h]
        simp only [List.filter_cons, beq_iff_eq, he, ite_true, List.length_cons]
        omega
      · have he : c.logHeight + j ≠ n := by omega
        simp [h, he]
    simp_rw [e]
    rw [Finset.sum_add_distrib, ih (fun r hr => hn r (by simp [hr]))]
    have hr : n - c.logHeight < n + 1 := by omega
    simp [Finset.mem_range, hr, Nat.add_comm]

/-- At most 33 levels contribute values. The checked tensor cap bounds the product of the
opening count and column width at each level by `2^32`. -/
theorem claimValuesSize_of_tensorCap {params : FriParams}
    {claims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    (hw : widthsUniform claims = true) (ht : tensorCapOk params (claimShape claims) = true) :
    (claimValues claims).size ≤ 33 * 2 ^ 32 := by
  let shape := claimShape claims
  let n := logMaxHeight params.logBlowup shape
  let opens := maxOpeningsPerHeight params.logBlowup shape
  let width := maxWidth shape
  have ⟨hn, hk⟩ : n ≤ 32 ∧ tensorNumChallenges width + tensorNumChallenges opens ≤ 32 := by
    change (decide (n ≤ 32) && decide (tensorNumChallenges width + tensorNumChallenges opens ≤ 32)) = true at ht
    exact ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp ht).1,
      of_decide_eq_true ((Bool.and_eq_true _ _).mp ht).2⟩
  have hpow (k : Nat) : k ≤ 2 ^ tensorNumChallenges k := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact lt_two_pow_tensorNumChallenges (Nat.lt_succ_self k)
  have hprod : opens * width ≤ 2 ^ 32 := by
    calc opens * width ≤ 2 ^ tensorNumChallenges opens * 2 ^ tensorNumChallenges width :=
           Nat.mul_le_mul (hpow _) (hpow _)
         _ = 2 ^ (tensorNumChallenges width + tensorNumChallenges opens) := by
           rw [pow_add, Nat.mul_comm]
         _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have hlevel (j : Nat) : (levelClaims params.logBlowup shape n j).length ≤ 2 ^ 32 := by
    have hcard := Fintype.card_le_of_injective (Exec.tensorCoord params shape j)
      (Exec.tensorCoord_injective params shape j)
    have h : (levelClaims params.logBlowup shape n j).length ≤ opens * width := by
      simpa only [Fintype.card_fin, Fintype.card_prod] using hcard
    exact h.trans hprod
  have hall := countLevels (claimRefs params.logBlowup shape) n fun c hc =>
    Exec.Extract.logHeight_le_logMaxHeight shape hc
  rw [Exec.Stark.size_claimValues_of_uniform params.logBlowup claims hw]
  change (claimRefs params.logBlowup shape).length ≤ _
  rw [← hall]
  calc _ ≤ ∑ _j ∈ Finset.range (n + 1), (2 ^ 32 : Nat) :=
         Finset.sum_le_sum fun j _ => hlevel j
       _ ≤ 33 * 2 ^ 32 := by simp; omega

private theorem finalSize (p : Wire.ShardProof) :
    p.openingProof.finalPoly.size ≤ (encShardProofWith encPrunedPaths p).length := by
  have hf := cardinalLeFlat (enc := encExt3) (fun e => by simp [encExt3, encFelt, encU64, wireWordLen])
    p.openingProof.finalPoly.toList
  simp only [Array.length_toList] at hf
  simp only [encShardProofWith, encFriProofWith, List.length_append, vecLen]
  omega

private theorem mainStateSize (p : Wire.ShardProof) (s : ChallengerState) {m : Nat}
    (hm : 32 ≤ m) (hs : (challenger3V6Batch.observeAll s (secondMessage p)).input.size ≤ m) :
    (mainChallenges challenger3V6Batch s p).state.input.size ≤ m + 32 := by
  let alpha := challenger3V6Batch.sampleExt (challenger3V6Batch.observeAll s (secondMessage p))
  have halpha : alpha.2.input.size ≤ m := sampleExtSize _ hm hs
  apply sampleExtSize _ (by omega)
  exact (oneObservationSize alpha.2 (.digest p.quotientCommit)).trans (by omega)

/-- The PCS buffer check follows from the guarded streams and the ordinary uniform-width and
tensor-cap checks for the shard. The bound includes the FRI final polynomial and round arities. -/
private theorem pcsSize_of_lengths {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {p : Wire.ShardProof} (i n : Nat) (hn : n < 2 ^ 60)
    (hsecond : (challenger3V6Batch.observeAll (shardInput k S a i) (secondMessage p)).input.size ≤ n)
    (hpoly : 24 * p.openingProof.finalPoly.size ≤ 2 ^ 60)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) (hw : widthsUniform claims = true)
    (ht : tensorCapOk S.fri (claimShape claims) = true) :
    (challenger3V6Batch.observeAll (mainChallenges challenger3V6Batch (shardInput k S a i) p).state
      ((claimValues claims).toList.map Observation.ext)).input.size + 24 * p.openingProof.finalPoly.size +
        8 * numRounds S.fri (claimShape claims) + 80 ≤ 1024 * 2 ^ 64 := by
  have hstate := mainStateSize p (shardInput k S a i) (by omega : 32 ≤ n + 32) (by omega : _ ≤ n + 32)
  have hcount := claimValuesSize_of_tensorCap hw ht
  have hheight : logMaxHeight S.fri.logBlowup (claimShape claims) ≤ 32 := by
    simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1
  have hround : numRounds S.fri (claimShape claims) ≤ 32 :=
    (Nat.sub_le _ _).trans hheight
  have hobs := observeSize (mainChallenges challenger3V6Batch (shardInput k S a i) p).state
    ((claimValues claims).toList.map Observation.ext)
  simp only [List.length_map, Array.length_toList] at hobs
  omega


theorem pcsSize_of_streamsFit {kb b : ByteArray} {publicClaims : StarkWire.ByteList} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S) (ha : decodeBatchPinned b = some a)
    (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims (ofBytes b.data.toList) = true)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) (hw : widthsUniform claims = true)
    (ht : tensorCapOk S.fri (claimShape claims) = true) :
    (challenger3V6Batch.observeAll (mainChallenges challenger3V6Batch (shardInput k S a i) p).state
      ((claimValues claims).toList.map Observation.ext)).input.size + 24 * p.openingProof.finalPoly.size +
        8 * numRounds S.fri (claimShape claims) + 80 ≤ 1024 * 2 ^ 64 := by
  have ⟨_, _⟩ := streamSizes hf
  have hfinal := (finalSize p).trans (shardWireSize ha hp)
  apply pcsSize_of_lengths i (398 + 224 * kb.size + 96 * b.size) (by omega)
    (shardSize_le_wire i hk hs ha hp) (by omega) claims hw ht

/-- The fourth runnable buffer check, using the same claims, transcript state and proof as the
pinned shard verifier. The shape, fixed-trace, pin-width and tensor-cap conditions are independent
of the BLAKE3 buffer-size check. -/
theorem pcsBufferOk_of_streamsFit {qlog : Circuit Goldilocks → Nat}
    {kb b : ByteArray} {publicClaims : StarkWire.ByteList} {k : Key} {S : System Goldilocks Digest}
    {a : PinnedBatch} {p : Wire.ShardProof} {i : Nat}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S) (ha : decodeBatchPinned b = some a)
    (hp : a.batch.proofs[i]? = some p)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims (ofBytes b.data.toList) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (shardClaims k S a i p)) = true) :
    pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) p).state S.fri
      (shardClaims k S a i p) p.openingProof = true := by
  apply decide_eq_true
  exact pcsSize_of_streamsFit i hk hs ha (Array.mem_of_getElem? hp) hf _
    (Exec.Stark.widthsUniform_openingClaimsPinnedWith S p hshape hfixed _ _ _ hpins) ht

/-- A range leaf supplies the full preamble and pins in one stream, and only the local shard
proofs in the other. Its shard index in the global preamble may exceed the local vector size. -/
structure RangeWire (preBytes shardBytes : List UInt8) (a : PinnedBatch) : Prop where
  preamble : ∃ mid tail,
    vec Wire.shardHeader preBytes = some (a.batch.preamble.headers, mid) ∧
    vec Wire.batchMessage mid = some (a.batch.preamble.messages, tail) ∧
    openedRound tail = some (a.pinned, [])
  shards : vec Wire.shardProof shardBytes = some (a.batch.proofs, [])

/-- Four runnable buffer bounds from the three separately guarded range streams. -/
theorem rangeSizes_of_streamsFit {qlog : Circuit Goldilocks → Nat}
    {kb : ByteArray} {preBytes shardBytes : List UInt8} {k : Key} {S : System Goldilocks Digest}
    {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hr : RangeWire preBytes shardBytes a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes preBytes) (ofBytes shardBytes) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (shardClaims k S a i p)) = true) :
    (challenger3V6Batch.observeAll (v6BatchInit k) (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 ∧
    (afterPins k S a).input.size ≤ 1024 * 2 ^ 64 ∧
    (challenger3V6Batch.observeAll (shardInput k S a i) (secondMessage p)).input.size ≤ 1024 * 2 ^ 64 ∧
    pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) p).state S.fri
      (shardClaims k S a i p) p.openingProof = true := by
  obtain ⟨mid, tail, hh, hm, hrnd⟩ := hr.preamble
  have h1 := congrArg List.length (vecReads headerReads hh)
  have h2 := congrArg List.length (vecReads messageReads hm)
  have h3 := congrArg List.length (roundReads hrnd)
  have h4 := congrArg List.length (vecReads shardReads hr.shards)
  have h5 := encodedMemberSize a.batch.proofs.toList (by simpa using hp)
  have ph := flatLen headerLength a.batch.preamble.headers.toList
  have pm := flatLen messageLength a.batch.preamble.messages.toList
  have pn := pinCount a.pinned
  simp only [List.length_append, List.length_nil, Nat.add_zero, vecLen] at h1 h2 h4
  simp only [List.length_append, List.length_nil, Nat.add_zero] at h3
  have hobs : (preambleObs a.batch.preamble).length ≤ preBytes.length := by
    simp only [preambleObs, List.length_append, List.length_cons]
    omega
  have hfirst := firstSize_of_obs hk hs hobs
  have hpin : (afterPins k S a).input.size ≤ 270 + 224 * kb.size + 64 * preBytes.length := by
    have := sampleExtSize _ (by omega) hfirst
    apply (observeSize _ (pinnedMessage a.pinned)).trans
    omega
  have shrBound : (encShardProofWith encPrunedPaths p).length ≤ shardBytes.length := by omega
  let n := 398 + 224 * kb.size + 64 * preBytes.length + 32 * shardBytes.length
  have hsecond : (challenger3V6Batch.observeAll (shardInput k S a i) (secondMessage p)).input.size ≤ n := by
    have := lookupSize _ (by omega) hpin
    have := oneObservationSize (lookupChallenges challenger3V6Batch (afterPins k S a)).2.2 (observeNat i)
    have := (shardAccCount p).trans shrBound
    apply (observeSize _ (secondMessage p)).trans
    change (shardInput k S a i).input.size + 32 * _ ≤ _
    simp only [shardInput, secondMessage, List.length_cons, List.length_map, Array.length_toList]
    dsimp [n]
    omega
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hf
  have hv := ((VerifierEntries.inputFits_iff _).mp hf.1.1).1
  have hpre := ((VerifierEntries.inputFits_iff _).mp hf.1.2).1
  have hsh := ((VerifierEntries.inputFits_iff _).mp hf.2).1
  simp only [byteListLen_ofBytes, Array.length_toList] at hv hpre hsh
  change kb.size < 2 ^ 40 at hv
  have hlim : n < 2 ^ 60 := by dsimp [n]; omega
  refine ⟨by omega, by omega, by omega, decide_eq_true ?_⟩
  apply pcsSize_of_lengths i n hlim hsecond _ _ _ ht
  · have := (finalSize p).trans shrBound
    omega
  · exact Exec.Stark.widthsUniform_openingClaimsPinnedWith S p hshape hfixed _ _ _ hpins

open StarkWire AggregatePure in
/-- The range leaf's actual pinned preamble and local vector readers produce the typed values
to which the buffer bounds apply. Canonical activation bits, witnesses and opening values are
the same local hypotheses as for the full-batch decoder bridge. -/
theorem rangeWire_of_readers (d : DigestBytes) (preBytes shardBytes : List UInt8) (n : Nat)
    (hr : (aggrCheckPreamble d 1 (ofBytes preBytes)).ok ≠ 0)
    (hcanon : ∀ h ∈ shardHeaderListToList (aggrCheckPreamble d 1 (ofBytes preBytes)).headers,
        HeaderOk h)
    (hc : (readCount (ofBytes shardBytes)).ok ≠ 0)
    (hn : (readCount (ofBytes shardBytes)).val = n)
    (hp : (readShardProofVecN (readCount (ofBytes shardBytes)).rest n).ok ≠ 0)
    (he : (readShardProofVecN (readCount (ofBytes shardBytes)).rest n).rest = .nil)
    (hpc : ∀ p ∈ shardProofListToList (readShardProofVecN (readCount (ofBytes shardBytes)).rest n).val,
        ShardOk p) :
    ∃ a, RangeWire preBytes shardBytes a ∧
      LRel HeaderRel (shardHeaderListToList (aggrCheckPreamble d 1 (ofBytes preBytes)).headers)
        a.batch.preamble.headers.toList ∧
      LRel MessageRel (batchMessageListToList (aggrCheckPreamble d 1 (ofBytes preBytes)).messages)
        a.batch.preamble.messages.toList ∧
      RoundRel (aggrCheckPreamble d 1 (ofBytes preBytes)).pinned a.pinned ∧
      LRel ShardRel (shardProofListToList (readShardProofVecN (readCount (ofBytes shardBytes)).rest n).val)
        a.batch.proofs.toList := by
  have hvec : readShardProofVec (ofBytes shardBytes) =
      readShardProofVecN (readCount (ofBytes shardBytes)).rest n := by
    simp [readShardProofVec, hc, hn]
  obtain ⟨ps, endS, hps, psRel, heS⟩ := eb_shards shardBytes (by simpa only [hvec] using hp)
    (by simpa only [hvec] using hpc)
  dsimp only at heS psRel
  rw [hvec, he] at heS
  have := ofBytes_eq_nil heS.symm
  subst endS
  rw [hvec] at psRel
  unfold aggrCheckPreamble at hr hcanon ⊢
  simp only [readPinnedValues, beq_self_eq_true, ↓reduceIte] at hr hcanon ⊢
  generalize hH : readShardHeaderVec (ofBytes preBytes) = rH at hr hcanon ⊢
  generalize hM : readBatchMessageVec rH.rest = rM at hr hcanon ⊢
  generalize hP : readOpenedRound rM.rest = rP at hr hcanon ⊢
  by_cases hd : digestBytesEq (bytesToAddr (ofBytes preBytes)) d = 0
  · simp [hd] at hr
  by_cases hH0 : rH.ok = 0
  · simp [hd, hH0] at hr
  by_cases hM0 : rM.ok = 0
  · simp [hd, hH0, hM0] at hr
  by_cases hP0 : rP.ok = 0
  · simp [hd, hH0, hM0, hP0] at hr
  cases hrest : rP.rest with
  | cons x xs => simp [hd, hH0, hM0, hP0, hrest] at hr
  | nil =>
    simp [hd, hH0, hM0, hP0, hrest] at hcanon ⊢
    obtain ⟨hs, mid, hhs, hsRel, heH⟩ := eb_headers preBytes (by simpa only [hH] using hH0)
      (by simpa only [hH] using hcanon)
    dsimp only at hsRel heH
    rw [hH] at hsRel heH
    have hM' : readBatchMessageVec (ofBytes mid) = rM := heH ▸ hM
    obtain ⟨ms, tail, hms, msRel, heM⟩ := eb_messages mid (by simpa only [hM'] using hM0)
      (fun _ _ => trivial)
    dsimp only at msRel heM
    rw [hM'] at msRel heM
    have hP' : readOpenedRound (ofBytes tail) = rP := heM ▸ hP
    obtain ⟨pins, endP, hpins, pinsRel, heP⟩ := eb_round tail (by simpa only [hP'] using hP0)
      (round_trivial _)
    dsimp only at pinsRel heP
    rw [hP'] at pinsRel heP
    rw [hrest] at heP
    have := ofBytes_eq_nil heP.symm
    subst endP
    exact ⟨⟨⟨⟨hs, ms⟩, ps⟩, pins⟩, ⟨⟨mid, tail, hhs, hms, hpins⟩, hps⟩, hsRel, msRel, pinsRel, psRel⟩

end WireBridge.TranscriptBuffers

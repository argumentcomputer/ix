import IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG
import IxCCAiur.Compression.WireBridge.Transcript

/-! # Oracle-Parametric Fiat–Shamir Transcript Bridges (`WireBridgeG.TranscriptG`)

Lifts the challenger- and hash-touching declarations of `IxCCAiur.Compression.WireBridge.Transcript`
from concrete keyed BLAKE3 (`challenger3V6Batch`, `pinnedFiatShamir`, `shardFiatShamir`,
`batchFiatShamir`) to an arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn` (`Cryptix.CertiFRI.P3.ByteOracle.challengerOf .v6Batch G`,
`pinnedFiatShamirG G`, `shardFiatShamirG G`, `batchFiatShamirG G`), reusing all hash-free byte
encoding and decoder lemmas from `WireBridge.Transcript` and the oracle-parametric challenger
bridges from `CompressWrapCoreSpecG`.

All public declarations live in `namespace WireBridgeG`, with the reducible challenger abbreviation
scoped to `WireBridgeG.TranscriptG` to avoid cross-module collisions when sibling oracle-bridge
modules are imported together.
-/

set_option autoImplicit false

namespace WireBridgeG

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.CertiFRI.P3.Encoding

namespace TranscriptG

/-- Oracle-parameterized `Cryptix.CertiFRI.P3.challenger3V6Batch` for domain `.v6Batch`. -/
abbrev challenger3V6BatchOf (G : ByteOracleFn) :
    Challenger Cryptix.CertiFRI.P3.ChallengerState Goldilocks GoldilocksExt3 Digest :=
  ByteOracle.challengerOf .v6Batch G

end TranscriptG

/-! ## Observations and initial state -/

/-- Non-empty `observeAll` against `ByteOracle.challengerOf .v6Batch G` absorbs `obs3ListBytes`. -/
theorem observeAll_v6Of (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (ByteOracle.challengerOf .v6Batch G).observeAll s (o :: l) =
      s.observeBytes (obs3ListBytes (o :: l)) :=
  observeAll3_eq (ByteOracle.transcriptOf .v6Batch G) s o l

/-- Any non-empty list observation absorbs its serialized `obs3ListBytes` under arbitrary `G`. -/
theorem observeAll_ne_nilOf (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest)) (hl : l ≠ []) :
    (ByteOracle.challengerOf .v6Batch G).observeAll s l = s.observeBytes (obs3ListBytes l) :=
  challengerOf_observeAll_ne_nil G s l hl

/-- Single-observation absorption under `ByteOracle.challengerOf .v6Batch G`. -/
theorem observe_v6Of (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (ByteOracle.challengerOf .v6Batch G).observe s o = s.observeBytes (obs3Bytes o) :=
  challengerOf_observe G s o

/-- `v6BatchInit k` is independent of `G`: initializing with `ByteOracle.challengerOf .v6Batch G`
produces the exact same `ChallengerState`. -/
theorem v6BatchInit_eq_observeAllOf (G : ByteOracleFn) (k : Key) :
    (ByteOracle.challengerOf .v6Batch G).observeAll
        (Cryptix.CertiFRI.P3.ChallengerState.new (v6Seed k.params))
        [observeNat 3, observeNat 2, .digest k.vkDigest] = v6BatchInit k :=
  challengerOf_observeAll_eq G _ _

/-! ## The pinned batch transcript -/

/-- `β`, `γ` and the forked transcript of `pinnedFiatShamirG G`, from state `st` and `z₀`. -/
def lookupTailG (G : ByteOracleFn) (z0 : ExtGl) (st : CompressWrapPure.ChallengerState) :
    BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let sl := chSampleExtG G st
  if sl.ok == 0 then bad
  else
    let inp6 := byteListAppend sl.state.input
      (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
    let sf := chSampleExtG G { input := inp6, output := .nil }
    if sf.ok == 0 then bad
    else
      let inp7 := byteListAppend sf.state.input
        (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
      { ok := 1, z0 := z0, lch := sl.val, fch := sf.val, input := inp7 }

theorem lookupTailG_keyedDigest (z0 : ExtGl) (st : CompressWrapPure.ChallengerState) :
    lookupTailG keyedDigest z0 st = lookupTail z0 st := by
  unfold lookupTailG lookupTail
  simp only [chSampleExtG_keyedDigest]

theorem pinnedFiatShamirG_eq (G : ByteOracleFn) (tl : U64List) (prep : DigestBytesList)
    (hs : ShardHeaderList) (ms : BatchMessageList) (pinned : OpenedRound) :
    pinnedFiatShamirG G tl prep hs ms pinned =
      if (chSampleExtG G ⟨preambleInput tl prep hs ms, .nil⟩).ok == 0 then
        { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
      else
        lookupTailG G (chSampleExtG G ⟨preambleInput tl prep hs ms, .nil⟩).val
          (pinState (chSampleExtG G ⟨preambleInput tl prep hs ms, .nil⟩).state
            (roundOnto pinned .nil)) := by
  unfold pinnedFiatShamirG lookupTailG pinState preambleInput
  generalize roundOnto pinned ByteList.nil = r
  cases r <;> dsimp only

theorem pinState_relOf (G : ByteOracleFn) {sz : CompressWrapPure.ChallengerState}
    {t0 : Cryptix.CertiFRI.P3.ChallengerState} (hr : ChallengerRel sz t0) (hl : byteListLen sz.input = 32)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest))
    (hsz : ((ByteOracle.challengerOf .v6Batch G).observeAll t0 l).input.size ≤ 1024 * 2 ^ 64) :
    ChallengerRel (pinState sz (ofUInt8List (obs3ListBytes l).data.toList))
        ((ByteOracle.challengerOf .v6Batch G).observeAll t0 l) ∧
      ((pinState sz (ofUInt8List (obs3ListBytes l).data.toList)).output = .nil ∨
        byteListLen (pinState sz (ofUInt8List (obs3ListBytes l).data.toList)).input = 32) := by
  cases l with
  | nil => exact ⟨hr, Or.inr hl⟩
  | cons o l =>
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, (obs3ListBytes (o :: l)).data.toList = b :: rest := by
      cases hx : (obs3ListBytes (o :: l)).data.toList with
      | nil => exact absurd hx obs3ListBytes_ne_nil
      | cons b rest => exact ⟨b, rest, rfl⟩
    rw [observeAll_v6Of] at hsz ⊢
    have ha := challengerRel_absorb hr _ hsz
    rw [hbr] at ha ⊢
    exact ⟨ha, Or.inl rfl⟩

theorem lookupTail_bridgeOf (G : ByteOracleFn) {z0 : ExtGl} {st : CompressWrapPure.ChallengerState}
    {S : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st S)
    (hP : st.output = .nil ∨ byteListLen st.input = 32) (hok : (lookupTailG G z0 st).ok = 1) :
    (lookupTailG G z0 st).z0 = z0 ∧
      (lookupTailG G z0 st).lch =
        extGlOf (lookupChallenges (ByteOracle.challengerOf .v6Batch G) S).1 ∧
      (lookupTailG G z0 st).fch =
        extGlOf (lookupChallenges (ByteOracle.challengerOf .v6Batch G) S).2.1 ∧
      ChallengerRel { input := (lookupTailG G z0 st).input, output := .nil }
        (lookupChallenges (ByteOracle.challengerOf .v6Batch G) S).2.2 := by
  unfold lookupTailG at hok ⊢
  dsimp only at hok ⊢
  generalize hSL : chSampleExtG G st = sl at hok ⊢
  have o1 : sl.ok = 1 := by
    rcases hSL ▸ chSampleExtG_ok01 G st with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sl.ok == 0) = true) by simp [o1])] at hok ⊢
  obtain ⟨e1, t1, hbeta, hv1, hw1, hr1⟩ := chSampleExtG_spec G hrel (hSL ▸ o1)
  have hl1 := chSampleExtG_len G _ hP (hSL ▸ o1)
  rw [hSL] at hv1 hw1 hr1 hl1
  have hr1' := challengerRel_absorb hr1 (obs3Bytes (.ext e1 :
    Observation Goldilocks GoldilocksExt3 Digest)) (by
      rw [observeBytes_size, rel_size hr1, hl1, obs3Bytes_size]; simp [obs3Width])
  have hb1 : u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)) =
      ofUInt8List (obs3Bytes (.ext e1 :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, hw1, List.append_nil]
  rw [hb1] at hok ⊢
  generalize hSF : chSampleExtG G
      { input := byteListAppend sl.state.input
          (ofUInt8List (obs3Bytes (.ext e1 :
            Observation Goldilocks GoldilocksExt3 Digest)).data.toList)
        output := .nil } = sf at hok ⊢
  have o2 : sf.ok = 1 := by
    rcases hSF ▸ chSampleExtG_ok01 G _ with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sf.ok == 0) = true) by simp [o2])]
  obtain ⟨e2, t2, hgamma, hv2, hw2, hr2⟩ := chSampleExtG_spec G hr1' (hSF ▸ o2)
  have hl2 := chSampleExtG_len G _ (Or.inl rfl) (hSF ▸ o2)
  rw [hSF] at hv2 hw2 hr2 hl2
  have hr2' := challengerRel_absorb hr2 (obs3Bytes (.ext e2 :
    Observation Goldilocks GoldilocksExt3 Digest)) (by
      rw [observeBytes_size, rel_size hr2, hl2, obs3Bytes_size]; simp [obs3Width])
  have hb2 : u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)) =
      ofUInt8List (obs3Bytes (.ext e2 :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, hw2, List.append_nil]
  have hlc : lookupChallenges (ByteOracle.challengerOf .v6Batch G) S =
      (e1, e2, t2.observeBytes (obs3Bytes (.ext e2 :
        Observation Goldilocks GoldilocksExt3 Digest))) := by
    simp only [lookupChallenges, hbeta, observe_v6Of, hgamma]
  rw [hlc, hb2]
  exact ⟨rfl, hv1, hv2, hr2'⟩

private theorem preambleInput_relOf (G : ByteOracleFn) {k : Key} {sys : System Goldilocks Digest}
    {m : SysKey} {pre : BatchPreamble Goldilocks Digest} {hs : ShardHeaderList}
    {ms : BatchMessageList}
    (hkey : ∀ L, v6SeedTagOnto (u64ListOnto m.transcriptLimbs (ofUInt8List L)) =
      ofUInt8List ((v6BatchInit k).input.data.toList ++ (obs3ListBytes (shapeMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hfix : ∀ L, capOnto (optCommitCap m.prepCommit) (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (fixedMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hh : LRel HeaderRel (shardHeaderListToList hs) pre.headers.toList)
    (hm : LRel MessageRel (batchMessageListToList ms) pre.messages.toList)
    (hb : PreambleB hs ms)
    (hsz0 : ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pre)).input.size ≤ 1024 * 2 ^ 64) :
    preambleInput m.transcriptLimbs (optCommitCap m.prepCommit) hs ms =
      ofUInt8List ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pre)).input.data.toList ∧
    ChallengerRel
      { input := ofUInt8List ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
          (batchFirstMessage sys pre)).input.data.toList
        output := .nil }
      ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pre)) := by
  generalize hS0 :
      (ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pre) = s0 at hsz0 ⊢
  obtain ⟨_, _, hiex⟩ := v6BatchInit_spec k
  have hbf : (batchFirstMessage sys pre : List (Observation Goldilocks GoldilocksExt3 Digest)) ≠
      [] := by
    rw [batchFirstMessage_eq]; simp [shapeMessage]
  have hs0 : s0 = (v6BatchInit k).observeBytes (obs3ListBytes (batchFirstMessage sys pre)) := by
    rw [← hS0, observeAll_ne_nilOf G _ _ hbf]
  refine ⟨?_, challengerRel_init rfl (by rw [hs0]; rfl) (by rw [hs0]; exact hiex) hsz0⟩
  unfold preambleInput
  rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_preamble hh hm hb, hfix, hkey]
  apply congrArg ofUInt8List
  rw [hs0]
  simp only [Cryptix.CertiFRI.P3.ChallengerState.observeBytes, ByteArray.data_append, Array.toList_append,
    batchFirstMessage_eq, obs3ListBytes_append, List.append_nil, List.append_assoc]

/-- **The batch challenges under stage-1 pinning (arbitrary `G`).** Lifts
`WireBridge.pinnedFiatShamir_bridge` to `pinnedFiatShamirG G` against
`ByteOracle.challengerOf .v6Batch G`. -/
theorem pinnedFiatShamirG_bridge (G : ByteOracleFn) {k : Key} {sys : System Goldilocks Digest}
    {m : SysKey} {pre : BatchPreamble Goldilocks Digest}
    {pinned : Array (Array (Array GoldilocksExt3))}
    {hs : ShardHeaderList} {ms : BatchMessageList} {pins : OpenedRound}
    (hkey : ∀ L, v6SeedTagOnto (u64ListOnto m.transcriptLimbs (ofUInt8List L)) =
      ofUInt8List ((v6BatchInit k).input.data.toList ++ (obs3ListBytes (shapeMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hfix : ∀ L, capOnto (optCommitCap m.prepCommit) (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (fixedMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hh : LRel HeaderRel (shardHeaderListToList hs) pre.headers.toList)
    (hm : LRel MessageRel (batchMessageListToList ms) pre.messages.toList)
    (hb : PreambleB hs ms) (hp : RoundRel pins pinned)
    (hsz0 : ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pre)).input.size ≤ 1024 * 2 ^ 64)
    (hsz1 : ((ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).sampleExt
        ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
          (batchFirstMessage sys pre))).2
      (pinnedMessage pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (pinnedFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).ok = 1) :
    (pinnedFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).z0 =
        extGlOf ((ByteOracle.challengerOf .v6Batch G).sampleExt
          ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
            (batchFirstMessage sys pre))).1 ∧
      (pinnedFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).lch =
        extGlOf (lookupChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observeAll
            ((ByteOracle.challengerOf .v6Batch G).sampleExt
              ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
                (batchFirstMessage sys pre))).2 (pinnedMessage pinned))).1 ∧
      (pinnedFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).fch =
        extGlOf (lookupChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observeAll
            ((ByteOracle.challengerOf .v6Batch G).sampleExt
              ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
                (batchFirstMessage sys pre))).2 (pinnedMessage pinned))).2.1 ∧
      ChallengerRel
        { input := (pinnedFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit)
            hs ms pins).input
          output := .nil }
        (lookupChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observeAll
            ((ByteOracle.challengerOf .v6Batch G).sampleExt
              ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
                (batchFirstMessage sys pre))).2 (pinnedMessage pinned))).2.2 := by
  obtain ⟨hinp, hrel0⟩ := preambleInput_relOf G hkey hfix hh hm hb hsz0
  generalize hS0 :
      (ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pre) = s0 at hinp hrel0 hsz1 ⊢
  have hpins : roundOnto pins .nil = ofUInt8List (obs3ListBytes (pinnedMessage pinned :
      List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList := by
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_round _ _ _ hp, pinnedMessage_bytes,
      List.append_nil]
  rw [pinnedFiatShamirG_eq, hinp, hpins] at hok ⊢
  generalize hSZ : chSampleExtG G
      { input := ofUInt8List s0.input.data.toList, output := .nil } = sz at hok ⊢
  have o0 : sz.ok = 1 := by
    rcases hSZ ▸ chSampleExtG_ok01 G _ with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sz.ok == 0) = true) by simp [o0])] at hok ⊢
  obtain ⟨e0, t0, hz, hv0, -, hr0⟩ := chSampleExtG_spec G hrel0 (hSZ ▸ o0)
  have hl0 := chSampleExtG_len G _ (Or.inl rfl) (hSZ ▸ o0)
  rw [hSZ] at hv0 hr0 hl0
  rw [hz] at hsz1 ⊢
  obtain ⟨hrst, hpst⟩ := pinState_relOf G hr0 hl0 (pinnedMessage pinned) hsz1
  obtain ⟨hz0, hb1, hb2, hb3⟩ := lookupTail_bridgeOf G hrst hpst hok
  exact ⟨by rw [hz0, hv0], hb1, hb2, hb3⟩

/-- **The batch challenges from the bytes of a pinned key and batch (arbitrary `G`).** Lifts
`WireBridge.pinnedFiatShamir_of_bytes` to `pinnedFiatShamirG G`. -/
theorem pinnedFiatShamirG_of_bytes (G : ByteOracleFn) (b p : ByteArray) {k : Key}
    {sys : System Goldilocks Digest} {pb : PinnedBatch} (hk : decodeKey b = some k)
    (hs : k.toPinnedSystem = some sys) (h : (readSystem (ofBytes b.data.toList)).ok = 1)
    (hp : (readBatchProof 1 (ofBytes p.data.toList)).ok = 1)
    (hrel : PinnedBatchRel (readBatchProof 1 (ofBytes p.data.toList)).val pb)
    (hsz0 : ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pb.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hsz1 : ((ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).sampleExt
        ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
          (batchFirstMessage sys pb.batch.preamble))).2
      (pinnedMessage pb.pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (pinnedFiatShamirG G (readSystem (ofBytes b.data.toList)).val.transcriptLimbs
      (optCommitCap (readSystem (ofBytes b.data.toList)).val.prepCommit)
      (readBatchProof 1 (ofBytes p.data.toList)).val.headers
      (readBatchProof 1 (ofBytes p.data.toList)).val.messages
      (readBatchProof 1 (ofBytes p.data.toList)).val.pinned).ok = 1) :
    let out := pinnedFiatShamirG G (readSystem (ofBytes b.data.toList)).val.transcriptLimbs
      (optCommitCap (readSystem (ofBytes b.data.toList)).val.prepCommit)
      (readBatchProof 1 (ofBytes p.data.toList)).val.headers
      (readBatchProof 1 (ofBytes p.data.toList)).val.messages
      (readBatchProof 1 (ofBytes p.data.toList)).val.pinned
    let z := (ByteOracle.challengerOf .v6Batch G).sampleExt
      ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pb.batch.preamble))
    let lc := lookupChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observeAll z.2 (pinnedMessage pb.pinned))
    out.z0 = extGlOf z.1 ∧ out.lch = extGlOf lc.1 ∧ out.fch = extGlOf lc.2.1 ∧
      ChallengerRel { input := out.input, output := .nil } lc.2.2 := by
  have hk' : run key b = some k := by
    unfold decodeKey at hk
    split at hk
    · rename_i k' hk'
      split at hk
      · cases hk; exact hk'
      · cases hk
    · cases hk
  obtain ⟨-, -, hcm, -⟩ := readSystem_decodeKey b hk h
  obtain ⟨⟨hhr, hmr, -⟩, hpr⟩ := hrel
  exact pinnedFiatShamirG_bridge G
    (readSystem_transcript b hk' h (pinnedSystem_spec hs).1)
    (onto_fixed hcm hs) hhr hmr (readBatchProof_preambleB 1 _ hp) hpr hsz0 hsz1 hok

/-! ## The unpinned batch transcript -/

/-- `batchFiatShamirG G` shares the exact same `β`, `γ`, and forked-transcript loop as
`lookupTailG G extZero` on `preambleInput`. -/
theorem batchFiatShamirG_eq (G : ByteOracleFn) (tl : U64List) (prep : DigestBytesList)
    (hs : ShardHeaderList) (ms : BatchMessageList) :
    let t := lookupTailG G extZero ⟨preambleInput tl prep hs ms, .nil⟩
    batchFiatShamirG G tl prep hs ms =
      { ok := t.ok, lch := t.lch, fch := t.fch, input := t.input } := by
  dsimp only
  unfold batchFiatShamirG lookupTailG preambleInput
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- **Unpinned batch challenges (arbitrary `G`).** If `batchFiatShamirG G` accepts, its `β`, `γ`,
and forked transcript match `lookupChallenges (ByteOracle.challengerOf .v6Batch G)` after
`batchFirstMessage`. -/
theorem batchFiatShamirG_bridge (G : ByteOracleFn) {k : Key} {sys : System Goldilocks Digest}
    {m : SysKey} {pre : BatchPreamble Goldilocks Digest} {hs : ShardHeaderList}
    {ms : BatchMessageList}
    (hkey : ∀ L, v6SeedTagOnto (u64ListOnto m.transcriptLimbs (ofUInt8List L)) =
      ofUInt8List ((v6BatchInit k).input.data.toList ++ (obs3ListBytes (shapeMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hfix : ∀ L, capOnto (optCommitCap m.prepCommit) (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (fixedMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hh : LRel HeaderRel (shardHeaderListToList hs) pre.headers.toList)
    (hm : LRel MessageRel (batchMessageListToList ms) pre.messages.toList)
    (hb : PreambleB hs ms)
    (hsz0 : ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pre)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (batchFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms).ok = 1) :
    let out := batchFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms
    let lc := lookupChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k) (batchFirstMessage sys pre))
    out.lch = extGlOf lc.1 ∧ out.fch = extGlOf lc.2.1 ∧
      ChallengerRel { input := out.input, output := .nil } lc.2.2 := by
  obtain ⟨hinp, hrel0⟩ := preambleInput_relOf G hkey hfix hh hm hb hsz0
  have heq := batchFiatShamirG_eq G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms
  dsimp only at heq ⊢
  rw [heq] at hok ⊢
  rw [hinp] at hok ⊢
  obtain ⟨-, h1, h2, h3⟩ := lookupTail_bridgeOf G hrel0 (Or.inl rfl) hok
  exact ⟨h1, h2, h3⟩

/-! ## The shard transcript -/

/-- **The shard challenges (arbitrary `G`).** Lifts `WireBridge.shardFiatShamir_bridge` to
`shardFiatShamirG G` against `ByteOracle.challengerOf .v6Batch G`. -/
theorem shardFiatShamirG_bridge (G : ByteOracleFn) {input : ByteList}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel { input := input, output := .nil } s)
    {shard : Nat} (hsh : shard < 2 ^ 32) {IP CP : Type}
    {proof : Stark.Proof Goldilocks GoldilocksExt3 Digest IP CP}
    {s2 q : DigestBytesList} {accs : ExtGlList}
    (hs2 : CapRel s2 proof.stage2Commit) (hq : CapRel q proof.quotientCommit)
    (hacc : ExtListRel accs proof.intermediateAccumulators)
    (hsz : ((ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage proof)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (shardFiatShamirG G input shard s2 q accs).ok = 1) :
    (shardFiatShamirG G input shard s2 q accs).alpha =
        extGlOf (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) proof).alpha ∧
      (shardFiatShamirG G input shard s2 q accs).zeta =
        extGlOf (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) proof).zeta ∧
      ∃ o, ChallengerRel
        { input := (shardFiatShamirG G input shard s2 q accs).postZetaInput
          output := o }
        (mainChallenges (ByteOracle.challengerOf .v6Batch G)
          ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard)) proof).state := by
  have hobs : (ByteOracle.challengerOf .v6Batch G).observeAll
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage proof) = s.observeBytes (obs3ListBytes (observeNat shard ::
        secondMessage proof)) := by
    show (ByteOracle.challengerOf .v6Batch G).observeAll s
      (observeNat shard :: secondMessage proof) = _
    exact observeAll_v6Of G s _ _
  have hX : (obs3ListBytes (observeNat shard :: secondMessage proof :
      List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList =
      encU64 shard ++ (proof.stage2Commit.toBytes.data.toList ++
        proof.intermediateAccumulators.toList.flatMap extBytes) := by
    unfold secondMessage
    rw [obs3ListBytes_cons, obs3Bytes_observeNat hsh, obs3ListBytes_cons, obs3Bytes_digest,
      obs3ListBytes_ext]
  have hinp3 : byteListAppend (byteListAppend (snocU64 input (u64BytesOfU32 shard))
      (capOnto s2 .nil)) (accsOnto accs .nil) =
      byteListAppend input (ofUInt8List (obs3ListBytes (observeNat shard ::
        secondMessage proof : List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList) := by
    rw [hX, hs2]
    unfold snocU64
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_w8 (validBytes_u64BytesOfU32 _),
      w8_u64BytesOfU32 hsh,
      show capOnto (.cons (digestBytesOf proof.stage2Commit) .nil) (ofUInt8List []) =
        digestBytesOnto (digestBytesOf proof.stage2Commit) (ofUInt8List []) from rfl,
      onto_digest, onto_accs _ _ _ hacc, byteListAppend_assoc, byteListAppend_assoc,
      ← ofUInt8List_append, ← ofUInt8List_append]
    simp only [List.append_nil]
  have hrelA := challengerRel_absorb hrel (obs3ListBytes (observeNat shard :: secondMessage proof))
    (by rw [← hobs]; exact hsz)
  rw [← hobs] at hrelA
  unfold shardFiatShamirG at hok ⊢
  dsimp only at hok ⊢
  unfold snocCap at hok ⊢
  rw [hinp3] at hok ⊢
  generalize hSA : chSampleExtG G
      { input := byteListAppend input
          (ofUInt8List (obs3ListBytes (observeNat shard :: secondMessage proof :
            List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList)
        output := .nil } = sa at hok ⊢
  have o0 : sa.ok = 1 := by
    rcases hSA ▸ chSampleExtG_ok01 G _ with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sa.ok == 0) = true) by simp [o0])] at hok ⊢
  obtain ⟨e0, t0, ha, hv0, -, hr0⟩ := chSampleExtG_spec G hrelA (hSA ▸ o0)
  have hl0 := chSampleExtG_len G _ (Or.inl rfl) (hSA ▸ o0)
  rw [hSA] at hv0 hr0 hl0
  have hqb : capOnto q .nil = ofUInt8List (obs3Bytes (.digest proof.quotientCommit :
      Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
    rw [hq, show (ByteList.nil) = ofUInt8List [] from rfl,
      show capOnto (.cons (digestBytesOf proof.quotientCommit) .nil) (ofUInt8List []) =
        digestBytesOnto (digestBytesOf proof.quotientCommit) (ofUInt8List []) from rfl,
      onto_digest, obs3Bytes_digest, List.append_nil]
  rw [hqb] at hok ⊢
  have hr0' := challengerRel_absorb hr0 (obs3Bytes (.digest proof.quotientCommit :
    Observation Goldilocks GoldilocksExt3 Digest)) (by
      rw [observeBytes_size, rel_size hr0, hl0, obs3Bytes_size]; simp [obs3Width])
  generalize hSZ : chSampleExtG G
      { input := byteListAppend sa.state.input
          (ofUInt8List (obs3Bytes (.digest proof.quotientCommit :
            Observation Goldilocks GoldilocksExt3 Digest)).data.toList)
        output := .nil } = sz at hok ⊢
  have o1 : sz.ok = 1 := by
    rcases hSZ ▸ chSampleExtG_ok01 G _ with h | h
    · simp [h] at hok
    · exact h
  rw [ite_eq_right (show ¬((sz.ok == 0) = true) by simp [o1])]
  obtain ⟨e1, t1, hzt, hv1, -, hr1⟩ := chSampleExtG_spec G hr0' (hSZ ▸ o1)
  rw [hSZ] at hv1 hr1
  have hmc : mainChallenges (ByteOracle.challengerOf .v6Batch G)
      ((ByteOracle.challengerOf .v6Batch G).observe s (observeNat shard))
      proof = { alpha := e0, zeta := e1, state := t1 } := by
    simp only [mainChallenges]
    rw [ha]
    dsimp only
    rw [observe_v6Of, hzt]
  rw [hmc]
  exact ⟨hv0, hv1, sz.state.output, hr1⟩

/-! ## Axiom checks -/

/-- info: 'WireBridgeG.pinnedFiatShamirG_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedFiatShamirG_bridge

/-- info: 'WireBridgeG.pinnedFiatShamirG_of_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedFiatShamirG_of_bytes

/-- info: 'WireBridgeG.batchFiatShamirG_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchFiatShamirG_bridge

/-- info: 'WireBridgeG.shardFiatShamirG_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardFiatShamirG_bridge

end WireBridgeG

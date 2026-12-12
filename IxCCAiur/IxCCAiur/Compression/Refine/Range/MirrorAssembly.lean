import IxCCAiur.Compression.Refine.Range.Assembly
import IxCCAiur.Compression.Refine.Range.StrictWf
import IxCCAiur.Compression.Refine.EndToEnd.AggrChildren

/-! # A range-accepted batch is accepted whole (`Refine.Range.MirrorAssembly`)

`WireBridge.AggrChildren.RangeAccepted dV dA vk pre leaves` says that the pure mirror's range-root
step (shape `12`) accepts on the key bytes `vk` and preamble bytes `pre`, that the mirror's
range-leaf step (shape `10`) accepts every leaf on the same key and preamble bytes, and that the
leaves' statements tile `[0, k)` of the root's child statement with residuals summing to its
residual. Root and leaves read the same bytes, so no hash has to be inverted:

* every leaf's statement names the root's batch digest (the tiling checks it), so every leaf
  reads the root's preamble (`aggrCheckPreamble` is a function of the digest, the pinning flag
  and the bytes);
* a leaf's range loop over its shard proofs, followed by any proofs, is the batch verifier's
  shard loop from the leaf's first shard on, continued at the leaf's last shard with its residual
  added (`tile_covers`, as `tree_covers` for trees of joins);
* the root's checks are the batch verifier's checks, and the messages balance against the sum of
  the leaves' residuals (`root_balance`).

So the whole-batch mirror verifier accepts the assembled batch (the preamble with the leaves'
shard proofs in order). The decode/verify core then accepts its canonical encoding once the
assembled batch is well formed at the length bound `2^32`; that is where the strict mirror
readers' well-formedness enters (`StrictWfLeaves`: the preamble reader and the shard-proof reader
yield well-formed values, and a decoded key's pinning flag is `0` or `1`).

This module discharges `RangeAssembly` (`rangeAssembly`) from `StrictWfLeaves` (`strictWfLeaves`),
turning piecewise shape 10–12 range acceptance into whole-batch verification acceptance. -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire CompressWrapPure AggregatePure RecursionEntryPure
open WireBridge.AggrChildren
open Refine.ProofDes (ShardProofWf ShardProofListWf ShardHeaderListWf BatchMessageListWf PinnedWf
  BatchProofWf proofsL)

/-! ## Small facts -/

theorem ite_zero_one {c : Prop} [Decidable c] {x : Nat} (h : (if c then 0 else x) = 1) :
    ¬c ∧ x = 1 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩

theorem u64BytesLe_bit (x y : U64Bytes) : u64BytesLe x y = 0 ∨ u64BytesLe x y = 1 := by
  unfold u64BytesLe
  split_ifs <;> simp

theorem digestBytesEq_ne {a b : DigestBytes} (h : digestBytesEq a b ≠ 0) : a = b := by
  have h1 : digestBytesEq a b = 1 := by
    revert h
    unfold digestBytesEq
    split <;> simp
  exact (CompressWrapSpec.digestBytesEq_eq_one_iff a b).1 h1

theorem digest32WordsEq_ne {a b : Digest32Words} (h : digest32WordsEq a b ≠ 0) : a = b := by
  revert h
  unfold digest32WordsEq
  split
  · rename_i c
    intro _
    rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    simp only [Digest32Words.mk.injEq]
    omega
  · simp

theorem digestWordsEqNat_self (a : Digest32Words) : digestWordsEqNat a a = 1 := by
  simp [digestWordsEqNat]

/-- A byte string of bytes reads back from its `UInt8` list. -/
theorem ofUInt8List_toBytes : ∀ x : ByteList, CompressWrapSpec.ValidBytes x →
    CompressWrapSpec.ofUInt8List (toBytes x) = x
  | .nil, _ => rfl
  | .cons b rest, ⟨hb, hr⟩ => by
    simp only [toBytes, CompressWrapSpec.ofUInt8List, ofUInt8List_toBytes rest hr]
    congr 1
    simp [Nat.mod_eq_of_lt hb]

theorem ofArr_mk (l : List UInt8) : ofArr ⟨l.toArray⟩ = CompressWrapSpec.ofUInt8List l := by
  simp [ofArr]

theorem shardProofsAppend_eq : ∀ P Q : ShardProofList, shardProofsAppend P Q = proofsApp P Q
  | .nil, _ => rfl
  | .cons p P, Q => by simp [shardProofsAppend, proofsApp, shardProofsAppend_eq P Q]

theorem aggrVerifyRange_ok_bit (S : SysKey) :
    ∀ (n : Nat) (H : ShardHeaderList) (P : ShardProofList) (pin : OpenedRound) (s : Nat)
      (inp : ByteList) (l f z a : ExtGl),
      (aggrVerifyRangeWithFloor 1 S H P pin s n inp l f z a).ok = 0 ∨
      (aggrVerifyRangeWithFloor 1 S H P pin s n inp l f z a).ok = 1
  | 0, _, P, _, _, _, _, _, _, _ => by
    cases P with
    | nil => exact Or.inr rfl
    | cons _ _ => exact Or.inl rfl
  | n + 1, H, P, pin, s, inp, l, f, z, a => by
    cases H with
    | nil => exact Or.inl rfl
    | cons h hrest =>
      cases P with
      | nil => exact Or.inl rfl
      | cons p prest =>
        unfold aggrVerifyRangeWithFloor; dsimp only
        split
        · exact Or.inl rfl
        · exact aggrVerifyRange_ok_bit S n hrest prest _ (s + 1) inp l f z _

theorem rangeRun_ok_bit (S : SysKey) (pre : Preamble) (lo n : Nat) (P : ShardProofList)
    (acc : ExtGl) : (rangeRun S pre lo n P acc).ok = 0 ∨ (rangeRun S pre lo n P acc).ok = 1 := by
  unfold rangeRun
  exact aggrVerifyRange_ok_bit S _ _ _ _ _ _ _ _ _ _

/-- The preamble the mirror reads from `pre` at the batch digest `d`. -/
def mpre (vk pre : ByteList) (d : DigestBytes) : Preamble :=
  { headers := (aggrCheckPreamble d (readSystem vk).val.params.pinning pre).headers
    messages := (aggrCheckPreamble d (readSystem vk).val.params.pinning pre).messages
    pinned := (aggrCheckPreamble d (readSystem vk).val.params.pinning pre).pinned }

/-- An accepted preamble check names the BLAKE3 address of the bytes. -/
theorem aggrCheckPreamble_addr {d : DigestBytes} {pin : Nat} {s : ByteList}
    (h : (aggrCheckPreamble d pin s).ok ≠ 0) : bytesToAddr s = d := by
  revert h
  unfold aggrCheckPreamble
  dsimp only
  split
  · simp
  · rename_i c
    intro _
    exact digestBytesEq_ne (by simpa using c)

/-- The words of an accepted range statement's range are canonical. -/
theorem aggrParseRange_words {b : ByteList} (h : (aggrParseRange b).ok ≠ 0) :
    U64Ok (aggrParseRange b).lo ∧ glLtPBytes (aggrParseRange b).lo = 1 ∧
      U64Ok (aggrParseRange b).hi ∧ glLtPBytes (aggrParseRange b).hi = 1 := by
  revert h
  unfold aggrParseRange
  dsimp only
  split
  · simp
  split
  · simp
  split
  · simp
  rename_i h2
  split
  · simp
  rename_i h3
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  · intro _
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h2 h3
    exact ⟨readU64LE_u64Ok h2.1, glLtPBytes_one h2.2, readU64LE_u64Ok h3.1, glLtPBytes_one h3.2⟩

theorem aggrParseRange_ok_bit (b : ByteList) :
    (aggrParseRange b).ok = 0 ∨ (aggrParseRange b).ok = 1 := by
  unfold aggrParseRange
  extract_lets bad rTag rd rLo rHi r0 r1 r2
  have hbad : bad.ok = 0 := rfl
  clear_value bad rTag rd rLo rHi r0 r1 r2
  split; · exact Or.inl hbad
  split; · exact Or.inl hbad
  split; · exact Or.inl hbad
  split; · exact Or.inl hbad
  split; · exact Or.inl hbad
  split; · exact Or.inl hbad
  split; · exact Or.inl hbad
  cases r2.rest with
  | cons _ _ => exact Or.inl hbad
  | nil => exact Or.inr rfl

/-- An accepted range statement with `lo ≤ hi` as words has `lo ≤ hi` as field elements. -/
theorem rangeLo_le_rangeHi {b : ByteList} (h : (aggrParseRange b).ok ≠ 0)
    (hle : u64BytesLe (aggrParseRange b).lo (aggrParseRange b).hi ≠ 0) :
    rangeLo (aggrParseRange b) ≤ rangeHi (aggrParseRange b) := by
  obtain ⟨vl, ll, vh, lh⟩ := aggrParseRange_words h
  have h1 : u64BytesLe (aggrParseRange b).lo (aggrParseRange b).hi = 1 :=
    (u64BytesLe_bit _ _).resolve_left hle
  have := (CompressWrapSpec.u64BytesLe_eq_one_iff vl vh).1 h1
  unfold rangeLo rangeHi
  rw [(CompressWrapSpec.glValBytes_of_ltP vl ll).1, (CompressWrapSpec.glValBytes_of_ltP vh lh).1]
  exact this

/-! ## The mirror's range leaf -/

/-- **What the mirror's range-leaf step checks**, on key bytes `vk` and preamble bytes `pre`. -/
structure MLeafFacts (vk pre : ByteList) (p : RangeLeafPiece) : Prop where
  sys : (readSystem vk).ok ≠ 0
  stmt : (aggrParseRange p.outputBytes).ok ≠ 0
  preOk : (aggrCheckPreamble (aggrParseRange p.outputBytes).batchDigest
    (readSystem vk).val.params.pinning pre).ok ≠ 0
  le : u64BytesLe (aggrParseRange p.outputBytes).lo (aggrParseRange p.outputBytes).hi ≠ 0
  prfs : (readShardProofVecN (readCount p.shardProofsBytes).rest
    (readCount p.shardProofsBytes).val).ok ≠ 0
  run : (rangeRun (readSystem vk).val (mpre vk pre (aggrParseRange p.outputBytes).batchDigest)
    (rangeLo (aggrParseRange p.outputBytes))
    (rangeHi (aggrParseRange p.outputBytes) - rangeLo (aggrParseRange p.outputBytes))
    (leafShardProofs p) extZero).ok ≠ 0
  residual : extEq (rangeRun (readSystem vk).val
    (mpre vk pre (aggrParseRange p.outputBytes).batchDigest)
    (rangeLo (aggrParseRange p.outputBytes))
    (rangeHi (aggrParseRange p.outputBytes) - rangeLo (aggrParseRange p.outputBytes))
    (leafShardProofs p) extZero).residual (aggrParseRange p.outputBytes).residual = 1

/-- Complete unpacked postcondition of an accepted shape-10 witness `verifyShapeRangeLeaf 1 ap od w = 1`. -/
structure MLeafStepFacts (ap : AllowedParams) (od : Digest32Words) (w : AggrStepWitness) : Prop where
  key : stmtDigest w.rangeVkBytes = ap.ixvmVkDigest
  sys : (readSystem w.rangeVkBytes).ok ≠ 0
  outLink : stmtDigest w.outputBytes = od
  stmt : (aggrParseRange w.outputBytes).ok ≠ 0
  preOk : (aggrCheckPreamble (aggrParseRange w.outputBytes).batchDigest
    (readSystem w.rangeVkBytes).val.params.pinning w.rangePreambleBytes).ok ≠ 0
  bch : (bchOf (readSystem w.rangeVkBytes).val
    (mpre w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest)).ok ≠ 0
  le : u64BytesLe (aggrParseRange w.outputBytes).lo (aggrParseRange w.outputBytes).hi ≠ 0
  cntOk : (readCount w.rangeShardProofsBytes).ok ≠ 0
  cntVal : (readCount w.rangeShardProofsBytes).val =
    rangeHi (aggrParseRange w.outputBytes) - rangeLo (aggrParseRange w.outputBytes)
  prfs : (readShardProofVecN (readCount w.rangeShardProofsBytes).rest
    (readCount w.rangeShardProofsBytes).val).ok ≠ 0
  run : (rangeRun (readSystem w.rangeVkBytes).val
    (mpre w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest)
    (rangeLo (aggrParseRange w.outputBytes))
    (rangeHi (aggrParseRange w.outputBytes) - rangeLo (aggrParseRange w.outputBytes))
    (readShardProofVecN (readCount w.rangeShardProofsBytes).rest
      (readCount w.rangeShardProofsBytes).val).val extZero).ok ≠ 0
  residual : extEq (rangeRun (readSystem w.rangeVkBytes).val
    (mpre w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest)
    (rangeLo (aggrParseRange w.outputBytes))
    (rangeHi (aggrParseRange w.outputBytes) - rangeLo (aggrParseRange w.outputBytes))
    (readShardProofVecN (readCount w.rangeShardProofsBytes).rest
      (readCount w.rangeShardProofsBytes).val).val extZero).residual
    (aggrParseRange w.outputBytes).residual = 1

theorem mleaf_step_facts {ap : AllowedParams} {od : Digest32Words} {w : AggrStepWitness}
    (h : verifyShapeRangeLeaf 1 ap od w = 1) : MLeafStepFacts ap od w := by
  unfold verifyShapeRangeLeaf at h
  obtain ⟨c1, h1⟩ := ite_zero_one h; clear h
  generalize hpSys : readSystem w.rangeVkBytes = pSys at h1
  obtain ⟨c2, h2⟩ := ite_zero_one h1; clear h1
  obtain ⟨c3, h3⟩ := ite_zero_one h2; clear h2
  generalize hpRng : aggrParseRange w.outputBytes = pRng at h3
  obtain ⟨c4, h4⟩ := ite_zero_one h3; clear h3
  generalize hpPre : aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes = pPre at h4
  obtain ⟨c5, h5⟩ := ite_zero_one h4; clear h4
  generalize hbfs : batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned = bfs at h5
  obtain ⟨c6, h6⟩ := ite_zero_one h5; clear h5
  obtain ⟨c7, h7⟩ := ite_zero_one h6; clear h6
  generalize hlo : glValBytes pRng.lo = lo at h7
  generalize hhi : glValBytes pRng.hi = hi at h7
  generalize hrCnt : readCount w.rangeShardProofsBytes = rCnt at h7
  obtain ⟨c8, h8⟩ := ite_zero_one h7; clear h7
  generalize hrPrfs : readShardProofVecN rCnt.rest (hi - lo) = rPrfs at h8
  obtain ⟨c9, h9⟩ := ite_zero_one h8; clear h8
  cases hrest : rPrfs.rest with
  | cons _ _ => rw [hrest] at h9; cases h9
  | nil =>
    rw [hrest] at h9
    generalize hvr : aggrVerifyRangeWithFloor 1 pSys.val
      (shardHeaderListDrop lo pPre.headers) rPrfs.val (openedRoundDrop lo pPre.pinned) lo (hi - lo)
      bfs.input bfs.lch bfs.fch bfs.z0 extZero = vr at h9
    dsimp only at h9
    obtain ⟨c10, h⟩ := ite_zero_one h9; clear h9
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at c8
    have hkey : stmtDigest w.rangeVkBytes = ap.ixvmVkDigest :=
      digest32WordsEq_ne (by simpa [stmtDigest] using c1)
    have hout : stmtDigest w.outputBytes = od := by
      unfold checkPreimageDigest at c3
      exact digest32WordsEq_ne (by simpa [stmtDigest] using c3)
    have hsys : (readSystem w.rangeVkBytes).ok ≠ 0 := by rw [hpSys]; simpa using c2
    have hstmt : (aggrParseRange w.outputBytes).ok ≠ 0 := by rw [hpRng]; simpa using c4
    have hpre : (aggrCheckPreamble (aggrParseRange w.outputBytes).batchDigest
        (readSystem w.rangeVkBytes).val.params.pinning w.rangePreambleBytes).ok ≠ 0 := by
      rw [hpRng, hpSys, hpPre]; simpa using c5
    have hmpreEq : mpre w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest =
        { headers := pPre.headers, messages := pPre.messages, pinned := pPre.pinned } := by
      unfold mpre; rw [hpRng, hpSys, hpPre]
    have hbch : (bchOf (readSystem w.rangeVkBytes).val
        (mpre w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest)).ok ≠ 0 := by
      unfold bchOf; rw [hmpreEq, hpSys, hbfs]; simpa using c6
    have hle : u64BytesLe (aggrParseRange w.outputBytes).lo (aggrParseRange w.outputBytes).hi ≠ 0 := by
      rw [hpRng]; simpa using c7
    have hcntOk : (readCount w.rangeShardProofsBytes).ok ≠ 0 := by rw [hrCnt]; exact c8.1
    have hcntVal : (readCount w.rangeShardProofsBytes).val =
        rangeHi (aggrParseRange w.outputBytes) - rangeLo (aggrParseRange w.outputBytes) := by
      unfold rangeHi rangeLo; rw [hrCnt, hpRng, hlo, hhi]; exact c8.2
    have hprfsEq : readShardProofVecN (readCount w.rangeShardProofsBytes).rest
        (readCount w.rangeShardProofsBytes).val = rPrfs := by
      rw [hrCnt, c8.2, hrPrfs]
    have hprfs : (readShardProofVecN (readCount w.rangeShardProofsBytes).rest
        (readCount w.rangeShardProofsBytes).val).ok ≠ 0 := by
      rw [hprfsEq]; simpa using c9
    have hrunEq : rangeRun (readSystem w.rangeVkBytes).val
        (mpre w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest)
        (rangeLo (aggrParseRange w.outputBytes))
        (rangeHi (aggrParseRange w.outputBytes) - rangeLo (aggrParseRange w.outputBytes))
        (readShardProofVecN (readCount w.rangeShardProofsBytes).rest
          (readCount w.rangeShardProofsBytes).val).val extZero = vr := by
      unfold rangeRun bchOf rangeLo rangeHi
      rw [hmpreEq, hpRng, hpSys, hbfs, hlo, hhi, hprfsEq, hvr]
    exact
      { key := hkey
        sys := hsys
        outLink := hout
        stmt := hstmt
        preOk := hpre
        bch := hbch
        le := hle
        cntOk := hcntOk
        cntVal := hcntVal
        prfs := hprfs
        run := by rw [hrunEq]; simpa using c10
        residual := by rw [hrunEq, hpRng]; exact h }

theorem mleaf_facts {ap : AllowedParams} {od : Digest32Words} {vk pre : ByteList}
    {p : RangeLeafPiece} (h : verifyShapeRangeLeaf 1 ap od (rangeLeafStep vk pre p) = 1) :
    MLeafFacts vk pre p := by
  have F := mleaf_step_facts h
  exact ⟨F.sys, F.stmt, F.preOk, F.le, F.prfs, F.run, F.residual⟩

/-! ## The mirror's range root -/

/-- **What the mirror's range-root step checks**, on key bytes `vk`, preamble bytes `pre` and the
root's child statement `cb`. -/
structure MRootFacts (dV : Digest32Words) (vk pre cb : ByteList) : Prop where
  stmt : (aggrParseRange cb).ok ≠ 0
  key : packDigest (blake3HashBytes vk) = dV
  sys : (readSystem vk).ok ≠ 0
  preOk : (aggrCheckPreamble (aggrParseRange cb).batchDigest
    (readSystem vk).val.params.pinning pre).ok ≠ 0
  countPos : shardHeaderListLen (mpre vk pre (aggrParseRange cb).batchDigest).headers ≠ 0
  countLe : shardHeaderListLen (mpre vk pre (aggrParseRange cb).batchDigest).headers ≤ 65536
  lookups : lookupsCountOk (readSystem vk).val.circuits ≠ 0
  callPulls : circuitCallPullsOk (readSystem vk).val.circuits ≠ 0
  rows : batchRowsOk (circuitRowWeights (readSystem vk).val.circuits)
    (mpre vk pre (aggrParseRange cb).batchDigest).headers 0 ≠ 0
  budget : rowBudgetOk (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest).headers ≠ 0
  lo : rangeLo (aggrParseRange cb) = 0
  hi : rangeHi (aggrParseRange cb) =
    shardHeaderListLen (mpre vk pre (aggrParseRange cb).batchDigest).headers
  pairs : assertClosurePairs (mpre vk pre (aggrParseRange cb).batchDigest).messages
    u64Zero u64Zero 0 ≠ 0
  widths : (assertClosureWidthsLoop (mpre vk pre (aggrParseRange cb).batchDigest).messages
    (systemRomWidths (readSystem vk).val.circuits) 0).fst ≠ 0
  widthsLe : (assertClosureWidthsLoop (mpre vk pre (aggrParseRange cb).batchDigest).messages
    (systemRomWidths (readSystem vk).val.circuits) 0).snd ≤
      shardHeaderListLen (mpre vk pre (aggrParseRange cb).batchDigest).headers *
        natListLen (systemRomWidths (readSystem vk).val.circuits)
  no_forbidden_memseg : assertNoForbiddenMemseg (readSystem vk).val.circuits ≠ 0
  unsegRom : assertUnsegmentedRomShardsOk (readSystem vk).val.circuits
    (mpre vk pre (aggrParseRange cb).batchDigest).headers ≠ 0
  bch : (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).ok ≠ 0
  balanceOk : (messagesAcc (aggrParseRange cb).residual
    (mpre vk pre (aggrParseRange cb).batchDigest).messages
    (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).lch
    (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).fch).ok ≠ 0
  balance : extIsZero (messagesAcc (aggrParseRange cb).residual
    (mpre vk pre (aggrParseRange cb).batchDigest).messages
    (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).lch
    (bchOf (readSystem vk).val (mpre vk pre (aggrParseRange cb).batchDigest)).fch).lastAcc ≠ 0
  oneClaim : (aggrOnlyClaim
    (batchClaims (mpre vk pre (aggrParseRange cb).batchDigest).headers)).ok ≠ 0

theorem mroot_facts {ap : AllowedParams} {ad od : Digest32Words} {w : AggrStepWitness}
    (h : verifyShapeRangeRoot 1 ap ad od w = 1) :
    MRootFacts ap.ixvmVkDigest w.rangeVkBytes w.rangePreambleBytes w.child0Preimage := by
  unfold verifyShapeRangeRoot at h
  generalize hc0 : verifyChildDigestWithFloor 1 1 ap ad w.child0 = c0 at h
  obtain ⟨-, h1⟩ := ite_zero_one h; clear h
  obtain ⟨-, h2⟩ := ite_zero_one h1; clear h1 hc0 c0
  generalize hpRng : aggrParseRange w.child0Preimage = pRng at h2
  obtain ⟨c3, h3⟩ := ite_zero_one h2; clear h2
  obtain ⟨c4, h4⟩ := ite_zero_one h3; clear h3
  generalize hpSys : readSystem w.rangeVkBytes = pSys at h4
  obtain ⟨c5, h5⟩ := ite_zero_one h4; clear h4
  generalize hpPre : aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes = pPre at h5
  obtain ⟨c6, h6⟩ := ite_zero_one h5; clear h5
  generalize hk : shardHeaderListLen pPre.headers = k at h6
  obtain ⟨c7, h7⟩ := ite_zero_one h6; clear h6
  obtain ⟨c8, h8⟩ := ite_zero_one h7; clear h7
  obtain ⟨c8b, h8b⟩ := ite_zero_one h8; clear h8
  obtain ⟨c9, h9⟩ := ite_zero_one h8b; clear h8b
  obtain ⟨c10, h10⟩ := ite_zero_one h9; clear h9
  obtain ⟨c11, h11⟩ := ite_zero_one h10; clear h10
  obtain ⟨c12, h12⟩ := ite_zero_one h11; clear h11
  generalize hrw : systemRomWidths pSys.val.circuits = romWidths at h12
  generalize hcw : assertClosureWidthsLoop pPre.messages romWidths 0 = cw at h12
  obtain ⟨c13, h13⟩ := ite_zero_one h12; clear h12 hcw cw
  obtain ⟨c13m, h13m⟩ := ite_zero_one h13; clear h13
  obtain ⟨c13b, h13b⟩ := ite_zero_one h13m; clear h13m
  generalize hbfs : batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned = bfs at h13b
  obtain ⟨c14, h14⟩ := ite_zero_one h13b; clear h13b
  generalize htot : messagesAcc pRng.residual pPre.messages bfs.lch bfs.fch = total at h14
  obtain ⟨c15, h15⟩ := ite_zero_one h14; clear h14
  generalize hoc : aggrOnlyClaim (batchClaims pPre.headers) = oc at h15
  obtain ⟨c16, -⟩ := ite_zero_one h15; clear h15
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not,
    decide_eq_true_eq, not_lt] at c7 c11 c13 c15
  have hmpreEq : mpre w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.child0Preimage).batchDigest =
      { headers := pPre.headers, messages := pPre.messages, pinned := pPre.pinned } := by
    unfold mpre; rw [hpRng, hpSys, hpPre]
  have hbchEq : bchOf (readSystem w.rangeVkBytes).val
      (mpre w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.child0Preimage).batchDigest) = bfs := by
    unfold bchOf; rw [hmpreEq, hpSys, hbfs]
  exact
    { stmt := by rw [hpRng]; simpa using c3
      key := digest32WordsEq_ne (by simpa using c4)
      sys := by rw [hpSys]; simpa using c5
      preOk := by rw [hpRng, hpSys, hpPre]; simpa using c6
      countPos := by rw [hmpreEq, hk]; exact c7.1
      countLe := by rw [hmpreEq, hk]; exact c7.2
      lookups := by rw [hpSys]; simpa using c8
      callPulls := by rw [hpSys]; simpa using c8b
      rows := by rw [hmpreEq, hpSys]; simpa using c9
      budget := by rw [hmpreEq, hpSys]; simpa using c10
      lo := by unfold rangeLo; rw [hpRng]; exact c11.1
      hi := by unfold rangeHi; rw [hmpreEq, hpRng, hk]; exact c11.2
      pairs := by rw [hmpreEq]; simpa using c12
      widths := by rw [hmpreEq, hpSys, hrw]; exact c13.1
      widthsLe := by rw [hmpreEq, hpSys, hrw, hk]; exact c13.2
      no_forbidden_memseg := by rw [hpSys]; simpa using c13m
      unsegRom := by rw [hmpreEq, hpSys]; simpa using c13b
      bch := by rw [hbchEq]; simpa using c14
      balanceOk := by rw [hbchEq, hmpreEq, hpRng, htot]; exact c15.1
      balance := by rw [hbchEq, hmpreEq, hpRng, htot]; exact c15.2
      oneClaim := by rw [hmpreEq, hoc]; simpa using c16 }

/-! ## The leaves tile the batch's shard loop -/

/-- The leaves' shard proofs, in order. -/
def leavesProofs (ls : List RangeLeafPiece) : ShardProofList :=
  ls.foldr (fun p acc => proofsApp (leafShardProofs p) acc) .nil

theorem leavesProofs_eq (ls : List RangeLeafPiece) :
    ls.foldr (fun p acc => shardProofsAppend (leafShardProofs p) acc) .nil = leavesProofs ls := by
  induction ls with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr, leavesProofs] at ih ⊢; rw [ih, shardProofsAppend_eq]

/-- **The leaves tile the shard loop.** If every leaf's mirror step accepts on the key and preamble
bytes and the leaves' statements tile from `lo` (sum `accT`) to `hi` (sum `accT'`) at the batch
digest `d`, then `lo ≤ hi` and the batch's shard loop from `lo` over the leaves' proofs followed
by any `Q` is the loop from `hi` over `Q`, with the residuals the tiling adds. -/
theorem tile_covers {vk pre : ByteList} {d : DigestBytes} :
    ∀ (ls : List RangeLeafPiece) (lo : Nat) (accT : ExtGl) (hi : Nat) (accT' : ExtGl),
      (∀ p ∈ ls, MLeafFacts vk pre p) → rangeTile d lo accT ls = some (hi, accT') →
      lo ≤ hi ∧ ∀ (Q : ShardProofList) (acc : ExtGl),
        OutCong (shardLoop (readSystem vk).val (mpre vk pre d) lo
            (proofsApp (leavesProofs ls) Q) (extAdd acc accT))
          (shardLoop (readSystem vk).val (mpre vk pre d) hi Q (extAdd acc accT'))
  | [], lo, accT, hi, accT', _, ht => by
    simp only [rangeTile, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact ⟨le_refl _, fun Q acc => OutCong.refl _⟩
  | p :: ps, lo, accT, hi, accT', hf, ht => by
    simp only [rangeTile] at ht
    split at ht
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      obtain ⟨⟨-, hd⟩, hlo⟩ := c
      have hdig : (aggrParseRange p.outputBytes).batchDigest = d :=
        digestBytesEq_ne (by rw [hd]; decide)
      have F := hf p (by simp)
      obtain ⟨hle, cov⟩ := tile_covers ps _ _ hi accT' (fun q hq => hf q (by simp [hq])) ht
      have hlh := rangeLo_le_rangeHi F.stmt F.le
      have hrun := F.run
      have hres := F.residual
      rw [hdig] at hrun hres
      have hlo' : rangeLo (aggrParseRange p.outputBytes) = lo := hlo
      rw [hlo'] at hrun hres hlh
      refine ⟨le_trans hlh hle, fun Q acc => ?_⟩
      set S := (readSystem vk).val
      set pr := mpre vk pre d
      set b := bchOf S pr
      set r := (aggrParseRange p.outputBytes).residual
      set h' := rangeHi (aggrParseRange p.outputBytes)
      set A := extAdd acc accT
      have c0 := aggrVerifyRange_congr 1 S b.input b.lch b.fch b.z0 (h' - lo)
        (shardHeaderListDrop lo pr.headers) (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo
        A (extAdd A extZero) (extAdd_zero A).symm
      have s0 := aggrVerifyRange_shift 1 S b.input b.lch b.fch b.z0 A (h' - lo)
        (shardHeaderListDrop lo pr.headers) (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo
        extZero
      have hrun1 : (rangeRun S pr lo (h' - lo) (leafShardProofs p) extZero).ok = 1 :=
        (rangeRun_ok_bit _ _ _ _ _ _).resolve_left hrun
      have hrun' : (aggrVerifyRangeWithFloor 1 S (shardHeaderListDrop lo pr.headers)
          (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo (h' - lo) b.input b.lch b.fch
          b.z0 A).ok = 1 :=
        c0.1.trans (s0.1.trans hrun1)
      have hsum : ExtCong (aggrVerifyRangeWithFloor 1 S (shardHeaderListDrop lo pr.headers)
          (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo (h' - lo) b.input b.lch b.fch
          b.z0 A).residual (extAdd A r) :=
        (c0.2 hrun').trans ((s0.2 hrun1).trans
          (extAdd_congr (ExtCong.refl _) (extCong_of_extEq hres)))
      have step : shardLoop S pr lo (proofsApp (leavesProofs (p :: ps)) Q) A =
          shardLoop S pr h' (proofsApp (leavesProofs ps) Q) (aggrVerifyRangeWithFloor 1 S (shardHeaderListDrop lo pr.headers)
            (leafShardProofs p) (openedRoundDrop lo pr.pinned) lo (h' - lo) b.input b.lch b.fch
            b.z0 A).residual := by
        have e : proofsApp (leavesProofs (p :: ps)) Q =
            proofsApp (leafShardProofs p) (proofsApp (leavesProofs ps) Q) := by
          show proofsApp (proofsApp (leafShardProofs p) (leavesProofs ps)) Q = _
          exact proofsApp_assoc _ _ _
        rw [e]
        unfold shardLoop
        rw [verifyShards_range 1 S b.input b.lch b.fch b.z0 (h' - lo) _ _ _ lo A _ hrun',
          shardHeaderListDrop_drop, openedRoundDrop_drop, show lo + (h' - lo) = h' by omega]
      rw [step]
      refine OutCong.trans ?_ (cov Q acc)
      unfold shardLoop
      exact verifyShards_congr 1 S b.input b.lch b.fch b.z0 _ _ _ _ _ _
        (hsum.trans (extAdd_assoc _ _ _))
    · exact absurd ht (by simp)

/-! ## The batch verifier from the root's checks -/

theorem glIsZero_bit (x : Nat) : glIsZero x = 0 ∨ glIsZero x = 1 := by
  unfold glIsZero; split <;> simp

theorem extIsZero_bit (e : ExtGl) : extIsZero e = 0 ∨ extIsZero e = 1 := by
  unfold extIsZero
  rcases glIsZero_bit e.c0 with h0 | h0 <;> rcases glIsZero_bit e.c1 with h1 | h1 <;>
    simp [h0, h1]
  exact glIsZero_bit e.c2

theorem messagesAcc_ok_bit (lch fch : ExtGl) : ∀ (ms : BatchMessageList) (a : ExtGl),
    (messagesAcc a ms lch fch).ok = 0 ∨ (messagesAcc a ms lch fch).ok = 1
  | .nil, a => by simp [messagesAcc]
  | .cons m rest, a => by
    unfold messagesAcc
    dsimp only
    split
    · exact Or.inl rfl
    · exact messagesAcc_ok_bit lch fch rest _

theorem aggrOnlyClaim_ok_bit (cs : U64ListList) :
    (aggrOnlyClaim cs).ok = 0 ∨ (aggrOnlyClaim cs).ok = 1 := by
  unfold aggrOnlyClaim
  split <;> simp

theorem lookupsCountOk_bit : ∀ cs : SysCircuitList, lookupsCountOk cs = 0 ∨ lookupsCountOk cs = 1
  | .nil => Or.inr rfl
  | .cons c rest => by
    unfold lookupsCountOk
    split
    · exact lookupsCountOk_bit rest
    · exact Or.inl rfl

theorem batchRowsOk_bit (w : NatList) : ∀ (hs : ShardHeaderList) (acc : Nat),
    batchRowsOk w hs acc = 0 ∨ batchRowsOk w hs acc = 1
  | .nil, _ => Or.inr rfl
  | .cons h rest, acc => by
    unfold batchRowsOk
    dsimp only
    split
    · exact batchRowsOk_bit w rest _
    · exact Or.inl rfl

theorem circuitCallPullsOk_bit : ∀ cs : SysCircuitList,
    circuitCallPullsOk cs = 0 ∨ circuitCallPullsOk cs = 1
  | .nil => Or.inr rfl
  | .cons c rest => by
    unfold circuitCallPullsOk
    cases c.lookups with
    | nil => exact circuitCallPullsOk_bit rest
    | cons _ _ =>
      dsimp only
      split
      · exact circuitCallPullsOk_bit rest
      · split
        · exact Or.inl rfl
        · exact circuitCallPullsOk_bit rest

theorem assertUnsegmentedRomShardsOk_bit (cs : SysCircuitList) (H : ShardHeaderList) :
    assertUnsegmentedRomShardsOk cs H = 0 ∨ assertUnsegmentedRomShardsOk cs H = 1 := by
  unfold assertUnsegmentedRomShardsOk
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem rowBudgetOk_bit (S : SysKey) (H : ShardHeaderList) :
    rowBudgetOk S H = 0 ∨ rowBudgetOk S H = 1 :=
  CompressWrapSpec.rowBudgetOk_zero_or_one S H

theorem assertClosurePairs_bit : ∀ (ms : BatchMessageList) (pw pb : U64Bytes) (c : Nat),
    assertClosurePairs ms pw pb c = 0 ∨ assertClosurePairs ms pw pb c = 1
  | .nil, _, _, _ => Or.inr rfl
  | .cons pull rest1, pw, pb, c => by
    unfold assertClosurePairs
    split
    · exact Or.inl rfl
    · cases rest1 with
      | nil => exact Or.inl rfl
      | cons push rest =>
        dsimp only
        split
        · exact Or.inl rfl
        · cases pull.args with
          | nil => exact Or.inl rfl
          | cons pc t1 => cases t1 with
            | nil => exact Or.inl rfl
            | cons pw' t2 => cases t2 with
              | nil => exact Or.inl rfl
              | cons pa t3 => cases t3 with
                | cons _ _ => exact Or.inl rfl
                | nil => cases push.args with
                  | nil => exact Or.inl rfl
                  | cons qc u1 => cases u1 with
                    | nil => exact Or.inl rfl
                    | cons qw u2 => cases u2 with
                      | nil => exact Or.inl rfl
                      | cons qb u3 => cases u3 with
                        | cons _ _ => exact Or.inl rfl
                        | nil =>
                          dsimp only
                          split; · exact Or.inl rfl
                          split; · exact Or.inl rfl
                          split; · exact Or.inl rfl
                          generalize (if u64BytesLe pw' pw == 0 then 1 else 0) = wUp
                          split
                          · exact assertClosurePairs_bit rest pw' qb (c + 1)
                          · exact Or.inl rfl

theorem assertClosureWidthsLoop_bit : ∀ (ms : BatchMessageList) (rw : NatList) (p : Nat),
    (assertClosureWidthsLoop ms rw p).fst = 0 ∨ (assertClosureWidthsLoop ms rw p).fst = 1
  | .nil, _, _ => Or.inr rfl
  | .cons pull rest1, rw, p => by
    unfold assertClosureWidthsLoop
    cases rest1 with
    | nil => exact Or.inl rfl
    | cons _ rest =>
      dsimp only
      cases pull.args with
      | nil => exact Or.inl rfl
      | cons _ t1 => cases t1 with
        | nil => exact Or.inl rfl
        | cons pw t2 => cases t2 with
          | nil => exact Or.inl rfl
          | cons _ t3 => cases t3 with
            | cons _ _ => exact Or.inl rfl
            | nil =>
              dsimp only
              split
              · exact assertClosureWidthsLoop_bit rest rw (p + 1)
              · exact Or.inl rfl

theorem batchFiatShamir_ok_bit (tl : U64List) (prep : DigestBytesList)
    (H : ShardHeaderList) (M : BatchMessageList) :
    (batchFiatShamir tl prep H M).ok = 0 ∨ (batchFiatShamir tl prep H M).ok = 1 := by
  unfold batchFiatShamir
  generalize chSampleExt _ = sl
  dsimp only
  split
  · exact Or.inl rfl
  · generalize chSampleExt _ = sf
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem pinnedFiatShamir_ok_bit (tl : U64List) (prep : DigestBytesList)
    (H : ShardHeaderList) (M : BatchMessageList) (pin : OpenedRound) :
    (pinnedFiatShamir tl prep H M pin).ok = 0 ∨ (pinnedFiatShamir tl prep H M pin).ok = 1 := by
  unfold pinnedFiatShamir
  generalize chSampleExt _ = sz
  dsimp only
  split
  · exact Or.inl rfl
  · generalize chSampleExt _ = sl
    split
    · exact Or.inl rfl
    · generalize chSampleExt _ = sf
      split
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem batchChallenges_ok_bit (S : SysKey) (H : ShardHeaderList) (M : BatchMessageList)
    (pin : OpenedRound) :
    (batchChallenges S H M pin).ok = 0 ∨ (batchChallenges S H M pin).ok = 1 := by
  unfold batchChallenges
  split
  · split
    · exact Or.inl rfl
    · exact pinnedFiatShamir_ok_bit _ _ _ _ _
  · cases pin with
    | cons _ _ => exact Or.inl rfl
    | nil => exact batchFiatShamir_ok_bit _ _ _ _

/-- **The whole-batch verifier from the root's checks**, with every check as a nonzero value. -/
theorem verifyBatch_accepts' {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList}
    {P : ShardProofList} {pin : OpenedRound}
    (h1 : shardHeaderListLen H ≠ 0) (h1' : shardHeaderListLen H ≤ 65536)
    (h2 : shardProofListLen P = shardHeaderListLen H)
    (h3 : lookupsCountOk S.circuits ≠ 0)
    (h3b : circuitCallPullsOk S.circuits ≠ 0)
    (h4 : batchRowsOk (circuitRowWeights S.circuits) H 0 ≠ 0)
    (h5 : rowBudgetOk S H ≠ 0)
    (h6 : assertClosurePairs M u64Zero u64Zero 0 ≠ 0)
    (h6m : assertNoForbiddenMemseg S.circuits ≠ 0)
    (h7 : (assertClosureWidthsLoop M (systemRomWidths S.circuits) 0).fst ≠ 0)
    (h7' : (assertClosureWidthsLoop M (systemRomWidths S.circuits) 0).snd ≤
      shardHeaderListLen H * natListLen (systemRomWidths S.circuits))
    (h7b : assertUnsegmentedRomShardsOk S.circuits H ≠ 0)
    (h8 : (batchChallenges S H M pin).ok ≠ 0)
    (h9 : (messagesAcc extZero M (batchChallenges S H M pin).lch
      (batchChallenges S H M pin).fch).ok ≠ 0)
    (h10 : (verifyShardsWithFloor 1 S H P pin 0 (batchChallenges S H M pin).input
      (batchChallenges S H M pin).lch (batchChallenges S H M pin).fch
      (batchChallenges S H M pin).z0 (messagesAcc extZero M (batchChallenges S H M pin).lch
        (batchChallenges S H M pin).fch).lastAcc).ok = 1)
    (h10' : extIsZero (verifyShardsWithFloor 1 S H P pin 0 (batchChallenges S H M pin).input
      (batchChallenges S H M pin).lch (batchChallenges S H M pin).fch
      (batchChallenges S H M pin).z0 (messagesAcc extZero M (batchChallenges S H M pin).lch
        (batchChallenges S H M pin).fch).lastAcc).lastAcc ≠ 0) :
    verifyBatchWithFloor 1 S { headers := H, messages := M, proofs := P, pinned := pin } =
      { ok := 1, claims := batchClaims H } :=
  verifyBatch_accepts h1 h1' h2
    ((lookupsCountOk_bit _).resolve_left h3)
    ((circuitCallPullsOk_bit _).resolve_left h3b)
    ((batchRowsOk_bit _ _ _).resolve_left h4)
    ((rowBudgetOk_bit _ _).resolve_left h5)
    ((assertClosurePairs_bit _ _ _ _).resolve_left h6)
    ((CompressWrapSpec.assertNoForbiddenMemseg_zero_or_one _).resolve_left h6m)
    ((assertClosureWidthsLoop_bit _ _ _).resolve_left h7)
    h7'
    ((assertUnsegmentedRomShardsOk_bit _ _).resolve_left h7b)
    ((batchChallenges_ok_bit _ _ _ _).resolve_left h8)
    ((messagesAcc_ok_bit _ _ _ _).resolve_left h9)
    h10
    ((extIsZero_bit _).resolve_left h10')

/-! ## Well-formedness of what the strict mirror readers return -/

/-- **The strict mirror readers return well-formed values** at the length bound `2^32`: a decoded
key's pinning flag is `0` or `1`, an accepted preamble's headers, messages and claimed values are
well formed, and the shard proofs of an accepted counted reader are well formed. -/
structure StrictWfLeaves : Prop where
  pinning : ∀ s : ByteList, (readSystem s).ok ≠ 0 → (readSystem s).val.params.pinning < 2
  preamble : ∀ (d : DigestBytes) (pin : Nat) (s : ByteList), (aggrCheckPreamble d pin s).ok ≠ 0 →
    pin < 2 →
    ShardHeaderListWf (2 ^ 32) (aggrCheckPreamble d pin s).headers ∧
      BatchMessageListWf (2 ^ 32) (aggrCheckPreamble d pin s).messages ∧
      PinnedWf (2 ^ 32) pin (aggrCheckPreamble d pin s).pinned
  proofs : ∀ (s : ByteList) (n : Nat), (readShardProofVecN s n).ok ≠ 0 →
    ∀ q ∈ proofsL (readShardProofVecN s n).val, ShardProofWf (2 ^ 32) q

theorem proofsL_app : ∀ P Q : ShardProofList, proofsL (proofsApp P Q) = proofsL P ++ proofsL Q
  | .nil, _ => rfl
  | .cons p P, Q => by simp [proofsApp, proofsL, proofsL_app P Q]

theorem mem_leavesProofs {q : ShardProof} :
    ∀ {ls : List RangeLeafPiece}, q ∈ proofsL (leavesProofs ls) →
      ∃ p ∈ ls, q ∈ proofsL (leafShardProofs p)
  | [], h => by simp [leavesProofs, proofsL] at h
  | p :: ps, h => by
    simp only [leavesProofs, List.foldr, proofsL_app, List.mem_append] at h
    rcases h with h | h
    · exact ⟨p, by simp, h⟩
    · obtain ⟨p', hp', hq⟩ := mem_leavesProofs (ls := ps) h
      exact ⟨p', by simp [hp'], hq⟩

/-! ## The assembly -/

/-- **A range-accepted batch is accepted whole**, given the strict readers' well-formedness: the
assembled node of the root's key bytes, the claims of the preamble's headers and the canonical
encoding of the preamble with the leaves' shard proofs passes `aggr_load_sys(0)` and
`aggr_verify_child`. -/
theorem rangeAssembly_of (L : StrictWfLeaves) : RangeAssembly := by
  refine ⟨fun {dV dA vk pre leaves} hacc => ?_⟩
  obtain ⟨ap, ad, od, wR, hdV, -, hvk, hpre, hroot, hleaves, -, hi, acc, htile, hhi, hres⟩ := hacc
  have R := mroot_facts hroot
  rw [hvk, hpre, hdV] at R
  set vkL := CompressWrapSpec.ofUInt8List vk with hvkL
  set preL := CompressWrapSpec.ofUInt8List pre with hpreL
  set cb := wR.child0Preimage with hcb
  set d := (aggrParseRange cb).batchDigest with hd
  set S := (readSystem vkL).val with hS
  set pr := mpre vkL preL d with hpr
  set b := bchOf S pr with hb
  have LF : ∀ p ∈ leaves, MLeafFacts vkL preL p := fun p hp => mleaf_facts (hleaves p hp)
  obtain ⟨-, cov⟩ := tile_covers (d := d) leaves 0 extZero hi acc LF htile
  have hk : hi = shardHeaderListLen pr.headers := hhi.trans R.hi
  have hend : ∀ a : ExtGl, shardLoop S pr (shardHeaderListLen pr.headers) .nil a =
      { ok := 1, lastAcc := a } := by
    intro a
    simp only [shardLoop, shardHeaderListDrop_len, verifyShardsWithFloor]
  have eL : ∀ (P : ShardProofList) (a : ExtGl), shardLoop S pr 0 P a =
      verifyShardsWithFloor 1 S pr.headers P pr.pinned 0 b.input b.lch b.fch b.z0 a := by
    intro P a
    simp only [shardLoop, shardHeaderListDrop, openedRoundDrop, hb]
  have hcov : ∀ a : ExtGl, OutCong (verifyShardsWithFloor 1 S pr.headers (leavesProofs leaves)
      pr.pinned 0 b.input b.lch b.fch b.z0 a)
      { ok := 1, lastAcc := extAdd a (aggrParseRange cb).residual } := by
    intro a
    have c := cov .nil a
    rw [proofsApp_nil, hk, hend, eL] at c
    refine (verifyShards_congr 1 S b.input b.lch b.fch b.z0 _ _ _ _ _ _
      (extAdd_zero a).symm).trans (c.trans ⟨rfl, fun _ => ?_⟩)
    exact extAdd_congr (ExtCong.refl _) (extCong_of_extEq hres)
  have hbalOk : (messagesAcc (aggrParseRange cb).residual pr.messages b.lch b.fch).ok = 1 :=
    (messagesAcc_ok_bit _ _ _ _).resolve_left R.balanceOk
  have hbal : extIsZero (messagesAcc (aggrParseRange cb).residual pr.messages b.lch
      b.fch).lastAcc = 1 :=
    (extIsZero_bit _).resolve_left R.balance
  obtain ⟨hlen, hm0, htotOk, hzero⟩ := root_balance hcov hbalOk hbal
  have hvb : verifyBatchWithFloor 1 S
      { headers := pr.headers, messages := pr.messages, proofs := leavesProofs leaves,
        pinned := pr.pinned } = { ok := 1, claims := batchClaims pr.headers } :=
    verifyBatch_accepts' R.countPos R.countLe hlen R.lookups R.callPulls R.rows R.budget R.pairs
      R.no_forbidden_memseg R.widths
      R.widthsLe R.unsegRom R.bch (by rw [hb] at hm0; unfold bchOf at hm0; rw [hm0]; decide) htotOk
      (by rw [hb] at hzero; unfold bchOf at hzero; rw [hzero]; decide)
  have haddr : bytesToAddr preL = d := aggrCheckPreamble_addr R.preOk
  have hB : rangeAssembledBatch vkL preL leaves =
      { headers := pr.headers, messages := pr.messages, proofs := leavesProofs leaves,
        pinned := pr.pinned } := by
    simp only [rangeAssembledBatch, haddr, leavesProofs_eq, hpr, mpre]
  have hpin : S.params.pinning < 2 := L.pinning vkL R.sys
  obtain ⟨wH, wM, wP⟩ := L.preamble d S.params.pinning preL R.preOk hpin
  have wProofs : ShardProofListWf (2 ^ 32) (leavesProofs leaves) := by
    refine ⟨?_, fun q hq => ?_⟩
    · have h1 : shardHeaderListLen pr.headers ≤ 65536 := R.countLe
      have h2 : (proofsL (leavesProofs leaves)).length = shardHeaderListLen pr.headers :=
        (ProofDes.shardProofListLen_eq _).symm.trans hlen
      omega
    · obtain ⟨p, hp, hq⟩ := mem_leavesProofs hq
      exact L.proofs _ _ (LF p hp).prfs q hq
  have wf : BatchProofWf (2 ^ 32) S.params.pinning
      { headers := pr.headers, messages := pr.messages, proofs := leavesProofs leaves,
        pinned := pr.pinned } := ⟨wH, wM, wProofs, wP⟩
  have hsys : (readSystem vkL).ok = 1 :=
    (CompressWrapSpec.readSystem_ok_zero_or_one vkL).resolve_left R.sys
  have hone : (aggrOnlyClaim (batchClaims pr.headers)).ok = 1 :=
    (aggrOnlyClaim_ok_bit _).resolve_left R.oneClaim
  have hcore := verifyBatchBytesCore_of hsys hvb hone (le_refl _) wf
  have hrt := ProofDes.readBatchProof_encode (le_refl _) wf
  have vP : CompressWrapSpec.ValidBytes (encodeBatchProof S.params.pinning
      { headers := pr.headers, messages := pr.messages, proofs := leavesProofs leaves,
        pinned := pr.pinned }) :=
    (CompressWrapSpec.readBatchProof_sound _ _ (by rw [hrt])).2.1
  have hcw : ∀ c' ∈ (batchClaims pr.headers).toL, ProofDes.U64ListWf (2 ^ 32) c' ∧
      ProofDes.AllLtP c' := by
    intro c' hc'
    obtain ⟨hd', hd1, hd2⟩ := mem_batchClaims pr.headers c' hc'
    have hw := wH.2 hd' hd1
    exact ⟨hw.2.2.2.1.2 c' hd2, hw.2.2.2.2 c' hd2⟩
  have hcl := readClaims_encode (L := 2 ^ 32) (le_refl _)
    (by rw [aggrOnlyClaim_len hone]; omega) hcw
  have vC : CompressWrapSpec.ValidBytes (encodeClaims (batchClaims pr.headers)) :=
    (CompressWrapSpec.readClaims_sound _ (by rw [hcl])).2.1
  unfold WholeVmAccepted rangeAssembledNode nodeOf
  simp only [ofArr_mk, ← hvkL, ← hpreL, hB, ← hS]
  rw [ofUInt8List_toBytes _ vC, ofUInt8List_toBytes _ vP]
  unfold aggrVerifyChildBytes
  simp only [beq_self_eq_true, ite_true, R.key, digestWordsEqNat_self]
  exact hcore

/-- The strict readers' well-formedness (`Refine.Range.StrictWf`). -/
theorem strictWfLeaves : StrictWfLeaves where
  pinning := fun _ h => readSystem_pinning_lt h
  preamble := fun _ _ _ h hp => aggrCheckPreamble_wf h hp
  proofs := fun s n h => readShardProofVecN_wf s n h

/-- **The range assembly**: every batch the circuit accepts piecewise by a range tree, in the
mirror's statement `RangeAccepted`, is accepted whole. -/
theorem rangeAssembly : RangeAssembly := rangeAssembly_of strictWfLeaves

/-- info: 'Refine.Range.rangeAssembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.Range.rangeAssembly

end Refine.Range

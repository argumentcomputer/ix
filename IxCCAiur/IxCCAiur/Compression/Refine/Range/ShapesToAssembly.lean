import IxCCAiur.Compression.Refine.Range.Assembly
import IxCCAiur.Compression.Refine.Range.StrictWf

/-! # Shapes 10–12 (`verifyShapeRangeLeaf`/`Join`/`Root`) to `Refine.Range.range_assembly`

Connects the pure aggregation mirror's three range shapes (`AggregatePure.verifyShapeRangeLeaf`,
`verifyShapeRangeJoin`, `verifyShapeRangeRoot`) directly to `LeafOk`, `JoinOk`, and `RootOk` of
`Refine.Range.range_assembly` (`Assembly.lean`), and composes any accepted shape 10–12 witness
tree into whole-batch acceptance with `BatchProofWf (2^32)` discharged via `StrictWf`. -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire CompressWrapPure AggregatePure RecursionEntryPure
open Refine.ProofDes (ShardProofWf ShardProofListWf ShardHeaderListWf BatchMessageListWf PinnedWf
  BatchProofWf proofsL countBound)

/-! ## Private helper lemmas -/

private theorem ite_zero_one' {c : Prop} [Decidable c] {x : Nat} (h : (if c then 0 else x) = 1) :
    ¬c ∧ x = 1 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h
    exact ⟨hc, h⟩

private theorem u64BytesLe_bit' (x y : U64Bytes) : u64BytesLe x y = 0 ∨ u64BytesLe x y = 1 := by
  unfold u64BytesLe
  split_ifs <;> simp

private theorem digestBytesEq_ne' {a b : DigestBytes} (h : digestBytesEq a b ≠ 0) : a = b := by
  have h1 : digestBytesEq a b = 1 := by
    revert h; unfold digestBytesEq; split <;> simp
  exact (CompressWrapSpec.digestBytesEq_eq_one_iff a b).1 h1

private theorem digest32WordsEq_ne' {a b : Digest32Words} (h : digest32WordsEq a b ≠ 0) : a = b := by
  cases a; cases b
  unfold digest32WordsEq at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; rfl
  · exact absurd rfl h

private theorem readU64LE_u64Ok' {s : ByteList} (h : (readU64LE s).ok ≠ 0) :
    CompressWrapSpec.ValidU64Bytes (readU64LE s).val := by
  have h1 : (readU64LE s).ok = 1 :=
    (CompressWrapSpec.readU64LE_ok_zero_or_one s).resolve_left h
  exact (CompressWrapSpec.readU64LE_sound s h1).1

private theorem glLtPBytes_one' {x : U64Bytes} (h : glLtPBytes x ≠ 0) : glLtPBytes x = 1 := by
  revert h
  unfold glLtPBytes
  dsimp only
  split_ifs <;> simp

private theorem aggrParseRange_ok_bit' (b : ByteList) :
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

private theorem aggrParseRange_lo_hi' {b : ByteList} (h : (aggrParseRange b).ok ≠ 0) :
    CompressWrapSpec.ValidU64Bytes (aggrParseRange b).lo ∧ glLtPBytes (aggrParseRange b).lo = 1 ∧
      CompressWrapSpec.ValidU64Bytes (aggrParseRange b).hi ∧ glLtPBytes (aggrParseRange b).hi = 1 := by
  revert h
  unfold aggrParseRange
  dsimp only
  split; · simp
  split; · simp
  split; · simp
  rename_i h2
  split; · simp
  rename_i h3
  split; · simp
  split; · simp
  split; · simp
  cases (readU64LE (readU64LE (readU64LE (readU64LE (readU64LE
      (readDigest (readU8 b).rest).rest).rest).rest).rest).rest).rest with
  | cons _ _ => simp
  | nil =>
    intro _
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h2 h3
    exact ⟨readU64LE_u64Ok' h2.1, glLtPBytes_one' h2.2, readU64LE_u64Ok' h3.1, glLtPBytes_one' h3.2⟩

private theorem rangeLo_le_rangeHi' {b : ByteList} (h : (aggrParseRange b).ok ≠ 0)
    (hle : u64BytesLe (aggrParseRange b).lo (aggrParseRange b).hi ≠ 0) :
    rangeLo (aggrParseRange b) ≤ rangeHi (aggrParseRange b) := by
  obtain ⟨vlo, llo, vhi, lhi⟩ := aggrParseRange_lo_hi' h
  have h1 : u64BytesLe (aggrParseRange b).lo (aggrParseRange b).hi = 1 :=
    (u64BytesLe_bit' _ _).resolve_left hle
  unfold rangeLo rangeHi
  rw [(CompressWrapSpec.glValBytes_of_ltP vlo llo).1,
      (CompressWrapSpec.glValBytes_of_ltP vhi lhi).1]
  exact (CompressWrapSpec.u64BytesLe_eq_one_iff vlo vhi).1 h1

private theorem aggrCheckPreamble_addr' {d : DigestBytes} {pin : Nat} {pre : ByteList}
    (h : (aggrCheckPreamble d pin pre).ok ≠ 0) : bytesToAddr pre = d := by
  revert h
  unfold aggrCheckPreamble
  dsimp only
  split
  · simp
  · rename_i hc
    intro _
    exact digestBytesEq_ne' (by simpa using hc)

private theorem aggrVerifyRange_ok_bit' (S : SysKey) (inp : ByteList) (lch fch z0 : ExtGl) :
    ∀ (n : Nat) (hs : ShardHeaderList) (ps : ShardProofList) (pin : OpenedRound) (sh : Nat) (a : ExtGl),
      (aggrVerifyRangeWithFloor 1 S hs ps pin sh n inp lch fch z0 a).ok = 0 ∨
      (aggrVerifyRangeWithFloor 1 S hs ps pin sh n inp lch fch z0 a).ok = 1
  | 0, _, .nil, _, _, _ => Or.inr rfl
  | 0, _, .cons _ _, _, _, _ => Or.inl rfl
  | n + 1, .nil, _, _, _, _ => Or.inl rfl
  | n + 1, .cons _ _, .nil, _, _, _ => Or.inl rfl
  | n + 1, .cons h hs, .cons q qs, pin, sh, a => by
    unfold aggrVerifyRangeWithFloor; dsimp only; split
    · exact Or.inl rfl
    · exact aggrVerifyRange_ok_bit' S inp lch fch z0 n hs qs (restPins pin) (sh + 1) _

private theorem rangeRun_ok_bit' (S : SysKey) (P : Preamble) (lo n : Nat)
    (Q : ShardProofList) (a : ExtGl) :
    (rangeRun S P lo n Q a).ok = 0 ∨ (rangeRun S P lo n Q a).ok = 1 :=
  aggrVerifyRange_ok_bit' S (bchOf S P).input (bchOf S P).lch (bchOf S P).fch (bchOf S P).z0
    n (shardHeaderListDrop lo P.headers) Q (openedRoundDrop lo P.pinned) lo a

private theorem glIsZero_bit' (x : Nat) : glIsZero x = 0 ∨ glIsZero x = 1 := by
  unfold glIsZero; split <;> simp

private theorem extIsZero_bit' (e : ExtGl) : extIsZero e = 0 ∨ extIsZero e = 1 := by
  unfold extIsZero
  rcases glIsZero_bit' e.c0 with h0 | h0 <;> rcases glIsZero_bit' e.c1 with h1 | h1 <;>
    simp [h0, h1]
  exact glIsZero_bit' e.c2

private theorem messagesAcc_ok_bit' (lch fch : ExtGl) : ∀ (ms : BatchMessageList) (a : ExtGl),
    (messagesAcc a ms lch fch).ok = 0 ∨ (messagesAcc a ms lch fch).ok = 1
  | .nil, a => by simp [messagesAcc]
  | .cons m rest, a => by
    unfold messagesAcc; dsimp only; split
    · exact Or.inl rfl
    · exact messagesAcc_ok_bit' lch fch rest _

private theorem aggrOnlyClaim_ok_bit' (cs : U64ListList) :
    (aggrOnlyClaim cs).ok = 0 ∨ (aggrOnlyClaim cs).ok = 1 := by
  unfold aggrOnlyClaim; split <;> simp

private theorem lookupsCountOk_bit' : ∀ cs : SysCircuitList, lookupsCountOk cs = 0 ∨ lookupsCountOk cs = 1
  | .nil => Or.inr rfl
  | .cons c rest => by
    unfold lookupsCountOk; split
    · exact lookupsCountOk_bit' rest
    · exact Or.inl rfl

private theorem batchRowsOk_bit' (w : NatList) : ∀ (hs : ShardHeaderList) (acc : Nat),
    batchRowsOk w hs acc = 0 ∨ batchRowsOk w hs acc = 1
  | .nil, _ => Or.inr rfl
  | .cons h rest, acc => by
    unfold batchRowsOk; dsimp only; split
    · exact batchRowsOk_bit' w rest _
    · exact Or.inl rfl

private theorem circuitCallPullsOk_bit' : ∀ cs : SysCircuitList,
    circuitCallPullsOk cs = 0 ∨ circuitCallPullsOk cs = 1
  | .nil => Or.inr rfl
  | .cons c rest => by
    unfold circuitCallPullsOk
    cases c.lookups with
    | nil => exact circuitCallPullsOk_bit' rest
    | cons _ _ =>
      dsimp only
      split
      · exact circuitCallPullsOk_bit' rest
      · split
        · exact Or.inl rfl
        · exact circuitCallPullsOk_bit' rest

private theorem assertUnsegmentedRomShardsOk_bit' (cs : SysCircuitList) (H : ShardHeaderList) :
    assertUnsegmentedRomShardsOk cs H = 0 ∨ assertUnsegmentedRomShardsOk cs H = 1 := by
  unfold assertUnsegmentedRomShardsOk
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

private theorem rowBudgetOk_bit' (S : SysKey) (H : ShardHeaderList) :
    rowBudgetOk S H = 0 ∨ rowBudgetOk S H = 1 :=
  CompressWrapSpec.rowBudgetOk_zero_or_one S H

private theorem assertClosurePairs_bit' : ∀ (ms : BatchMessageList) (pw pb : U64Bytes) (c : Nat),
    assertClosurePairs ms pw pb c = 0 ∨ assertClosurePairs ms pw pb c = 1
  | .nil, _, _, _ => Or.inr rfl
  | .cons pull rest1, pw, pb, c => by
    unfold assertClosurePairs; split
    · exact Or.inl rfl
    · cases rest1 with
      | nil => exact Or.inl rfl
      | cons push rest =>
        dsimp only; split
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
                          · exact assertClosurePairs_bit' rest pw' qb (c + 1)
                          · exact Or.inl rfl

private theorem assertClosureWidthsLoop_bit' : ∀ (ms : BatchMessageList) (rw : NatList) (p : Nat),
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
              dsimp only; split
              · exact assertClosureWidthsLoop_bit' rest rw (p + 1)
              · exact Or.inl rfl

private theorem batchFiatShamir_ok_bit' (tl : U64List) (prep : DigestBytesList)
    (H : ShardHeaderList) (M : BatchMessageList) :
    (batchFiatShamir tl prep H M).ok = 0 ∨ (batchFiatShamir tl prep H M).ok = 1 := by
  unfold batchFiatShamir; generalize chSampleExt _ = sl; dsimp only; split
  · exact Or.inl rfl
  · generalize chSampleExt _ = sf; split
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem pinnedFiatShamir_ok_bit' (tl : U64List) (prep : DigestBytesList)
    (H : ShardHeaderList) (M : BatchMessageList) (pin : OpenedRound) :
    (pinnedFiatShamir tl prep H M pin).ok = 0 ∨ (pinnedFiatShamir tl prep H M pin).ok = 1 := by
  unfold pinnedFiatShamir; generalize chSampleExt _ = sz; dsimp only; split
  · exact Or.inl rfl
  · generalize chSampleExt _ = sl; split
    · exact Or.inl rfl
    · generalize chSampleExt _ = sf; split
      · exact Or.inl rfl
      · exact Or.inr rfl

private theorem batchChallenges_ok_bit' (S : SysKey) (H : ShardHeaderList) (M : BatchMessageList)
    (pin : OpenedRound) :
    (batchChallenges S H M pin).ok = 0 ∨ (batchChallenges S H M pin).ok = 1 := by
  unfold batchChallenges; dsimp only
  split
  · split
    · exact Or.inl rfl
    · exact pinnedFiatShamir_ok_bit' _ _ _ _ _
  · cases pin with
    | cons _ _ => exact Or.inl rfl
    | nil => exact batchFiatShamir_ok_bit' _ _ _ _

private theorem proofsL_app' : ∀ P Q : ShardProofList, proofsL (proofsApp P Q) = proofsL P ++ proofsL Q
  | .nil, _ => rfl
  | .cons p P, Q => by simp [proofsApp, proofsL, proofsL_app' P Q]

private def mpre' (vk pre : ByteList) (d : DigestBytes) : Preamble :=
  let r := aggrCheckPreamble d (readSystem vk).val.params.pinning pre
  { headers := r.headers, messages := r.messages, pinned := r.pinned }

/-! ## Strict-to-lax preamble agreement -/

private theorem readCount_eq_lax {s : ByteList} (h : (readCount s).ok ≠ 0) :
    readCountLax s = readCount s := by
  revert h
  unfold readCount readCountLax
  generalize readU64LE s = r
  dsimp only
  split
  · simp
  · split
    · rename_i hzero
      simp only [beq_iff_eq] at hzero
      intro _
      have h4 : r.val.b4 = 0 := by omega
      have h5 : r.val.b5 = 0 := by omega
      have h6 : r.val.b6 = 0 := by omega
      have h7 : r.val.b7 = 0 := by omega
      simp [h7, WireBridge.u64Val, h4, h5, h6]
    · simp

private theorem readU8Vec_eq_lax {s : ByteList} (h : (readU8Vec s).ok ≠ 0) :
    readU8VecLax s = readU8Vec s := by
  revert h; unfold readU8Vec readU8VecLax; dsimp only
  split
  · simp
  · rename_i hc; intro _; rw [readCount_eq_lax (by simpa using hc)]; simp [hc]

private theorem readMerkleCap_eq_lax {s : ByteList} (h : (readMerkleCap s).ok ≠ 0) :
    readMerkleCapLax s = readMerkleCap s := by
  revert h; unfold readMerkleCap readMerkleCapLax; dsimp only
  split
  · simp
  · rename_i hc; intro _
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hc
    rw [readCount_eq_lax hc.1]; simp [hc.1, hc.2]

private theorem readCanonicalU64VecN_of_readU64VecN :
    ∀ (n : Nat) (s : ByteList),
      (readU64VecN s n).ok ≠ 0 → u64ListAllLtP (readU64VecN s n).val ≠ 0 →
      readCanonicalU64VecN s n = readU64VecN s n
  | 0, _, _, _ => rfl
  | n + 1, s, hok, hlt => by
    unfold readU64VecN at hok hlt ⊢; unfold readCanonicalU64VecN; dsimp only at hok hlt ⊢
    split at hok
    · exact absurd rfl hok
    · rename_i hr
      have hrf : ((readU64LE s).ok == 0) = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      unfold u64ListAllLtP at hlt
      split at hlt
      · rename_i hg
        have hgn : glLtPBytes (readU64LE s).val ≠ 0 := by simp only [beq_iff_eq] at hg; omega
        simp only [beq_false_of_ne hgn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [readCanonicalU64VecN_of_readU64VecN n _ hok hlt]
      · exact absurd rfl hlt

private theorem readClaimsNLax_of_readU64VecVecN :
    ∀ (n : Nat) (s : ByteList),
      (readU64VecVecN s n).ok ≠ 0 → u64ListListAllLtP (readU64VecVecN s n).val ≠ 0 →
      readClaimsNLax s n = readU64VecVecN s n
  | 0, _, _, _ => rfl
  | n + 1, s, hok, hlt => by
    unfold readU64VecVecN at hok hlt ⊢; unfold readClaimsNLax; dsimp only at hok hlt ⊢
    split at hok
    · exact absurd rfl hok
    · rename_i hr
      have hrf : ((readU64Vec s).ok == 0) = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      unfold u64ListListAllLtP at hlt
      split at hlt
      · rename_i hg
        have hlt1 : u64ListAllLtP (readU64Vec s).val ≠ 0 := by simp only [beq_iff_eq] at hg; omega
        have hr' : (readU64Vec s).ok ≠ 0 := by simpa using hr
        unfold readU64Vec at hr' hlt1; dsimp only at hr' hlt1
        split at hr'
        · exact absurd rfl hr'
        · rename_i hcnt
          have hcntf : ((readCount s).ok == 0) = false := Bool.eq_false_iff.mpr hcnt
          simp only [hcntf, Bool.false_eq_true, ↓reduceIte] at hlt1
          have hclax := readCount_eq_lax (by simpa using hcnt)
          have hcan := readCanonicalU64VecN_of_readU64VecN (readCount s).val (readCount s).rest hr' hlt1
          have hvecEq : readU64Vec s = readU64VecN (readCount s).rest (readCount s).val := by
            simp [readU64Vec, hcntf]
          rw [hclax]
          simp only [hcntf, Bool.false_eq_true, ↓reduceIte, hcan, ← hvecEq, hrf]
          rw [readClaimsNLax_of_readU64VecVecN n _ hok hlt]
      · exact absurd rfl hlt

private theorem readClaimsLax_of_readU64VecVec {s : ByteList}
    (hok : (readU64VecVec s).ok ≠ 0) (hlt : u64ListListAllLtP (readU64VecVec s).val ≠ 0) :
    readClaimsLax s = readU64VecVec s := by
  unfold readU64VecVec at hok hlt ⊢; unfold readClaimsLax; dsimp only at hok hlt ⊢
  split at hok
  · exact absurd rfl hok
  · rename_i hcnt
    have hcntf : ((readCount s).ok == 0) = false := Bool.eq_false_iff.mpr hcnt
    simp only [hcntf, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    rw [readCount_eq_lax (by simpa using hcnt)]
    simp only [hcntf, Bool.false_eq_true, ↓reduceIte]
    exact readClaimsNLax_of_readU64VecVecN _ _ hok hlt

private theorem readShardHeader_eq_lax {s : ByteList} (h : (readShardHeader s).ok ≠ 0) :
    readShardHeaderLax s = readShardHeader s := by
  revert h; unfold readShardHeader readShardHeaderLax; dsimp only
  split; · simp
  rename_i h0; split; · simp
  rename_i h1; split; · simp
  rename_i h2; split; · simp
  rename_i h3; split; · simp
  rename_i h4; intro _
  rw [readU8Vec_eq_lax (by simpa using h0)]; simp only [h0]
  rw [readMerkleCap_eq_lax (by simpa using h1)]; simp only [h1]
  rw [readU8Vec_eq_lax (by simpa using h2)]; simp only [h2]
  rw [readClaimsLax_of_readU64VecVec (by simpa using h3) (by simpa using h4)]; simp [h3]

private theorem readShardHeaderVecN_eq_lax :
    ∀ (n : Nat) (s : ByteList), (readShardHeaderVecN s n).ok ≠ 0 →
      readShardHeaderVecNLax s n = readShardHeaderVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    unfold readShardHeaderVecN at h ⊢; unfold readShardHeaderVecNLax; dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hr
      have hrf : ((readShardHeader s).ok == 0) = false := Bool.eq_false_iff.mpr hr
      rw [readShardHeader_eq_lax (by simpa using hr)]
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      rw [readShardHeaderVecN_eq_lax n _ h]

private theorem readBatchMessage_eq_lax {s : ByteList} (h : (readBatchMessage s).ok ≠ 0) :
    readBatchMessageLax s = readBatchMessage s := by
  revert h; unfold readBatchMessage readBatchMessageLax; dsimp only
  split; · simp
  rename_i h0; split; · simp
  rename_i h1; intro _
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
  have hok0 := h0.1; have hlt0 := h0.2
  unfold readU64Vec at hok0 hlt0; dsimp only at hok0 hlt0
  split at hok0
  · exact absurd rfl hok0
  · rename_i hcnt
    have hcntf : ((readCount s).ok == 0) = false := Bool.eq_false_iff.mpr hcnt
    simp only [hcntf, Bool.false_eq_true, ↓reduceIte] at hlt0
    have hclax := readCount_eq_lax (by simpa using hcnt)
    have hcan := readCanonicalU64VecN_of_readU64VecN (readCount s).val (readCount s).rest hok0 hlt0
    have hvecEq : readU64Vec s = readU64VecN (readCount s).rest (readCount s).val := by
      simp [readU64Vec, hcntf]
    rw [hclax]
    simp only [hcntf, Bool.false_eq_true, ↓reduceIte, hcan, ← hvecEq, beq_false_of_ne h0.1, h1]

private theorem readBatchMessageVecN_eq_lax :
    ∀ (n : Nat) (s : ByteList), (readBatchMessageVecN s n).ok ≠ 0 →
      readBatchMessageVecNLax s n = readBatchMessageVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    unfold readBatchMessageVecN at h ⊢; unfold readBatchMessageVecNLax; dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hr
      have hrf : ((readBatchMessage s).ok == 0) = false := Bool.eq_false_iff.mpr hr
      rw [readBatchMessage_eq_lax (by simpa using hr)]
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      rw [readBatchMessageVecN_eq_lax n _ h]

private theorem readExtVec_eq_lax {s : ByteList} (h : (readExtVec s).ok ≠ 0) :
    readExtVecLax s = readExtVec s := by
  revert h; unfold readExtVec readExtVecLax; dsimp only
  split
  · simp
  · rename_i hc; intro _; rw [readCount_eq_lax (by simpa using hc)]; simp [hc]

private theorem readExtVecVecN_eq_lax :
    ∀ (n : Nat) (s : ByteList), (readExtVecVecN s n).ok ≠ 0 →
      readExtVecVecNLax s n = readExtVecVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    unfold readExtVecVecN at h ⊢; unfold readExtVecVecNLax; dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hr
      have hrf : ((readExtVec s).ok == 0) = false := Bool.eq_false_iff.mpr hr
      rw [readExtVec_eq_lax (by simpa using hr)]
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      rw [readExtVecVecN_eq_lax n _ h]

private theorem readOpenedRoundN_eq_lax :
    ∀ (n : Nat) (s : ByteList), (readOpenedRoundN s n).ok ≠ 0 →
      readOpenedRoundNLax s n = readOpenedRoundN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    unfold readOpenedRoundN at h ⊢; unfold readOpenedRoundNLax; dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hr
      have hrf : ((readExtVecVec s).ok == 0) = false := Bool.eq_false_iff.mpr hr
      have hr' : (readExtVecVec s).ok ≠ 0 := by simpa using hr
      unfold readExtVecVec at hr'; dsimp only at hr'
      split at hr'
      · exact absurd rfl hr'
      · rename_i hcnt
        have hcntf : ((readCount s).ok == 0) = false := Bool.eq_false_iff.mpr hcnt
        have hvecEq : readExtVecVec s = readExtVecVecN (readCount s).rest (readCount s).val := by
          simp [readExtVecVec, hcntf]
        rw [readCount_eq_lax (by simpa using hcnt)]
        simp only [hcntf, Bool.false_eq_true, ↓reduceIte, readExtVecVecN_eq_lax _ _ hr', ← hvecEq, hrf]
        rw [readOpenedRoundN_eq_lax n _ h]

private theorem readPinnedValues_eq_lax {pin : Nat} {s : ByteList}
    (hpin : pin < 2) (h : (readPinnedValues pin s).ok ≠ 0) :
    readPinnedLax pin s = readPinnedValues pin s := by
  unfold readPinnedValues at h ⊢; unfold readPinnedLax
  have hp : pin = 0 ∨ pin = 1 := by omega
  rcases hp with rfl | rfl
  · simp
  · simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    unfold readOpenedRound at h ⊢; dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hcnt
      have hcntf : ((readCount s).ok == 0) = false := Bool.eq_false_iff.mpr hcnt
      rw [readCount_eq_lax (by simpa using hcnt)]
      simp only [hcntf, Bool.false_eq_true, ↓reduceIte]
      exact readOpenedRoundN_eq_lax _ _ h

/-- Any preamble accepted by the strict mirror reader `aggrCheckPreamble` at `pin < 2`
is also parsed to the exact same `Preamble` by `readPreambleLax`. -/
theorem readPreambleLax_of_aggrCheckPreamble {d : DigestBytes} {pin : Nat} {pre : ByteList}
    (hpin : pin < 2) (h : (aggrCheckPreamble d pin pre).ok ≠ 0) :
    readPreambleLax pin pre = some
      { headers := (aggrCheckPreamble d pin pre).headers
        messages := (aggrCheckPreamble d pin pre).messages
        pinned := (aggrCheckPreamble d pin pre).pinned } := by
  unfold aggrCheckPreamble at h ⊢; dsimp only at h ⊢
  split at h; · exact absurd rfl h
  rename_i hd; have hdf : (digestBytesEq (bytesToAddr pre) d == 0) = false := Bool.eq_false_iff.mpr hd
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  split at h; · exact absurd rfl h
  rename_i hrh; have hrhf : ((readShardHeaderVec pre).ok == 0) = false := Bool.eq_false_iff.mpr hrh
  simp only [hrhf, Bool.false_eq_true, ↓reduceIte]
  split at h; · exact absurd rfl h
  rename_i hrm; have hrmf : ((readBatchMessageVec (readShardHeaderVec pre).rest).ok == 0) = false := Bool.eq_false_iff.mpr hrm
  simp only [hrmf, Bool.false_eq_true, ↓reduceIte]
  split at h; · exact absurd rfl h
  rename_i hrp; have hrpf : ((readPinnedValues pin (readBatchMessageVec (readShardHeaderVec pre).rest).rest).ok == 0) = false := Bool.eq_false_iff.mpr hrp
  simp only [hrpf, Bool.false_eq_true, ↓reduceIte]
  cases hrest : (readPinnedValues pin (readBatchMessageVec (readShardHeaderVec pre).rest).rest).rest with
  | cons _ _ => rw [hrest] at h; exact absurd rfl h
  | nil =>
    have hrh' : (readShardHeaderVec pre).ok ≠ 0 := by simpa using hrh
    have hrm' : (readBatchMessageVec (readShardHeaderVec pre).rest).ok ≠ 0 := by simpa using hrm
    have hrp' : (readPinnedValues pin (readBatchMessageVec (readShardHeaderVec pre).rest).rest).ok ≠ 0 := by simpa using hrp
    unfold readPreambleLax
    unfold readShardHeaderVec at hrh'; dsimp only at hrh'
    split at hrh'; · exact absurd rfl hrh'
    rename_i hch; have hchf : ((readCount pre).ok == 0) = false := Bool.eq_false_iff.mpr hch
    have hhEq : readShardHeaderVec pre = readShardHeaderVecN (readCount pre).rest (readCount pre).val := by
      simp [readShardHeaderVec, hchf]
    rw [readCount_eq_lax (by simpa using hch)]
    simp only [hchf, Bool.false_eq_true, ↓reduceIte, readShardHeaderVecN_eq_lax _ _ hrh', ← hhEq, hrhf]
    unfold readBatchMessageVec at hrm'; dsimp only at hrm'
    split at hrm'; · exact absurd rfl hrm'
    rename_i hcm; have hcmf : ((readCount (readShardHeaderVec pre).rest).ok == 0) = false := Bool.eq_false_iff.mpr hcm
    have hmEq : readBatchMessageVec (readShardHeaderVec pre).rest =
        readBatchMessageVecN (readCount (readShardHeaderVec pre).rest).rest
          (readCount (readShardHeaderVec pre).rest).val := by
      simp [readBatchMessageVec, hcmf]
    rw [readCount_eq_lax (by simpa using hcm)]
    simp only [hcmf, Bool.false_eq_true, ↓reduceIte, readBatchMessageVecN_eq_lax _ _ hrm', ← hmEq, hrmf]
    rw [readPinnedValues_eq_lax hpin hrp']
    simp only [hrpf, Bool.false_eq_true, ↓reduceIte, hrest]

/-! ## Monotonicity of `ShardProofWf` in the list length bound -/

private theorem u8ListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {xs : NatList}
    (h : ProofDes.U8ListWf L₁ xs) : ProofDes.U8ListWf L₂ xs :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, h.2⟩

private theorem u64ListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {xs : U64List}
    (h : ProofDes.U64ListWf L₁ xs) : ProofDes.U64ListWf L₂ xs :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, h.2⟩

private theorem u64ListListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {xss : U64ListList}
    (h : ProofDes.U64ListListWf L₁ xss) : ProofDes.U64ListListWf L₂ xss :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, fun xs hxs => u64ListWf_mono hL (h.2 xs hxs)⟩

private theorem u64List3Wf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {xsss : U64List3}
    (h : ProofDes.U64List3Wf L₁ xsss) : ProofDes.U64List3Wf L₂ xsss :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, fun xss hxss => u64ListListWf_mono hL (h.2 xss hxss)⟩

private theorem extListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {es : ExtGlList}
    (h : ProofDes.ExtListWf L₁ es) : ProofDes.ExtListWf L₂ es :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, h.2⟩

private theorem extListListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {ess : ExtGlListList}
    (h : ProofDes.ExtListListWf L₁ ess) : ProofDes.ExtListListWf L₂ ess :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, fun es hes => extListWf_mono hL (h.2 es hes)⟩

private theorem openedRoundWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {r : OpenedRound}
    (h : ProofDes.OpenedRoundWf L₁ r) : ProofDes.OpenedRoundWf L₂ r :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, fun ess hess => extListListWf_mono hL (h.2 ess hess)⟩

private theorem digestListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {ds : DigestBytesList}
    (h : ProofDes.DigestListWf L₁ ds) : ProofDes.DigestListWf L₂ ds :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, h.2⟩

private theorem capListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {cs : MerkleCapList}
    (h : ProofDes.CapListWf L₁ cs) : ProofDes.CapListWf L₂ cs :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, h.2⟩

private theorem batchOpeningListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {bos : BatchMultiOpeningList}
    (h : ProofDes.BatchOpeningListWf L₁ bos) : ProofDes.BatchOpeningListWf L₂ bos :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, fun bo hbo =>
    ⟨u64List3Wf_mono hL (h.2 bo hbo).1, digestListWf_mono hL (h.2 bo hbo).2⟩⟩

private theorem commitStepListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {sts : CommitPhaseMultiStepList}
    (h : ProofDes.CommitStepListWf L₁ sts) : ProofDes.CommitStepListWf L₂ sts :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, fun st hst =>
    ⟨(h.2 st hst).1, extListListWf_mono hL (h.2 st hst).2.1, digestListWf_mono hL (h.2 st hst).2.2⟩⟩

private theorem friProofWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {fp : FriProof}
    (h : ProofDes.FriProofWf L₁ fp) : ProofDes.FriProofWf L₂ fp :=
  ⟨capListWf_mono hL h.1, u64ListWf_mono hL h.2.1, batchOpeningListWf_mono hL h.2.2.1,
   commitStepListWf_mono hL h.2.2.2.1, extListWf_mono hL h.2.2.2.2.1, h.2.2.2.2.2⟩

private theorem prepWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {p : PreprocessedOpt}
    (h : ProofDes.PrepWf L₁ p) : ProofDes.PrepWf L₂ p := by
  cases p with
  | noPreprocessed => trivial
  | somePreprocessed r => exact openedRoundWf_mono hL h

theorem shardProofWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {p : ShardProof}
    (h : ShardProofWf L₁ p) : ShardProofWf L₂ p :=
  ⟨u8ListWf_mono hL h.1, h.2.1, extListWf_mono hL h.2.2.1, u8ListWf_mono hL h.2.2.2.1,
   friProofWf_mono hL h.2.2.2.2.1, openedRoundWf_mono hL h.2.2.2.2.2.1,
   prepWf_mono hL h.2.2.2.2.2.2.1, openedRoundWf_mono hL h.2.2.2.2.2.2.2.1,
   openedRoundWf_mono hL h.2.2.2.2.2.2.2.2⟩

theorem shardProofListWf_mono {L₁ L₂ : Nat} (hL : L₁ ≤ L₂) {ps : ShardProofList}
    (h : ShardProofListWf L₁ ps) : ShardProofListWf L₂ ps :=
  ⟨Nat.lt_of_lt_of_le h.1 hL, fun p hp => shardProofWf_mono hL (h.2 p hp)⟩

private theorem readShardProofVecN_len :
    ∀ (n : Nat) (s : ByteList), (readShardProofVecN s n).ok ≠ 0 →
      (proofsL (readShardProofVecN s n).val).length = n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    unfold readShardProofVecN at h ⊢; dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hr
      simp only [hr, Bool.false_eq_true, ↓reduceIte, proofsL, List.length_cons]
      exact congrArg (· + 1) (readShardProofVecN_len n _ h)

/-! ## Shapes 10, 11, 12 to `LeafNode`/`JoinNode`/`RootNode` and `LeafOk`/`JoinOk`/`RootOk` -/

/-- Extract the `LeafNode` from a shape-10 (`verifyShapeRangeLeaf`) witness. -/
def leafNodeOf (w : AggrStepWitness) : LeafNode :=
  { keyBytes := w.rangeVkBytes
    preambleBytes := w.rangePreambleBytes
    outBytes := w.outputBytes
    preamble := mpre' w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest
    proofs := (readShardProofVecN (readCount w.rangeShardProofsBytes).rest
      (readCount w.rangeShardProofsBytes).val).val }

/-- Extract the `JoinNode` from a shape-11 (`verifyShapeRangeJoin`) witness. -/
def joinNodeOf (w : AggrStepWitness) : JoinNode :=
  { leftBytes := w.child0Preimage
    rightBytes := w.child1Preimage
    outBytes := w.outputBytes }

/-- Extract the `RootNode` from a shape-12 (`verifyShapeRangeRoot`) witness. -/
def rootNodeOf (w : AggrStepWitness) : RootNode :=
  { childBytes := w.child0Preimage
    keyBytes := w.rangeVkBytes
    preambleBytes := w.rangePreambleBytes
    preamble := mpre' w.rangeVkBytes w.rangePreambleBytes
      (aggrParseRange w.child0Preimage).batchDigest }

/-- **Shape 10 → `LeafOk`**: any accepted `verifyShapeRangeLeaf 1` step satisfies `LeafOk` of
`Refine.Range.range_assembly`, binds its output bytes to `od`, and produces `2^32`-well-formed
shard proofs. -/
theorem leafOk_of_verifyShapeRangeLeaf {ap : AllowedParams} {od : Digest32Words}
    {w : AggrStepWitness} (h : verifyShapeRangeLeaf 1 ap od w = 1) :
    LeafOk ap.ixvmVkDigest (leafNodeOf w) ∧ stmtDigest (leafNodeOf w).outBytes = od ∧
      ShardProofListWf (2 ^ 32) (leafNodeOf w).proofs := by
  unfold verifyShapeRangeLeaf at h
  obtain ⟨c1, h⟩ := ite_zero_one' h
  generalize hpSys : readSystem w.rangeVkBytes = pSys at h
  obtain ⟨c2, h⟩ := ite_zero_one' h
  obtain ⟨c3, h⟩ := ite_zero_one' h
  generalize hpRng : aggrParseRange w.outputBytes = pRng at h
  obtain ⟨c4, h⟩ := ite_zero_one' h
  generalize hpPre : aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes = pPre at h
  obtain ⟨c5, h⟩ := ite_zero_one' h
  generalize hbfs : batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned = bfs at h
  obtain ⟨c6, h⟩ := ite_zero_one' h
  obtain ⟨c7, h⟩ := ite_zero_one' h
  generalize hlo : glValBytes pRng.lo = lo at h
  generalize hhi : glValBytes pRng.hi = hi at h
  generalize hrCnt : readCount w.rangeShardProofsBytes = rCnt at h
  obtain ⟨c8, h⟩ := ite_zero_one' h
  generalize hrPrfs : readShardProofVecN rCnt.rest (hi - lo) = rPrfs at h
  obtain ⟨c9, h⟩ := ite_zero_one' h
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at c8
  cases hrest : rPrfs.rest with
  | cons _ _ => rw [hrest] at h; cases h
  | nil =>
    rw [hrest] at h
    generalize hvr : aggrVerifyRangeWithFloor 1 pSys.val
      (shardHeaderListDrop lo pPre.headers) rPrfs.val (openedRoundDrop lo pPre.pinned) lo
      (hi - lo) bfs.input bfs.lch bfs.fch bfs.z0 extZero = vr at h
    dsimp only at h
    obtain ⟨c10, h⟩ := ite_zero_one' h
    have hkey : stmtDigest w.rangeVkBytes = ap.ixvmVkDigest :=
      digest32WordsEq_ne' (by simpa [stmtDigest] using c1)
    have hout : stmtDigest w.outputBytes = od := by
      unfold checkPreimageDigest at c3
      exact digest32WordsEq_ne' (by simpa [stmtDigest] using c3)
    have hsys : (readSystem w.rangeVkBytes).ok ≠ 0 := by rw [hpSys]; simpa using c2
    have hstmt : (aggrParseRange w.outputBytes).ok ≠ 0 := by rw [hpRng]; simpa using c4
    have hpre : (aggrCheckPreamble (aggrParseRange w.outputBytes).batchDigest
        (readSystem w.rangeVkBytes).val.params.pinning w.rangePreambleBytes).ok ≠ 0 := by
      rw [hpRng, hpSys, hpPre]; simpa using c5
    have hmpreEq : mpre' w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest =
        { headers := pPre.headers, messages := pPre.messages, pinned := pPre.pinned } := by
      unfold mpre'; rw [hpRng, hpSys, hpPre]
    have hbch : (bchOf (readSystem w.rangeVkBytes).val
        (mpre' w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest)).ok ≠ 0 := by
      unfold bchOf; rw [hmpreEq, hpSys, hbfs]; simpa using c6
    have hle : u64BytesLe (aggrParseRange w.outputBytes).lo (aggrParseRange w.outputBytes).hi ≠ 0 := by
      rw [hpRng]; simpa using c7
    have hprfsEq : readShardProofVecN (readCount w.rangeShardProofsBytes).rest
        (readCount w.rangeShardProofsBytes).val = rPrfs := by
      rw [hrCnt, c8.2, hrPrfs]
    have hprfs : (readShardProofVecN (readCount w.rangeShardProofsBytes).rest
        (readCount w.rangeShardProofsBytes).val).ok ≠ 0 := by
      rw [hprfsEq]; simpa using c9
    have hrunEq : rangeRun (readSystem w.rangeVkBytes).val
        (mpre' w.rangeVkBytes w.rangePreambleBytes (aggrParseRange w.outputBytes).batchDigest)
        (rangeLo (aggrParseRange w.outputBytes))
        (rangeHi (aggrParseRange w.outputBytes) - rangeLo (aggrParseRange w.outputBytes))
        (readShardProofVecN (readCount w.rangeShardProofsBytes).rest
          (readCount w.rangeShardProofsBytes).val).val extZero = vr := by
      unfold rangeRun bchOf rangeLo rangeHi
      rw [hmpreEq, hpRng, hpSys, hbfs, hlo, hhi, hprfsEq, hvr]
    have hpin : (readSystem w.rangeVkBytes).val.params.pinning < 2 := readSystem_pinning_lt hsys
    have hwf32 : ShardProofListWf (2 ^ 32) (leafNodeOf w).proofs := by
      refine ⟨?_, fun q hq => readShardProofVecN_wf _ _ hprfs q hq⟩
      dsimp only [leafNodeOf]
      rw [readShardProofVecN_len _ _ hprfs]
      exact WireBridge.readCount_lt w.rangeShardProofsBytes
    have hleBound : 2 ^ 32 ≤ countBound := by unfold countBound; omega
    have hwf : ShardProofListWf countBound (leafNodeOf w).proofs :=
      shardProofListWf_mono hleBound hwf32
    have hleaf : LeafOk ap.ixvmVkDigest (leafNodeOf w) :=
      { key := hkey
        sys := (CompressWrapSpec.readSystem_ok_zero_or_one w.rangeVkBytes).resolve_left hsys
        stmt := (aggrParseRange_ok_bit' w.outputBytes).resolve_left hstmt
        addr := aggrCheckPreamble_addr' hpre
        pre := readPreambleLax_of_aggrCheckPreamble hpin hpre
        bch := (batchChallenges_ok_bit' _ _ _ _).resolve_left hbch
        le := rangeLo_le_rangeHi' hstmt hle
        run := (rangeRun_ok_bit' _ _ _ _ _ _).resolve_left (by dsimp only [leafNodeOf]; rw [hrunEq]; simpa using c10)
        residual := by dsimp only [leafNodeOf]; rw [hrunEq, hpRng]; exact h
        wf := hwf }
    exact ⟨hleaf, hout, hwf32⟩

/-- **Shape 11 → `JoinOk`**: any accepted `verifyShapeRangeJoin 1` step whose two recursive child
digests match `stmtDigest lb` and `stmtDigest rb` satisfies `JoinOk` of `Refine.Range.range_assembly`
and binds its output bytes to `od`. -/
theorem joinOk_of_verifyShapeRangeJoin {ap : AllowedParams} {ad od : Digest32Words}
    {w : AggrStepWitness} {lb rb : ByteList}
    (h : verifyShapeRangeJoin 1 ap ad od w = 1)
    (hl : stmtDigest lb = (verifyChildDigestWithFloor 1 1 ap ad w.child0).digest)
    (hr : stmtDigest rb = (verifyChildDigestWithFloor 1 1 ap ad w.child1).digest) :
    JoinOk (joinNodeOf w) lb rb ∧ stmtDigest (joinNodeOf w).outBytes = od := by
  unfold verifyShapeRangeJoin at h
  generalize hcL : verifyChildDigestWithFloor 1 1 ap ad w.child0 = cL at h hl
  obtain ⟨-, h⟩ := ite_zero_one' h
  generalize hcR : verifyChildDigestWithFloor 1 1 ap ad w.child1 = cR at h hr
  obtain ⟨-, h⟩ := ite_zero_one' h
  obtain ⟨c3, h⟩ := ite_zero_one' h
  obtain ⟨c4, h⟩ := ite_zero_one' h
  obtain ⟨c5, h⟩ := ite_zero_one' h
  generalize hpL : aggrParseRange w.child0Preimage = pL at h
  generalize hpR : aggrParseRange w.child1Preimage = pR at h
  generalize hpO : aggrParseRange w.outputBytes = pO at h
  obtain ⟨c6, h⟩ := ite_zero_one' h
  obtain ⟨c7, h⟩ := ite_zero_one' h
  obtain ⟨c8, h⟩ := ite_zero_one' h
  obtain ⟨c9, h⟩ := ite_zero_one' h
  obtain ⟨c10, h⟩ := ite_zero_one' h
  obtain ⟨c11, h⟩ := ite_zero_one' h
  have hmul : pL.ok * pR.ok * pO.ok ≠ 0 := by simpa using c6
  have hL0 : pL.ok ≠ 0 := fun hz => hmul (by simp [hz])
  have hR0 : pR.ok ≠ 0 := fun hz => hmul (by simp [hz])
  have hO0 : pO.ok ≠ 0 := fun hz => hmul (by simp [hz])
  have hllink : stmtDigest w.child0Preimage = stmtDigest lb := by
    unfold checkPreimageDigest at c3
    exact (digest32WordsEq_ne' (by simpa [stmtDigest] using c3)).trans hl.symm
  have hrlink : stmtDigest w.child1Preimage = stmtDigest rb := by
    unfold checkPreimageDigest at c4
    exact (digest32WordsEq_ne' (by simpa [stmtDigest] using c4)).trans hr.symm
  have hout : stmtDigest w.outputBytes = od := by
    unfold checkPreimageDigest at c5
    exact digest32WordsEq_ne' (by simpa [stmtDigest] using c5)
  have hjoin : JoinOk (joinNodeOf w) lb rb :=
    { llink := hllink
      rlink := hrlink
      lstmt := (aggrParseRange_ok_bit' w.child0Preimage).resolve_left (by rw [hpL]; exact hL0)
      rstmt := (aggrParseRange_ok_bit' w.child1Preimage).resolve_left (by rw [hpR]; exact hR0)
      ostmt := (aggrParseRange_ok_bit' w.outputBytes).resolve_left (by rw [hpO]; exact hO0)
      same := by dsimp only [joinNodeOf]; rw [hpL, hpR]; exact digestBytesEq_ne' (by simpa using c7)
      sameOut := by dsimp only [joinNodeOf]; rw [hpO, hpL]; exact digestBytesEq_ne' (by simpa using c8)
      adj := by dsimp only [joinNodeOf]; unfold rangeHi rangeLo; rw [hpL, hpR]; simpa using c9
      lo := by dsimp only [joinNodeOf]; unfold rangeLo; rw [hpO, hpL]; simpa using c10
      hi := by dsimp only [joinNodeOf]; unfold rangeHi; rw [hpO, hpR]; simpa using c11
      residual := by dsimp only [joinNodeOf]; rw [hpL, hpR, hpO]; exact h }
  exact ⟨hjoin, hout⟩

/-- **Shape 12 → `RootOk`**: any accepted `verifyShapeRangeRoot 1` step whose recursive child
digest matches `stmtDigest cb` satisfies `RootOk` of `Refine.Range.range_assembly` and produces a
`2^32`-well-formed preamble (headers, messages, pinned values). -/
theorem rootOk_of_verifyShapeRangeRoot {ap : AllowedParams} {ad od : Digest32Words}
    {w : AggrStepWitness} {cb : ByteList}
    (h : verifyShapeRangeRoot 1 ap ad od w = 1)
    (hcb : stmtDigest cb = (verifyChildDigestWithFloor 1 1 ap ad w.child0).digest) :
    RootOk ap.ixvmVkDigest ap.verifyIdx od (rootNodeOf w) cb ∧
      ShardHeaderListWf (2 ^ 32) (rootNodeOf w).preamble.headers ∧
      BatchMessageListWf (2 ^ 32) (rootNodeOf w).preamble.messages ∧
      PinnedWf (2 ^ 32) (readSystem (rootNodeOf w).keyBytes).val.params.pinning
        (rootNodeOf w).preamble.pinned := by
  unfold verifyShapeRangeRoot at h
  generalize hc0 : verifyChildDigestWithFloor 1 1 ap ad w.child0 = c0 at h hcb
  obtain ⟨-, h⟩ := ite_zero_one' h
  obtain ⟨c2, h⟩ := ite_zero_one' h
  generalize hpRng : aggrParseRange w.child0Preimage = pRng at h
  obtain ⟨c3, h⟩ := ite_zero_one' h
  obtain ⟨c4, h⟩ := ite_zero_one' h
  generalize hpSys : readSystem w.rangeVkBytes = pSys at h
  obtain ⟨c5, h⟩ := ite_zero_one' h
  generalize hpPre : aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes = pPre at h
  obtain ⟨c6, h⟩ := ite_zero_one' h
  generalize hk : shardHeaderListLen pPre.headers = k at h
  obtain ⟨c7, h⟩ := ite_zero_one' h
  obtain ⟨c8, h⟩ := ite_zero_one' h
  obtain ⟨c8b, h⟩ := ite_zero_one' h
  obtain ⟨c9, h⟩ := ite_zero_one' h
  obtain ⟨c10, h⟩ := ite_zero_one' h
  obtain ⟨c11, h⟩ := ite_zero_one' h
  obtain ⟨c12, h⟩ := ite_zero_one' h
  generalize hrw : systemRomWidths pSys.val.circuits = romWidths at h
  generalize hcw : assertClosureWidthsLoop pPre.messages romWidths 0 = cw at h
  obtain ⟨c13, h⟩ := ite_zero_one' h
  obtain ⟨c13m, h⟩ := ite_zero_one' h
  obtain ⟨c13b, h⟩ := ite_zero_one' h
  generalize hbfs : batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned = bfs at h
  obtain ⟨c14, h⟩ := ite_zero_one' h
  generalize htot : messagesAcc pRng.residual pPre.messages bfs.lch bfs.fch = total at h
  obtain ⟨c15, h⟩ := ite_zero_one' h
  generalize hoc : aggrOnlyClaim (batchClaims pPre.headers) = oc at h
  obtain ⟨c16, h⟩ := ite_zero_one' h
  obtain ⟨c17, h⟩ := ite_zero_one' h
  obtain ⟨c18, h⟩ := ite_zero_one' h
  obtain ⟨c19, h⟩ := ite_zero_one' h
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not,
    decide_eq_true_eq, not_lt] at c7 c11 c13 c15
  have hmpreEq : (rootNodeOf w).preamble =
      { headers := pPre.headers, messages := pPre.messages, pinned := pPre.pinned } := by
    unfold rootNodeOf mpre'; rw [hpRng, hpSys, hpPre]
  have hbchEq : bchOf (readSystem w.rangeVkBytes).val (rootNodeOf w).preamble = bfs := by
    unfold bchOf; rw [hmpreEq, hpSys, hbfs]
  have hsys : (readSystem w.rangeVkBytes).ok ≠ 0 := by rw [hpSys]; simpa using c5
  have hpreOk : (aggrCheckPreamble (aggrParseRange w.child0Preimage).batchDigest
      (readSystem w.rangeVkBytes).val.params.pinning w.rangePreambleBytes).ok ≠ 0 := by
    rw [hpRng, hpSys, hpPre]; simpa using c6
  have hpin : (readSystem w.rangeVkBytes).val.params.pinning < 2 := readSystem_pinning_lt hsys
  have hpreWf := aggrCheckPreamble_wf hpreOk hpin
  have hlink : stmtDigest w.child0Preimage = stmtDigest cb := by
    unfold checkPreimageDigest at c2
    exact (digest32WordsEq_ne' (by simpa [stmtDigest] using c2)).trans hcb.symm
  have hdig : aggrClaimDigest oc.claim 2 = od :=
    digest32WordsEq_ne' (by omega)
  have hocEq : aggrOnlyClaim (batchClaims (rootNodeOf w).preamble.headers) = oc := by
    rw [hmpreEq, hoc]
  have hroot : RootOk ap.ixvmVkDigest ap.verifyIdx od (rootNodeOf w) cb :=
    { link := hlink
      stmt := (aggrParseRange_ok_bit' w.child0Preimage).resolve_left (by rw [hpRng]; simpa using c3)
      key := digest32WordsEq_ne' (by simpa [rootNodeOf, stmtDigest] using c4)
      sys := (CompressWrapSpec.readSystem_ok_zero_or_one w.rangeVkBytes).resolve_left hsys
      addr := aggrCheckPreamble_addr' hpreOk
      pre := readPreambleLax_of_aggrCheckPreamble hpin hpreOk
      countPos := by rw [hmpreEq, hk]; exact c7.1
      countLe := by rw [hmpreEq, hk]; exact c7.2
      lookups := (lookupsCountOk_bit' _).resolve_left (by dsimp only [rootNodeOf]; rw [hpSys]; simpa using c8)
      callPulls := (circuitCallPullsOk_bit' _).resolve_left (by dsimp only [rootNodeOf]; rw [hpSys]; simpa using c8b)
      rows := (batchRowsOk_bit' _ _ _).resolve_left (by rw [hmpreEq]; dsimp only [rootNodeOf]; rw [hpSys]; simpa using c9)
      budget := (rowBudgetOk_bit' _ _).resolve_left (by rw [hmpreEq]; dsimp only [rootNodeOf]; rw [hpSys]; simpa using c10)
      lo := by dsimp only [rootNodeOf]; unfold rangeLo; rw [hpRng]; exact c11.1
      hi := by rw [hmpreEq]; dsimp only [rootNodeOf]; unfold rangeHi; rw [hpRng, hk]; exact c11.2
      pairs := (assertClosurePairs_bit' _ _ _ _).resolve_left (by rw [hmpreEq]; simpa using c12)
      widths := (assertClosureWidthsLoop_bit' _ _ _).resolve_left (by rw [hmpreEq]; dsimp only [rootNodeOf]; rw [hpSys, hrw]; exact c13.1)
      widthsLe := by rw [hmpreEq]; dsimp only [rootNodeOf]; rw [hpSys, hrw, hk]; exact c13.2
      no_forbidden_memseg := (CompressWrapSpec.assertNoForbiddenMemseg_zero_or_one _).resolve_left (by dsimp only [rootNodeOf]; rw [hpSys]; simpa using c13m)
      unsegRom := (assertUnsegmentedRomShardsOk_bit' _ _).resolve_left (by rw [hmpreEq]; dsimp only [rootNodeOf]; rw [hpSys]; simpa using c13b)
      bch := (batchChallenges_ok_bit' _ _ _ _).resolve_left (by change (bchOf (readSystem w.rangeVkBytes).val (rootNodeOf w).preamble).ok ≠ 0; rw [hbchEq]; simpa using c14)
      balanceOk := (messagesAcc_ok_bit' _ _ _ _).resolve_left (by
        change (messagesAcc (aggrParseRange w.child0Preimage).residual (rootNodeOf w).preamble.messages
          (bchOf (readSystem w.rangeVkBytes).val (rootNodeOf w).preamble).lch
          (bchOf (readSystem w.rangeVkBytes).val (rootNodeOf w).preamble).fch).ok ≠ 0
        rw [hbchEq, hmpreEq, hpRng, htot]; exact c15.1)
      balance := (extIsZero_bit' _).resolve_left (by
        change extIsZero (messagesAcc (aggrParseRange w.child0Preimage).residual (rootNodeOf w).preamble.messages
          (bchOf (readSystem w.rangeVkBytes).val (rootNodeOf w).preamble).lch
          (bchOf (readSystem w.rangeVkBytes).val (rootNodeOf w).preamble).fch).lastAcc ≠ 0
        rw [hbchEq, hmpreEq, hpRng, htot]; exact c15.2)
      oneClaim := (aggrOnlyClaim_ok_bit' _).resolve_left (by rw [hocEq]; simpa using c16)
      claimLen := by rw [hocEq]; simpa using c17
      claimChannel := by rw [hocEq]; simpa using c18
      claimEntry := by rw [hocEq]; simpa using c19
      claimDigest := by rw [hocEq]; exact hdig }
  exact ⟨hroot, hpreWf.1, hpreWf.2.1, hpreWf.2.2⟩

/-! ## Composing a shape 10–12 tree into `range_assembly` with `BatchProofWf` discharged -/

/-- A witness tree of shapes `10` (range leaves) and `11` (range joins). -/
inductive AggrRangeSubtree where
  | leaf (w : AggrStepWitness)
  | join (w : AggrStepWitness) (l r : AggrRangeSubtree)

/-- Project a shape 10–11 witness tree into `Refine.Range.RangeTree`. -/
def AggrRangeSubtree.toRangeTree : AggrRangeSubtree → RangeTree
  | .leaf w => .leaf (leafNodeOf w)
  | .join w l r => .join (joinNodeOf w) l.toRangeTree r.toRangeTree

/-- Every node of a shape 10–11 witness tree is accepted by `verifyShapeRangeLeaf`/`verifyShapeRangeJoin`,
with each recursive child digest matching its subtree's output digest. -/
def AggrRangeSubtree.Accepted (ap : AllowedParams) (ad : Digest32Words) :
    Digest32Words → AggrRangeSubtree → Prop
  | od, .leaf w => verifyShapeRangeLeaf 1 ap od w = 1
  | od, .join w l r =>
      verifyShapeRangeJoin 1 ap ad od w = 1 ∧
      l.Accepted ap ad (verifyChildDigestWithFloor 1 1 ap ad w.child0).digest ∧
      r.Accepted ap ad (verifyChildDigestWithFloor 1 1 ap ad w.child1).digest

theorem aggrRangeSubtree_toRangeTree_accepted {ap : AllowedParams} {ad : Digest32Words} :
    ∀ {od : Digest32Words} (T : AggrRangeSubtree), T.Accepted ap ad od →
      T.toRangeTree.Accepted ap.ixvmVkDigest ∧
      stmtDigest T.toRangeTree.outBytes = od ∧
      ∀ q ∈ proofsL T.toRangeTree.proofs, ShardProofWf (2 ^ 32) q
  | od, .leaf w, h => by
    obtain ⟨hl, hout, hwf⟩ := leafOk_of_verifyShapeRangeLeaf h
    exact ⟨hl, hout, hwf.2⟩
  | od, .join w l r, ⟨hj, hl, hr⟩ => by
    obtain ⟨hlA, hlOut, hlWf⟩ := aggrRangeSubtree_toRangeTree_accepted l hl
    obtain ⟨hrA, hrOut, hrWf⟩ := aggrRangeSubtree_toRangeTree_accepted r hr
    obtain ⟨hjOk, hjOut⟩ := joinOk_of_verifyShapeRangeJoin hj hlOut hrOut
    refine ⟨⟨hjOk, hlA, hrA⟩, hjOut, fun q hq => ?_⟩
    simp only [AggrRangeSubtree.toRangeTree, RangeTree.proofs, proofsL_app', List.mem_append] at hq
    rcases hq with hq | hq
    · exact hlWf q hq
    · exact hrWf q hq

private theorem verifyBatchWithFloor_len_eq {S : SysKey} {B : BatchProof}
    (h : (verifyBatchWithFloor 1 S B).ok = 1) :
    shardProofListLen B.proofs = shardHeaderListLen B.headers := by
  by_contra hne
  unfold verifyBatchWithFloor at h
  dsimp +zetaHave only at h
  by_cases hc1 : ((shardHeaderListLen B.headers == 0) || decide (shardHeaderListLen B.headers > 65536)) = true
  · simp only [hc1, ↓reduceIte] at h; cases h
  · have hb : (shardProofListLen B.proofs != shardHeaderListLen B.headers) = true :=
      bne_iff_ne.mpr hne
    simp only [hc1, hb, Bool.false_eq_true, ↓reduceIte] at h
    cases h

/-- **Shapes 10–12 end-to-end range assembly (`aggrRangeTree_assembly`):**
Given an accepted shape-12 root `wR` over an accepted shape 10–11 subtree `T`, either the nodes
hash a concrete BLAKE3 collision, or:
1. `verifyBatchWithFloor 1` accepts the assembled batch with its headers' claims,
2. the assembled batch is well formed at `2^32`, and
3. the decode/verify core `verifyBatchBytesCore 1` accepts the root's key bytes, the canonical
   claims encoding, and the canonical batch encoding. -/
theorem aggrRangeTree_assembly {ap : AllowedParams} {ad od : Digest32Words}
    {wR : AggrStepWitness} {T : AggrRangeSubtree}
    (hR : verifyShapeRangeRoot 1 ap ad od wR = 1)
    (hT : T.Accepted ap ad (verifyChildDigestWithFloor 1 1 ap ad wR.child0).digest) :
    let R := rootNodeOf wR
    let RT := T.toRangeTree
    Collision (R.hashed ++ RT.hashed) ∨
      (verifyBatchWithFloor 1 (readSystem R.keyBytes).val (RangeAssembled R RT) =
          { ok := 1, claims := batchClaims R.preamble.headers } ∧
        BatchProofWf (2 ^ 32) (readSystem R.keyBytes).val.params.pinning (RangeAssembled R RT) ∧
        verifyBatchBytesCore 1 R.keyBytes (encodeClaims (batchClaims R.preamble.headers))
          (encodeBatchProof (readSystem R.keyBytes).val.params.pinning
            (RangeAssembled R RT)) = 1) := by
  dsimp only
  obtain ⟨hTA, hTOut, hTWf⟩ := aggrRangeSubtree_toRangeTree_accepted T hT
  obtain ⟨hROk, wH, wM, wP⟩ := rootOk_of_verifyShapeRangeRoot hR hTOut
  rcases range_assembly hTA hROk with hcol | ⟨hvb, hcoreOf⟩
  · exact Or.inl hcol
  · have hlen : shardProofListLen T.toRangeTree.proofs =
        shardHeaderListLen (rootNodeOf wR).preamble.headers :=
      verifyBatchWithFloor_len_eq (by rw [hvb])
    have wProofs : ShardProofListWf (2 ^ 32) T.toRangeTree.proofs := by
      refine ⟨?_, hTWf⟩
      have hle := hROk.countLe
      have h2 : (proofsL T.toRangeTree.proofs).length =
          shardHeaderListLen (rootNodeOf wR).preamble.headers :=
        (ProofDes.shardProofListLen_eq _).symm.trans hlen
      omega
    have wf : BatchProofWf (2 ^ 32) (readSystem (rootNodeOf wR).keyBytes).val.params.pinning
        (RangeAssembled (rootNodeOf wR) T.toRangeTree) := ⟨wH, wM, wProofs, wP⟩
    exact Or.inr ⟨hvb, wf, hcoreOf (2 ^ 32) (le_refl _) wf⟩

end Refine.Range

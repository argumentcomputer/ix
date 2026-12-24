import IxCCAiur.Compression.Refine.Range.Preamble
import IxCCAiur.Compression.Refine.ProofDes.Wf
import IxCCAiur.Compression.Refine.Rep.Wire
import IxCCAiur.Compression.CompressWrapCoreSpec

/-! # What a parsed preamble is (`Refine.Range.PreambleWf`)

`readPreambleLax pinning bytes = some pre` makes the preamble's parts well formed in the sense of
`Refine.ProofDes` at the deployed count bound `2^56`: every list is shorter than `2^56` (its count
was read by `readCountLax`, which accepts only words whose top byte is zero), every byte is below
`256`, every word has byte entries, every claim and message word and every multiplicity is below
the Goldilocks order, every extension element has canonical coordinates, and every header has a
Merkle cap of one digest. These are the hypotheses the batch-level callees take
(`ShardHeaderListWf`, `BatchMessageListWf`, `PinnedWf`). -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire
open Refine.ProofDes (headersL messagesL roundL extssL extsL countBound U8ListWf U64ListWf
  U64ListListWf AllLtP ExtListWf ExtListListWf OpenedRoundWf CapWf ShardHeaderWf
  ShardHeaderListWf BatchMessageWf BatchMessageListWf PinnedWf)

/-! ## Primitive readers -/

theorem readU64LE_ok {s : ByteList} (h : (readU64LE s).ok ≠ 0) : (readU64LE s).ok = 1 :=
  (CompressWrapSpec.readU64LE_ok_zero_or_one s).resolve_left h

theorem readU64LE_u64Ok {s : ByteList} (h : (readU64LE s).ok ≠ 0) : U64Ok (readU64LE s).val :=
  (CompressWrapSpec.readU64LE_sound s (readU64LE_ok h)).1

theorem glLtPBytes_bit (x : U64Bytes) : glLtPBytes x = 0 ∨ glLtPBytes x = 1 := by
  simp only [glLtPBytes]
  split
  · split <;> simp
  · simp

theorem glLtPBytes_one {x : U64Bytes} (h : glLtPBytes x ≠ 0) : glLtPBytes x = 1 :=
  (glLtPBytes_bit x).resolve_left h

theorem readU8_ok {s : ByteList} (h : (readU8 s).ok ≠ 0) : (readU8 s).ok = 1 := by
  rw [readU8_eq_readLeNatAux] at h ⊢
  exact (CompressWrapSpec.readLeNatAux_ok_zero_or_one 1 s 1 0).resolve_left h

theorem readU8_lt {s : ByteList} (h : (readU8 s).ok ≠ 0) : (readU8 s).val < 256 :=
  (CompressWrapSpec.readU8_sound s (readU8_ok h)).1

theorem readDigest_ok {s : ByteList} (h : (readDigest s).ok ≠ 0) : (readDigest s).ok = 1 :=
  (CompressWrapSpec.readDigest_ok_zero_or_one s).resolve_left h

theorem readDigest_digestOk {s : ByteList} (h : (readDigest s).ok ≠ 0) :
    DigestOk (readDigest s).val :=
  (CompressWrapSpec.readDigest_sound s (readDigest_ok h)).1

theorem readExtGl_ok {s : ByteList} (h : (readExtGl s).ok ≠ 0) : (readExtGl s).ok = 1 := by
  revert h
  simp only [readExtGl]
  split <;> simp

theorem readExtGl_extOk {s : ByteList} (h : (readExtGl s).ok ≠ 0) : ExtOk (readExtGl s).val := by
  obtain ⟨_, _, _, _, _, _, h0, h1, h2⟩ := CompressWrapSpec.readExtGl_sound s (readExtGl_ok h)
  have hp : glPrime = p := Refine.Wire.glPrime_eq
  rw [hp] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **The lax count reader** returns a count below `2^56`. -/
theorem readCountLax_lt {s : ByteList} (h : (readCountLax s).ok ≠ 0) :
    (readCountLax s).val < countBound := by
  revert h
  unfold readCountLax
  dsimp only
  split
  · simp
  · rename_i h0
    split
    · rename_i h7
      intro _
      have hu := readU64LE_u64Ok (s := s) (by simpa using h0)
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, -⟩ := hu
      have e7 : (readU64LE s).val.b7 = 0 := by simpa using h7
      simp only [WireBridge.u64Val, e7, countBound]
      omega
    · simp

/-! ## Counted loops -/

theorem readU8VecN_wf : ∀ (n : Nat) (s : ByteList), (readU8VecN s n).ok ≠ 0 →
    (readU8VecN s n).val.toL.length = n ∧ ∀ b ∈ (readU8VecN s n).val.toL, b < 256
  | 0, s, _ => by simp [readU8VecN, NatList.toL]
  | n + 1, s, h => by
    simp only [readU8VecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readU8VecN_wf n _ h
      refine ⟨by simp [NatList.toL, hl], ?_⟩
      intro b hm
      simp only [NatList.toL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readU8_lt (by simpa using hc)
      · exact hb b hm

theorem readCanonicalU64VecN_wf : ∀ (n : Nat) (s : ByteList), (readCanonicalU64VecN s n).ok ≠ 0 →
    (readCanonicalU64VecN s n).val.toL.length = n ∧
      ∀ x ∈ (readCanonicalU64VecN s n).val.toL, U64Ok x ∧ glLtPBytes x = 1
  | 0, s, _ => by simp [readCanonicalU64VecN, U64List.toL]
  | n + 1, s, h => by
    simp only [readCanonicalU64VecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readCanonicalU64VecN_wf n _ h
      refine ⟨by simp [U64List.toL, hl], ?_⟩
      intro x hm
      simp only [U64List.toL, List.mem_cons] at hm
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
      rcases hm with rfl | hm
      · exact ⟨readU64LE_u64Ok hc.1, glLtPBytes_one hc.2⟩
      · exact hb x hm

private theorem readExtVecN_succ (s : ByteList) (n : Nat) :
    readExtVecN s (n + 1) =
      let r := readExtGl s
      if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
      else
        let t := readExtVecN r.rest n
        { ok := t.ok, val := .cons r.val t.val, rest := t.rest } := rfl

theorem readExtVecN_wf (n : Nat) (s : ByteList) (h : (readExtVecN s n).ok ≠ 0) :
    (extsL (readExtVecN s n).val).length = n ∧ ∀ e ∈ extsL (readExtVecN s n).val, ExtOk e := by
  induction n generalizing s with
  | zero => simp [readExtVecN, extsL]
  | succ n ih =>
    rw [readExtVecN_succ] at h ⊢
    generalize hr : readExtGl s = r at h ⊢
    dsimp only at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := ih r.rest h
      refine ⟨by simp [extsL, hl], ?_⟩
      intro e hm
      simp only [extsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · rw [← hr]; exact readExtGl_extOk (by simpa [hr] using hc)
      · exact hb e hm

/-! ## The lax header, message and pinned readers -/

theorem readU8VecLax_wf {s : ByteList} (h : (readU8VecLax s).ok ≠ 0) :
    U8ListWf countBound (readU8VecLax s).val := by
  revert h
  unfold readU8VecLax
  dsimp only
  split
  · simp
  · rename_i hc
    intro h
    have hn := readCountLax_lt (s := s) (by simpa using hc)
    obtain ⟨hl, hb⟩ := readU8VecN_wf _ _ h
    exact ⟨by rw [hl]; exact hn, hb⟩

theorem readMerkleCapLax_wf {s : ByteList} (h : (readMerkleCapLax s).ok ≠ 0) :
    CapWf (readMerkleCapLax s).val := by
  revert h
  unfold readMerkleCapLax
  dsimp only
  split
  · simp
  · split
    · simp
    · rename_i hd
      intro _
      exact ⟨_, rfl, readDigest_digestOk (by simpa using hd)⟩

theorem readClaimsNLax_wf : ∀ (n : Nat) (s : ByteList), (readClaimsNLax s n).ok ≠ 0 →
    (readClaimsNLax s n).val.toL.length = n ∧
      ∀ c ∈ (readClaimsNLax s n).val.toL, U64ListWf countBound c ∧ AllLtP c
  | 0, s, _ => by simp [readClaimsNLax, U64ListList.toL]
  | n + 1, s, h => by
    simp only [readClaimsNLax] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      split at h
      · exact absurd rfl h
      · rename_i hv
        simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨hl, hb⟩ := readClaimsNLax_wf n _ h
        refine ⟨by simp [U64ListList.toL, hl], ?_⟩
        intro c hm
        simp only [U64ListList.toL, List.mem_cons] at hm
        rcases hm with rfl | hm
        · have hcnt := readCountLax_lt (s := s) (by simpa using hc)
          obtain ⟨hl', hw⟩ := readCanonicalU64VecN_wf _ _ (by simpa using hv)
          exact ⟨⟨by rw [hl']; exact hcnt, fun x hx => (hw x hx).1⟩, fun x hx => (hw x hx).2⟩
        · exact hb c hm

theorem readClaimsLax_wf {s : ByteList} (h : (readClaimsLax s).ok ≠ 0) :
    U64ListListWf countBound (readClaimsLax s).val ∧
      ∀ xs ∈ (readClaimsLax s).val.toL, AllLtP xs := by
  revert h
  unfold readClaimsLax
  dsimp only
  split
  · simp
  · rename_i hc
    intro h
    have hn := readCountLax_lt (s := s) (by simpa using hc)
    obtain ⟨hl, hb⟩ := readClaimsNLax_wf _ _ h
    exact ⟨⟨by rw [hl]; exact hn, fun c hc => (hb c hc).1⟩, fun c hc => (hb c hc).2⟩

theorem shardHeaderWf_mk {a : NatList} {st : DigestBytesList} {l : NatList} {c : U64ListList}
    (ha : U8ListWf countBound a) (hs : CapWf st) (hl : U8ListWf countBound l)
    (hc : U64ListListWf countBound c) (hp : ∀ xs ∈ c.toL, AllLtP xs) :
    ShardHeaderWf countBound { active := a, stage1 := st, logDegrees := l, claims := c } :=
  ⟨ha, hs, hl, hc, hp⟩

theorem readShardHeaderLax_wf {s : ByteList} (h : (readShardHeaderLax s).ok ≠ 0) :
    ShardHeaderWf countBound (readShardHeaderLax s).val := by
  have e0 : (readU8VecLax s).ok ≠ 0 := fun e => h (by
    simp only [readShardHeaderLax, e, beq_self_eq_true, ↓reduceIte])
  have b0 : ((readU8VecLax s).ok == 0) = false := by simpa using e0
  have e1 : (readMerkleCapLax (readU8VecLax s).rest).ok ≠ 0 := fun e => h (by
    simp only [readShardHeaderLax, b0, e, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])
  have b1 : ((readMerkleCapLax (readU8VecLax s).rest).ok == 0) = false := by simpa using e1
  have e2 : (readU8VecLax (readMerkleCapLax (readU8VecLax s).rest).rest).ok ≠ 0 := fun e => h (by
    simp only [readShardHeaderLax, b0, b1, e, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])
  have b2 : ((readU8VecLax (readMerkleCapLax (readU8VecLax s).rest).rest).ok == 0) = false := by
    simpa using e2
  have e3 : (readClaimsLax (readU8VecLax (readMerkleCapLax (readU8VecLax s).rest).rest).rest).ok ≠
      0 := fun e => h (by
    simp only [readShardHeaderLax, b0, b1, b2, e, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte])
  have b3 : ((readClaimsLax (readU8VecLax (readMerkleCapLax (readU8VecLax s).rest).rest).rest).ok
      == 0) = false := by simpa using e3
  have ev : (readShardHeaderLax s).val =
      { active := (readU8VecLax s).val, stage1 := (readMerkleCapLax (readU8VecLax s).rest).val,
        logDegrees := (readU8VecLax (readMerkleCapLax (readU8VecLax s).rest).rest).val,
        claims := (readClaimsLax (readU8VecLax (readMerkleCapLax
          (readU8VecLax s).rest).rest).rest).val } := by
    simp only [readShardHeaderLax, b0, b1, b2, b3, Bool.false_eq_true, ↓reduceIte]
  rw [ev]
  have w3 := readClaimsLax_wf e3
  exact shardHeaderWf_mk (readU8VecLax_wf e0) (readMerkleCapLax_wf e1) (readU8VecLax_wf e2) w3.1
    w3.2

theorem readShardHeaderVecNLax_wf : ∀ (n : Nat) (s : ByteList),
    (readShardHeaderVecNLax s n).ok ≠ 0 →
    (headersL (readShardHeaderVecNLax s n).val).length = n ∧
      ∀ hd ∈ headersL (readShardHeaderVecNLax s n).val, ShardHeaderWf countBound hd
  | 0, s, _ => by simp [readShardHeaderVecNLax, headersL]
  | n + 1, s, h => by
    simp only [readShardHeaderVecNLax] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readShardHeaderVecNLax_wf n _ h
      refine ⟨by simp [headersL, hl], ?_⟩
      intro hd hm
      simp only [headersL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readShardHeaderLax_wf (by simpa using hc)
      · exact hb hd hm

theorem readBatchMessageLax_wf {s : ByteList} (h : (readBatchMessageLax s).ok ≠ 0) :
    BatchMessageWf countBound (readBatchMessageLax s).val := by
  revert h
  unfold readBatchMessageLax
  dsimp only
  split
  · simp
  rename_i h0
  split
  · simp
  rename_i h1
  split
  · simp
  rename_i h2
  intro _
  have hn := readCountLax_lt (s := s) (by simpa using h0)
  obtain ⟨hl, hw⟩ := readCanonicalU64VecN_wf _ _ (by simpa using h1)
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h2
  exact ⟨⟨by rw [hl]; exact hn, fun x hx => (hw x hx).1⟩, fun x hx => (hw x hx).2,
    readU64LE_u64Ok h2.1, glLtPBytes_one h2.2⟩

theorem readBatchMessageVecNLax_wf : ∀ (n : Nat) (s : ByteList),
    (readBatchMessageVecNLax s n).ok ≠ 0 →
    (messagesL (readBatchMessageVecNLax s n).val).length = n ∧
      ∀ m ∈ messagesL (readBatchMessageVecNLax s n).val, BatchMessageWf countBound m
  | 0, s, _ => by simp [readBatchMessageVecNLax, messagesL]
  | n + 1, s, h => by
    simp only [readBatchMessageVecNLax] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readBatchMessageVecNLax_wf n _ h
      refine ⟨by simp [messagesL, hl], ?_⟩
      intro m hm
      simp only [messagesL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readBatchMessageLax_wf (by simpa using hc)
      · exact hb m hm

theorem readExtVecLax_wf {s : ByteList} (h : (readExtVecLax s).ok ≠ 0) :
    ExtListWf countBound (readExtVecLax s).val := by
  revert h
  unfold readExtVecLax
  dsimp only
  split
  · simp
  · rename_i hc
    intro h
    have hn := readCountLax_lt (s := s) (by simpa using hc)
    obtain ⟨hl, hb⟩ := readExtVecN_wf _ _ h
    exact ⟨by rw [hl]; exact hn, hb⟩

theorem readExtVecVecNLax_wf : ∀ (n : Nat) (s : ByteList), (readExtVecVecNLax s n).ok ≠ 0 →
    (extssL (readExtVecVecNLax s n).val).length = n ∧
      ∀ es ∈ extssL (readExtVecVecNLax s n).val, ExtListWf countBound es
  | 0, s, _ => by simp [readExtVecVecNLax, extssL]
  | n + 1, s, h => by
    simp only [readExtVecVecNLax] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readExtVecVecNLax_wf n _ h
      refine ⟨by simp [extssL, hl], ?_⟩
      intro es hm
      simp only [extssL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readExtVecLax_wf (by simpa using hc)
      · exact hb es hm

theorem readOpenedRoundNLax_wf : ∀ (n : Nat) (s : ByteList), (readOpenedRoundNLax s n).ok ≠ 0 →
    (roundL (readOpenedRoundNLax s n).val).length = n ∧
      ∀ ess ∈ roundL (readOpenedRoundNLax s n).val, ExtListListWf countBound ess
  | 0, s, _ => by simp [readOpenedRoundNLax, roundL]
  | n + 1, s, h => by
    simp only [readOpenedRoundNLax] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      split at h
      · exact absurd rfl h
      · rename_i hv
        simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨hl, hb⟩ := readOpenedRoundNLax_wf n _ h
        refine ⟨by simp [roundL, hl], ?_⟩
        intro ess hm
        simp only [roundL, List.mem_cons] at hm
        rcases hm with rfl | hm
        · have hcnt := readCountLax_lt (s := s) (by simpa using hc)
          obtain ⟨hl', hw⟩ := readExtVecVecNLax_wf _ _ (by simpa using hv)
          exact ⟨by rw [hl']; exact hcnt, hw⟩
        · exact hb ess hm

theorem readPinnedLax_wf {pinning : Nat} {s : ByteList} (h : (readPinnedLax pinning s).ok ≠ 0) :
    PinnedWf countBound pinning (readPinnedLax pinning s).val := by
  revert h
  unfold readPinnedLax
  split
  · rename_i h0
    intro _
    exact .inl ⟨by simpa using h0, rfl⟩
  · rename_i h0
    split
    · rename_i h1
      dsimp only
      split
      · simp
      · rename_i hc
        intro h
        have hn := readCountLax_lt (s := s) (by simpa using hc)
        obtain ⟨hl, hb⟩ := readOpenedRoundNLax_wf _ _ h
        exact .inr ⟨by simpa using h1, by rw [hl]; exact hn, hb⟩
    · simp

/-! ## The preamble -/

/-- **A parsed preamble is well formed**: its headers, messages and pinned values satisfy the
well-formedness of `Refine.ProofDes` at the deployed count bound `2^56`. -/
theorem readPreambleLax_wf {pinning : Nat} {s : ByteList} {pre : Preamble}
    (h : readPreambleLax pinning s = some pre) :
    ShardHeaderListWf countBound pre.headers ∧ BatchMessageListWf countBound pre.messages ∧
      PinnedWf countBound pinning pre.pinned := by
  revert h
  unfold readPreambleLax
  dsimp only
  split
  · simp
  rename_i hnh
  split
  · simp
  rename_i hh
  split
  · simp
  rename_i hnm
  split
  · simp
  rename_i hm
  split
  · simp
  rename_i hp
  split
  · simp
  · intro e
    cases e
    have cnh := readCountLax_lt (s := s) (by simpa using hnh)
    obtain ⟨lh, wh⟩ := readShardHeaderVecNLax_wf _ _ (by simpa using hh)
    have cnm := readCountLax_lt (by simpa using hnm)
    obtain ⟨lm, wm⟩ := readBatchMessageVecNLax_wf _ _ (by simpa using hm)
    exact ⟨⟨by rw [lh]; exact cnh, wh⟩, ⟨by rw [lm]; exact cnm, wm⟩,
      readPinnedLax_wf (by simpa using hp)⟩

end Refine.Range

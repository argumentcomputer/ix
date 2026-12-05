import IxCCAiur.Compression.Refine.Range.PreambleWf
import IxCCAiur.Compression.WireBridge.Transcript
import IxCCAiur.Compression.AggregatePure

/-! # What the strict readers parse (`Refine.Range.StrictWf`)

The strict readers of `StarkWire` (`readCount` accepts only counts whose high word is zero, so
every count is below `2^32`) return well-formed values in the sense of `Refine.ProofDes` at the
bound `L = 2^32`: every list is shorter than `2^32`, every byte is below `256`, every word has
byte entries, every extension element has canonical coordinates, every Merkle cap is one digest,
every claim and message word and every multiplicity is below the Goldilocks order, and the
pinned values are empty without pinning. The key reader accepts the pinning flag only when it
is `0` or `1`.

* `readSystem_pinning_lt`: an accepted key has `pinning < 2`;
* `aggrCheckPreamble_wf`: an accepted preamble has well-formed headers, messages and pinned values;
* `readShardProofVecN_wf`: every shard proof of an accepted list is well formed. -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire AggregatePure
open Refine.ProofDes (u64sssL digestsL capsL extsL extssL roundL openingsL stepsL headersL
  messagesL proofsL U8ListWf U64ListWf U64ListListWf U64List3Wf ExtListWf ExtListListWf
  OpenedRoundWf DigestListWf CapWf CapListWf CommitmentsWf BatchOpeningWf BatchOpeningListWf
  CommitStepWf CommitStepListWf FriProofWf PrepWf ShardProofWf AllLtP ShardHeaderWf
  ShardHeaderListWf BatchMessageWf BatchMessageListWf PinnedWf)

/-! ## Primitive facts -/

theorem readCount_lt32 (s : ByteList) : (readCount s).val < 2 ^ 32 :=
  WireBridge.readCount_lt s

theorem u64ListAllLtP_allLtP : ∀ xs : U64List, u64ListAllLtP xs ≠ 0 → AllLtP xs
  | .nil, _ => by intro x hx; simp [U64List.toL] at hx
  | .cons x rest, h => by
    simp only [u64ListAllLtP] at h
    split at h
    · rename_i hx
      have ih := u64ListAllLtP_allLtP rest h
      intro y hy
      simp only [U64List.toL, List.mem_cons] at hy
      rcases hy with rfl | hy
      · simpa using hx
      · exact ih y hy
    · exact absurd rfl h

theorem u64ListListAllLtP_allLtP : ∀ xss : U64ListList, u64ListListAllLtP xss ≠ 0 →
    ∀ xs ∈ xss.toL, AllLtP xs
  | .nil, _ => by intro x hx; simp [U64ListList.toL] at hx
  | .cons xs rest, h => by
    simp only [u64ListListAllLtP] at h
    split at h
    · rename_i hx
      have ih := u64ListListAllLtP_allLtP rest h
      intro ys hy
      simp only [U64ListList.toL, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact u64ListAllLtP_allLtP _ (by simp only [beq_iff_eq] at hx; omega)
      · exact ih ys hy
    · exact absurd rfl h

/-! ## Words and lists of words -/

theorem readU8Vec_wf {s : ByteList} (h : (readU8Vec s).ok ≠ 0) :
    U8ListWf (2 ^ 32) (readU8Vec s).val := by
  revert h
  unfold readU8Vec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readU8VecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

theorem readU64VecN_wf : ∀ (n : Nat) (s : ByteList), (readU64VecN s n).ok ≠ 0 →
    (readU64VecN s n).val.toL.length = n ∧ ∀ x ∈ (readU64VecN s n).val.toL, U64Ok x
  | 0, s, _ => by simp [readU64VecN, U64List.toL]
  | n + 1, s, h => by
    simp only [readU64VecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readU64VecN_wf n _ h
      refine ⟨by simp [U64List.toL, hl], ?_⟩
      intro x hm
      simp only [U64List.toL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readU64LE_u64Ok (by simpa using hc)
      · exact hb x hm

theorem readU64Vec_wf {s : ByteList} (h : (readU64Vec s).ok ≠ 0) :
    U64ListWf (2 ^ 32) (readU64Vec s).val := by
  revert h
  unfold readU64Vec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readU64VecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

theorem readU64VecVecN_wf : ∀ (n : Nat) (s : ByteList), (readU64VecVecN s n).ok ≠ 0 →
    (readU64VecVecN s n).val.toL.length = n ∧
      ∀ xs ∈ (readU64VecVecN s n).val.toL, U64ListWf (2 ^ 32) xs
  | 0, s, _ => by simp [readU64VecVecN, U64ListList.toL]
  | n + 1, s, h => by
    simp only [readU64VecVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readU64VecVecN_wf n _ h
      refine ⟨by simp [U64ListList.toL, hl], ?_⟩
      intro xs hm
      simp only [U64ListList.toL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readU64Vec_wf (by simpa using hc)
      · exact hb xs hm

theorem readU64VecVec_wf {s : ByteList} (h : (readU64VecVec s).ok ≠ 0) :
    U64ListListWf (2 ^ 32) (readU64VecVec s).val := by
  revert h
  unfold readU64VecVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readU64VecVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

theorem readU64VecVecVecN_wf : ∀ (n : Nat) (s : ByteList), (readU64VecVecVecN s n).ok ≠ 0 →
    (u64sssL (readU64VecVecVecN s n).val).length = n ∧
      ∀ xss ∈ u64sssL (readU64VecVecVecN s n).val, U64ListListWf (2 ^ 32) xss
  | 0, s, _ => by simp [readU64VecVecVecN, u64sssL]
  | n + 1, s, h => by
    simp only [readU64VecVecVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readU64VecVecVecN_wf n _ h
      refine ⟨by simp [u64sssL, hl], ?_⟩
      intro xss hm
      simp only [u64sssL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readU64VecVec_wf (by simpa using hc)
      · exact hb xss hm

theorem readU64VecVecVec_wf {s : ByteList} (h : (readU64VecVecVec s).ok ≠ 0) :
    U64List3Wf (2 ^ 32) (readU64VecVecVec s).val := by
  revert h
  unfold readU64VecVecVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readU64VecVecVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

/-! ## Extension elements and opened rounds -/

theorem readExtVec_wf {s : ByteList} (h : (readExtVec s).ok ≠ 0) :
    ExtListWf (2 ^ 32) (readExtVec s).val := by
  revert h
  unfold readExtVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readExtVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

theorem readExtVecVecN_wf : ∀ (n : Nat) (s : ByteList), (readExtVecVecN s n).ok ≠ 0 →
    (extssL (readExtVecVecN s n).val).length = n ∧
      ∀ es ∈ extssL (readExtVecVecN s n).val, ExtListWf (2 ^ 32) es
  | 0, s, _ => by simp [readExtVecVecN, extssL]
  | n + 1, s, h => by
    simp only [readExtVecVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readExtVecVecN_wf n _ h
      refine ⟨by simp [extssL, hl], ?_⟩
      intro es hm
      simp only [extssL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readExtVec_wf (by simpa using hc)
      · exact hb es hm

theorem readExtVecVec_wf {s : ByteList} (h : (readExtVecVec s).ok ≠ 0) :
    ExtListListWf (2 ^ 32) (readExtVecVec s).val := by
  revert h
  unfold readExtVecVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readExtVecVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

theorem readOpenedRoundN_wf : ∀ (n : Nat) (s : ByteList), (readOpenedRoundN s n).ok ≠ 0 →
    (roundL (readOpenedRoundN s n).val).length = n ∧
      ∀ ess ∈ roundL (readOpenedRoundN s n).val, ExtListListWf (2 ^ 32) ess
  | 0, s, _ => by simp [readOpenedRoundN, roundL]
  | n + 1, s, h => by
    simp only [readOpenedRoundN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readOpenedRoundN_wf n _ h
      refine ⟨by simp [roundL, hl], ?_⟩
      intro ess hm
      simp only [roundL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readExtVecVec_wf (by simpa using hc)
      · exact hb ess hm

theorem readOpenedRound_wf {s : ByteList} (h : (readOpenedRound s).ok ≠ 0) :
    OpenedRoundWf (2 ^ 32) (readOpenedRound s).val := by
  revert h
  unfold readOpenedRound
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readOpenedRoundN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

/-! ## Digests and Merkle caps -/

theorem readDigestVecN_wf : ∀ (n : Nat) (s : ByteList), (readDigestVecN s n).ok ≠ 0 →
    (digestsL (readDigestVecN s n).val).length = n ∧
      ∀ d ∈ digestsL (readDigestVecN s n).val, DigestOk d
  | 0, s, _ => by simp [readDigestVecN, digestsL]
  | n + 1, s, h => by
    simp only [readDigestVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readDigestVecN_wf n _ h
      refine ⟨by simp [digestsL, hl], ?_⟩
      intro d hm
      simp only [digestsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readDigest_digestOk (by simpa using hc)
      · exact hb d hm

theorem readDigestVec_wf {s : ByteList} (h : (readDigestVec s).ok ≠ 0) :
    DigestListWf (2 ^ 32) (readDigestVec s).val := by
  revert h
  unfold readDigestVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readDigestVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

theorem readMerkleCap_wf {s : ByteList} (h : (readMerkleCap s).ok ≠ 0) :
    CapWf (readMerkleCap s).val := by
  revert h
  unfold readMerkleCap
  dsimp only
  split
  · simp
  · split
    · simp
    · rename_i hd
      intro _
      exact ⟨_, rfl, readDigest_digestOk (by simpa using hd)⟩

theorem readMerkleCapVecN_wf : ∀ (n : Nat) (s : ByteList), (readMerkleCapVecN s n).ok ≠ 0 →
    (capsL (readMerkleCapVecN s n).val).length = n ∧
      ∀ c ∈ capsL (readMerkleCapVecN s n).val, CapWf c
  | 0, s, _ => by simp [readMerkleCapVecN, capsL]
  | n + 1, s, h => by
    simp only [readMerkleCapVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readMerkleCapVecN_wf n _ h
      refine ⟨by simp [capsL, hl], ?_⟩
      intro c hm
      simp only [capsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readMerkleCap_wf (by simpa using hc)
      · exact hb c hm

theorem readMerkleCapVec_wf {s : ByteList} (h : (readMerkleCapVec s).ok ≠ 0) :
    CapListWf (2 ^ 32) (readMerkleCapVec s).val := by
  revert h
  unfold readMerkleCapVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readMerkleCapVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

/-! ## Headers, messages and pinned values -/

theorem shardHeaderWf_mk32 {a : NatList} {st : DigestBytesList} {l : NatList} {c : U64ListList}
    (ha : U8ListWf (2 ^ 32) a) (hs : CapWf st) (hl : U8ListWf (2 ^ 32) l)
    (hc : U64ListListWf (2 ^ 32) c) (hp : ∀ xs ∈ c.toL, AllLtP xs) :
    ShardHeaderWf (2 ^ 32) { active := a, stage1 := st, logDegrees := l, claims := c } :=
  ⟨ha, hs, hl, hc, hp⟩

theorem readShardHeader_wf {s : ByteList} (h : (readShardHeader s).ok ≠ 0) :
    ShardHeaderWf (2 ^ 32) (readShardHeader s).val := by
  have w0 := @readU8Vec_wf s
  unfold readShardHeader at h ⊢
  dsimp only at h ⊢
  generalize readU8Vec s = r0 at h w0 ⊢
  split at h
  · exact absurd rfl h
  rename_i c0
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w1 := @readMerkleCap_wf r0.rest
  generalize readMerkleCap r0.rest = r1 at h w1 ⊢
  split at h
  · exact absurd rfl h
  rename_i c1
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w2 := @readU8Vec_wf r1.rest
  generalize readU8Vec r1.rest = r2 at h w2 ⊢
  split at h
  · exact absurd rfl h
  rename_i c2
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w3 := @readU64VecVec_wf r2.rest
  generalize readU64VecVec r2.rest = r3 at h w3 ⊢
  split at h
  · exact absurd rfl h
  rename_i c3
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  split at h
  · exact absurd rfl h
  rename_i c4
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  exact shardHeaderWf_mk32 (w0 (by simpa using c0)) (w1 (by simpa using c1))
    (w2 (by simpa using c2)) (w3 (by simpa using c3))
    (u64ListListAllLtP_allLtP _ (by simpa using c4))

theorem readShardHeaderVecN_wf : ∀ (n : Nat) (s : ByteList),
    (readShardHeaderVecN s n).ok ≠ 0 →
    (headersL (readShardHeaderVecN s n).val).length = n ∧
      ∀ hd ∈ headersL (readShardHeaderVecN s n).val, ShardHeaderWf (2 ^ 32) hd
  | 0, s, _ => by simp [readShardHeaderVecN, headersL]
  | n + 1, s, h => by
    simp only [readShardHeaderVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readShardHeaderVecN_wf n _ h
      refine ⟨by simp [headersL, hl], ?_⟩
      intro hd hm
      simp only [headersL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readShardHeader_wf (by simpa using hc)
      · exact hb hd hm

theorem readShardHeaderVec_wf {s : ByteList} (h : (readShardHeaderVec s).ok ≠ 0) :
    ShardHeaderListWf (2 ^ 32) (readShardHeaderVec s).val := by
  revert h
  unfold readShardHeaderVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readShardHeaderVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

theorem batchMessageWf_mk32 {a : U64List} {m : U64Bytes} (ha : U64ListWf (2 ^ 32) a)
    (hp : AllLtP a) (hm : U64Ok m) (hmp : glLtPBytes m = 1) :
    BatchMessageWf (2 ^ 32) { args := a, multiplicity := m } :=
  ⟨ha, hp, hm, hmp⟩

theorem readBatchMessage_wf {s : ByteList} (h : (readBatchMessage s).ok ≠ 0) :
    BatchMessageWf (2 ^ 32) (readBatchMessage s).val := by
  have w0 := @readU64Vec_wf s
  unfold readBatchMessage at h ⊢
  dsimp only at h ⊢
  generalize readU64Vec s = r0 at h w0 ⊢
  split at h
  · exact absurd rfl h
  rename_i c0
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w1 := @readU64LE_u64Ok r0.rest
  generalize readU64LE r0.rest = r1 at h w1 ⊢
  split at h
  · exact absurd rfl h
  rename_i c1
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at c0 c1
  exact batchMessageWf_mk32 (w0 c0.1) (u64ListAllLtP_allLtP _ c0.2) (w1 c1.1)
    (glLtPBytes_one c1.2)

theorem readBatchMessageVecN_wf : ∀ (n : Nat) (s : ByteList),
    (readBatchMessageVecN s n).ok ≠ 0 →
    (messagesL (readBatchMessageVecN s n).val).length = n ∧
      ∀ m ∈ messagesL (readBatchMessageVecN s n).val, BatchMessageWf (2 ^ 32) m
  | 0, s, _ => by simp [readBatchMessageVecN, messagesL]
  | n + 1, s, h => by
    simp only [readBatchMessageVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readBatchMessageVecN_wf n _ h
      refine ⟨by simp [messagesL, hl], ?_⟩
      intro m hm
      simp only [messagesL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readBatchMessage_wf (by simpa using hc)
      · exact hb m hm

theorem readBatchMessageVec_wf {s : ByteList} (h : (readBatchMessageVec s).ok ≠ 0) :
    BatchMessageListWf (2 ^ 32) (readBatchMessageVec s).val := by
  revert h
  unfold readBatchMessageVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readBatchMessageVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

/-- Under a pinning flag `pin < 2` the pinned values are empty (`pin = 0`) or a well-formed
opened round (`pin = 1`). -/
theorem readPinnedValues_wf {pin : Nat} {s : ByteList} (hpin : pin < 2)
    (h : (readPinnedValues pin s).ok ≠ 0) :
    PinnedWf (2 ^ 32) pin (readPinnedValues pin s).val := by
  revert h
  unfold readPinnedValues
  split
  · rename_i h1
    intro h
    exact .inr ⟨by simpa using h1, readOpenedRound_wf h⟩
  · rename_i h1
    intro _
    have : pin = 0 := by simp only [beq_iff_eq] at h1; omega
    exact .inl ⟨this, rfl⟩

/-! ## The preamble -/

/-- **An accepted preamble is well formed**: its headers, messages and pinned values satisfy
the well-formedness of `Refine.ProofDes` at the bound `2^32`. -/
theorem aggrCheckPreamble_wf {d : DigestBytes} {pin : Nat} {s : ByteList}
    (h : (aggrCheckPreamble d pin s).ok ≠ 0) (hpin : pin < 2) :
    ShardHeaderListWf (2 ^ 32) (aggrCheckPreamble d pin s).headers ∧
      BatchMessageListWf (2 ^ 32) (aggrCheckPreamble d pin s).messages ∧
      PinnedWf (2 ^ 32) pin (aggrCheckPreamble d pin s).pinned := by
  have w0 := @readShardHeaderVec_wf s
  unfold aggrCheckPreamble at h ⊢
  dsimp only at h ⊢
  split at h
  · exact absurd rfl h
  rename_i cd
  simp only [cd, Bool.false_eq_true, ↓reduceIte] at h ⊢
  generalize readShardHeaderVec s = r0 at h w0 ⊢
  split at h
  · exact absurd rfl h
  rename_i c0
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w1 := @readBatchMessageVec_wf r0.rest
  generalize readBatchMessageVec r0.rest = r1 at h w1 ⊢
  split at h
  · exact absurd rfl h
  rename_i c1
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w2 := @readPinnedValues_wf pin r1.rest hpin
  generalize readPinnedValues pin r1.rest = r2 at h w2 ⊢
  split at h
  · exact absurd rfl h
  rename_i c2
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  split at h
  · exact absurd rfl h
  simp only
  exact ⟨w0 (by simpa using c0), w1 (by simpa using c1), w2 (by simpa using c2)⟩

/-! ## The key's pinning flag -/

theorem readSysParams_pinning_eq_one {s : ByteList} (h : (readSysParams s).ok ≠ 0) :
    (readSysParams s).val.pinning = 1 := by
  unfold readSysParams at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem readSysParams_pinning_lt {s : ByteList} (h : (readSysParams s).ok ≠ 0) :
    (readSysParams s).val.pinning < 2 := by
  rw [readSysParams_pinning_eq_one h]
  decide

/-- Every accepted recursive key requires stage-1 pinning. -/
theorem readSystem_pinning_eq_one {s : ByteList} (h : (readSystem s).ok ≠ 0) :
    (readSystem s).val.params.pinning = 1 := by
  revert h
  unfold readSystem
  dsimp only
  generalize readU16LE s = rProto
  generalize readU16LE rProto.rest = rExt
  generalize readU16LE rExt.rest = rBatch
  generalize readDigest rBatch.rest = rVk
  have hp := @readSysParams_pinning_eq_one rVk.rest
  generalize readSysParams rVk.rest = rParams at hp ⊢
  generalize readU16Limb rParams.rest = rn
  generalize readSysCircuitsN rn.rest rn.val = rCircs
  generalize readOptCommit rCircs.rest = rCommit
  generalize readOptIdxN rCommit.rest (match rCommit.val with
    | .noCommit => 0
    | .someCommit _ => 1) rn.val 0 = rIdxs
  split
  · intro h; simp at h
  · rename_i hc1
    split
    · intro h; simp at h
    · split
      · intro h; simp at h
      · split
        · intro h; simp at h
        · intro _
          exact hp (by intro h0; apply hc1; simp [h0])

theorem readSystem_pinning_lt {s : ByteList} (h : (readSystem s).ok ≠ 0) :
    (readSystem s).val.params.pinning < 2 := by
  rw [readSystem_pinning_eq_one h]
  decide

/-! ## Commitments, openings and commit-phase steps -/

theorem commitmentsWf_mk {a b c : DigestBytesList} (ha : CapWf a) (hb : CapWf b) (hc : CapWf c) :
    CommitmentsWf { stage1 := a, stage2 := b, quotient := c } :=
  ⟨ha, hb, hc⟩

theorem readCommitments_wf {s : ByteList} (h : (readCommitments s).ok ≠ 0) :
    CommitmentsWf (readCommitments s).val := by
  have w0 := @readMerkleCap_wf s
  unfold readCommitments at h ⊢
  dsimp only at h ⊢
  generalize readMerkleCap s = r0 at h w0 ⊢
  split at h
  · exact absurd rfl h
  rename_i c0
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w1 := @readMerkleCap_wf r0.rest
  generalize readMerkleCap r0.rest = r1 at h w1 ⊢
  split at h
  · exact absurd rfl h
  rename_i c1
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w2 := @readMerkleCap_wf r1.rest
  generalize readMerkleCap r1.rest = r2 at h w2 ⊢
  split at h
  · exact absurd rfl h
  rename_i c2
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  exact commitmentsWf_mk (w0 (by simpa using c0)) (w1 (by simpa using c1))
    (w2 (by simpa using c2))

theorem batchOpeningWf_mk {v : U64List3} {p : DigestBytesList} (hv : U64List3Wf (2 ^ 32) v)
    (hp : DigestListWf (2 ^ 32) p) :
    BatchOpeningWf (2 ^ 32) { openedValues := v, openingProof := p } :=
  ⟨hv, hp⟩

theorem readBatchOpening_wf {s : ByteList} (h : (readBatchOpening s).ok ≠ 0) :
    BatchOpeningWf (2 ^ 32) (readBatchOpening s).val := by
  have w0 := @readU64VecVecVec_wf s
  unfold readBatchOpening at h ⊢
  dsimp only at h ⊢
  generalize readU64VecVecVec s = r0 at h w0 ⊢
  split at h
  · exact absurd rfl h
  rename_i c0
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w1 := @readDigestVec_wf r0.rest
  generalize readDigestVec r0.rest = r1 at h w1 ⊢
  split at h
  · exact absurd rfl h
  rename_i c1
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  exact batchOpeningWf_mk (w0 (by simpa using c0)) (w1 (by simpa using c1))

theorem readBatchOpeningVecN_wf : ∀ (n : Nat) (s : ByteList),
    (readBatchOpeningVecN s n).ok ≠ 0 →
    (openingsL (readBatchOpeningVecN s n).val).length = n ∧
      ∀ bo ∈ openingsL (readBatchOpeningVecN s n).val, BatchOpeningWf (2 ^ 32) bo
  | 0, s, _ => by simp [readBatchOpeningVecN, openingsL]
  | n + 1, s, h => by
    simp only [readBatchOpeningVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readBatchOpeningVecN_wf n _ h
      refine ⟨by simp [openingsL, hl], ?_⟩
      intro bo hm
      simp only [openingsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readBatchOpening_wf (by simpa using hc)
      · exact hb bo hm

theorem readBatchOpeningVec_wf {s : ByteList} (h : (readBatchOpeningVec s).ok ≠ 0) :
    BatchOpeningListWf (2 ^ 32) (readBatchOpeningVec s).val := by
  revert h
  unfold readBatchOpeningVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readBatchOpeningVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

theorem commitStepWf_mk {a : Nat} {v : ExtGlListList} {p : DigestBytesList} (ha : a < 256)
    (hv : ExtListListWf (2 ^ 32) v) (hp : DigestListWf (2 ^ 32) p) :
    CommitStepWf (2 ^ 32) { logArity := a, siblingValues := v, openingProof := p } :=
  ⟨ha, hv, hp⟩

theorem readCommitPhaseStep_wf {s : ByteList} (h : (readCommitPhaseStep s).ok ≠ 0) :
    CommitStepWf (2 ^ 32) (readCommitPhaseStep s).val := by
  have w0 := @readU8_lt s
  unfold readCommitPhaseStep at h ⊢
  dsimp only at h ⊢
  generalize readU8 s = r0 at h w0 ⊢
  split at h
  · exact absurd rfl h
  rename_i c0
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w1 := @readExtVecVec_wf r0.rest
  generalize readExtVecVec r0.rest = r1 at h w1 ⊢
  split at h
  · exact absurd rfl h
  rename_i c1
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w2 := @readDigestVec_wf r1.rest
  generalize readDigestVec r1.rest = r2 at h w2 ⊢
  split at h
  · exact absurd rfl h
  rename_i c2
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  exact commitStepWf_mk (w0 (by simpa using c0)) (w1 (by simpa using c1))
    (w2 (by simpa using c2))

theorem readCommitPhaseStepVecN_wf : ∀ (n : Nat) (s : ByteList),
    (readCommitPhaseStepVecN s n).ok ≠ 0 →
    (stepsL (readCommitPhaseStepVecN s n).val).length = n ∧
      ∀ st ∈ stepsL (readCommitPhaseStepVecN s n).val, CommitStepWf (2 ^ 32) st
  | 0, s, _ => by simp [readCommitPhaseStepVecN, stepsL]
  | n + 1, s, h => by
    simp only [readCommitPhaseStepVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hb⟩ := readCommitPhaseStepVecN_wf n _ h
      refine ⟨by simp [stepsL, hl], ?_⟩
      intro st hm
      simp only [stepsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readCommitPhaseStep_wf (by simpa using hc)
      · exact hb st hm

theorem readCommitPhaseStepVec_wf {s : ByteList} (h : (readCommitPhaseStepVec s).ok ≠ 0) :
    CommitStepListWf (2 ^ 32) (readCommitPhaseStepVec s).val := by
  revert h
  unfold readCommitPhaseStepVec
  dsimp only
  split
  · simp
  · intro h
    obtain ⟨hl, hb⟩ := readCommitPhaseStepVecN_wf _ _ h
    exact ⟨by rw [hl]; exact readCount_lt32 s, hb⟩

/-! ## The FRI proof -/

theorem friProofWf_mk {c : MerkleCapList} {w : U64List} {io : BatchMultiOpeningList}
    {co : CommitPhaseMultiStepList} {fp : ExtGlList} {q : U64Bytes}
    (hc : CapListWf (2 ^ 32) c) (hw : U64ListWf (2 ^ 32) w) (hio : BatchOpeningListWf (2 ^ 32) io)
    (hco : CommitStepListWf (2 ^ 32) co) (hfp : ExtListWf (2 ^ 32) fp) (hq : U64Ok q) :
    FriProofWf (2 ^ 32)
      { commitPhaseCommits := c, commitPowWitnesses := w, inputOpenings := io,
        commitPhaseOpenings := co, finalPoly := fp, queryPowWitness := q } :=
  ⟨hc, hw, hio, hco, hfp, hq⟩

theorem readFriProof_wf {s : ByteList} (h : (readFriProof s).ok ≠ 0) :
    FriProofWf (2 ^ 32) (readFriProof s).val := by
  have w0 := @readMerkleCapVec_wf s
  unfold readFriProof at h ⊢
  dsimp only at h ⊢
  generalize readMerkleCapVec s = r0 at h w0 ⊢
  split at h
  · exact absurd rfl h
  rename_i c0
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w1 := @readU64Vec_wf r0.rest
  generalize readU64Vec r0.rest = r1 at h w1 ⊢
  split at h
  · exact absurd rfl h
  rename_i c1
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w2 := @readBatchOpeningVec_wf r1.rest
  generalize readBatchOpeningVec r1.rest = r2 at h w2 ⊢
  split at h
  · exact absurd rfl h
  rename_i c2
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w3 := @readCommitPhaseStepVec_wf r2.rest
  generalize readCommitPhaseStepVec r2.rest = r3 at h w3 ⊢
  split at h
  · exact absurd rfl h
  rename_i c3
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w4 := @readExtVec_wf r3.rest
  generalize readExtVec r3.rest = r4 at h w4 ⊢
  split at h
  · exact absurd rfl h
  rename_i c4
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w5 := @readU64LE_u64Ok r4.rest
  generalize readU64LE r4.rest = r5 at h w5 ⊢
  split at h
  · exact absurd rfl h
  rename_i c5
  simp only [c5, Bool.false_eq_true, ↓reduceIte]
  exact friProofWf_mk (w0 (by simpa using c0)) (w1 (by simpa using c1))
    (w2 (by simpa using c2)) (w3 (by simpa using c3)) (w4 (by simpa using c4))
    (w5 (by simpa using c5))

/-! ## The shard proof -/

theorem readPreprocessedOpt_wf {s : ByteList} (h : (readPreprocessedOpt s).ok ≠ 0) :
    PrepWf (2 ^ 32) (readPreprocessedOpt s).val := by
  revert h
  unfold readPreprocessedOpt
  dsimp only
  split
  · simp
  · split
    · intro _; exact trivial
    · split
      · intro h
        exact readOpenedRound_wf h
      · simp

theorem shardProofWf_mk {a : NatList} {c : Commitments} {i : ExtGlList} {l : NatList}
    {o : FriProof} {q : OpenedRound} {p : PreprocessedOpt} {s1 s2 : OpenedRound}
    (ha : U8ListWf (2 ^ 32) a) (hc : CommitmentsWf c) (hi : ExtListWf (2 ^ 32) i)
    (hl : U8ListWf (2 ^ 32) l) (ho : FriProofWf (2 ^ 32) o) (hq : OpenedRoundWf (2 ^ 32) q)
    (hp : PrepWf (2 ^ 32) p) (hs1 : OpenedRoundWf (2 ^ 32) s1) (hs2 : OpenedRoundWf (2 ^ 32) s2) :
    ShardProofWf (2 ^ 32)
      { active := a, commitments := c, intermediateAccs := i, logDegrees := l,
        openingProof := o, quotientOpened := q, preprocessedOpened := p, stage1Opened := s1,
        stage2Opened := s2 } :=
  ⟨ha, hc, hi, hl, ho, hq, hp, hs1, hs2⟩

theorem readShardProof_wf {s : ByteList} (h : (readShardProof s).ok ≠ 0) :
    ShardProofWf (2 ^ 32) (readShardProof s).val := by
  have wa := @readU8Vec_wf s
  unfold readShardProof at h ⊢
  dsimp only at h ⊢
  generalize readU8Vec s = ra at h wa ⊢
  split at h
  · exact absurd rfl h
  rename_i ca
  simp only [ca, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w0 := @readCommitments_wf ra.rest
  generalize readCommitments ra.rest = r0 at h w0 ⊢
  split at h
  · exact absurd rfl h
  rename_i c0
  simp only [c0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w1 := @readExtVec_wf r0.rest
  generalize readExtVec r0.rest = r1 at h w1 ⊢
  split at h
  · exact absurd rfl h
  rename_i c1
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w2 := @readU8Vec_wf r1.rest
  generalize readU8Vec r1.rest = r2 at h w2 ⊢
  split at h
  · exact absurd rfl h
  rename_i c2
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w3 := @readFriProof_wf r2.rest
  generalize readFriProof r2.rest = r3 at h w3 ⊢
  split at h
  · exact absurd rfl h
  rename_i c3
  simp only [c3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w4 := @readOpenedRound_wf r3.rest
  generalize readOpenedRound r3.rest = r4 at h w4 ⊢
  split at h
  · exact absurd rfl h
  rename_i c4
  simp only [c4, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w5 := @readPreprocessedOpt_wf r4.rest
  generalize readPreprocessedOpt r4.rest = r5 at h w5 ⊢
  split at h
  · exact absurd rfl h
  rename_i c5
  simp only [c5, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w6 := @readOpenedRound_wf r5.rest
  generalize readOpenedRound r5.rest = r6 at h w6 ⊢
  split at h
  · exact absurd rfl h
  rename_i c6
  simp only [c6, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have w7 := @readOpenedRound_wf r6.rest
  generalize readOpenedRound r6.rest = r7 at h w7 ⊢
  split at h
  · exact absurd rfl h
  rename_i c7
  simp only [c7, Bool.false_eq_true, ↓reduceIte]
  exact shardProofWf_mk (wa (by simpa using ca)) (w0 (by simpa using c0))
    (w1 (by simpa using c1)) (w2 (by simpa using c2)) (w3 (by simpa using c3))
    (w4 (by simpa using c4)) (w5 (by simpa using c5)) (w6 (by simpa using c6))
    (w7 (by simpa using c7))

/-- **Every shard proof of an accepted list is well formed** at the bound `2^32`. -/
theorem readShardProofVecN_wf (s : ByteList) (n : Nat) (h : (readShardProofVecN s n).ok ≠ 0) :
    ∀ q ∈ ProofDes.proofsL (readShardProofVecN s n).val, ProofDes.ShardProofWf (2 ^ 32) q := by
  induction n generalizing s with
  | zero => simp [readShardProofVecN, proofsL]
  | succ n ih =>
    simp only [readShardProofVecN] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      intro q hm
      simp only [proofsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact readShardProof_wf (by simpa using hc)
      · exact ih _ h q hm

end Refine.Range

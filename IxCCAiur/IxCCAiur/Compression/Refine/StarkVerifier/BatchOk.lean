import IxCCAiur.Compression.Refine.StarkVerifier.BatchSmall

/-! # Acceptance bounds the lists of a batch (`Refine.StarkVerifier.BatchOk`)

The proof reader bounds every list of a batch proof by the deployed count bound `2^56`
(`ProofDes.BatchProofOk`); the mirror's encoding round trip needs `2^32`. An accepted batch
closes the gap: `verifyBatchWithFloor 1` fixes the length of every list of the batch from the
key (whose quantities are `u16`, `SysOk`) or from a bounded count:

* at most `2^16` headers (`shardCountOk`), one proof per header;
* at most `2^16` closure pairs (`assertClosurePairs`), each message with three arguments;
* under pinning one entry per header (`pinsOk`), at most one row per circuit, each row of
  `pinnedWidth < 2^17` values (`shardPinsOk`);
* the headers' claims are not checked by the batch verifier: they concatenate to its result,
  which the caller compares with its own claims (`ClaimsShort`).

The lists inside a shard (`active`, the log degrees, the opened values, the FRI openings) are
bounded by the shard verifier (`ShardBoundsLeaf`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open StarkWire CompressWrapPure
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL countBound)

/-- The claims a caller compares with the batch's: fewer than `2^32`, each of fewer than `2^32`
words. -/
def ClaimsShort (c : U64ListList) : Prop :=
  c.toL.length < 2 ^ 32 ∧ ∀ xs ∈ c.toL, xs.toL.length < 2 ^ 32

/-- **The shard verifier bounds a shard's lists**: an accepted shard on a key with `u16`
quantities has its header's activity flags and log degrees, and every list of its proof, below
`2^32`. -/
def ShardBoundsLeaf : Prop :=
  ∀ {S : SysKey} {hd : ShardHeader} {shard : Nat} {p : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList},
    SysOk S → ProofDes.ShardHeaderWf countBound hd → ProofDes.ShardProofWf countBound p →
    (verifyShardWithFloor 1 S hd shard p inp lch fch z0 pins).ok ≠ 0 →
    ProofDes.U8ListWf (2 ^ 32) hd.active ∧ ProofDes.U8ListWf (2 ^ 32) hd.logDegrees ∧
      ProofDes.ShardProofWf (2 ^ 32) p

/-! ## What acceptance fixes -/

private theorem ite_batch_ok {c : Bool} {r : VerifyBatchOut}
    (h : (if c = true then { ok := 0, claims := .nil } else r).ok = 1) :
    c = false ∧ r.ok = 1 := by
  cases c <;> simp_all

theorem verifyBatch_accept {S : SysKey} {B : BatchProof}
    (h : (verifyBatchWithFloor 1 S B).ok = 1) :
    shardHeaderListLen B.headers ≤ 65536 ∧
      shardProofListLen B.proofs = shardHeaderListLen B.headers ∧
      assertClosurePairs B.messages u64Zero u64Zero 0 ≠ 0 ∧
      (batchChallenges S B.headers B.messages B.pinned).ok ≠ 0 ∧
      (verifyShardsWithFloor 1 S B.headers B.proofs B.pinned 0
        (batchChallenges S B.headers B.messages B.pinned).input
        (batchChallenges S B.headers B.messages B.pinned).lch
        (batchChallenges S B.headers B.messages B.pinned).fch
        (batchChallenges S B.headers B.messages B.pinned).z0
        (messagesAcc extZero B.messages (batchChallenges S B.headers B.messages B.pinned).lch
          (batchChallenges S B.headers B.messages B.pinned).fch).lastAcc).ok ≠ 0 := by
  unfold verifyBatchWithFloor at h
  dsimp +zetaHave only at h
  obtain ⟨h1, h⟩ := ite_batch_ok h
  obtain ⟨h2, h⟩ := ite_batch_ok h
  obtain ⟨_, h⟩ := ite_batch_ok h
  obtain ⟨_, h⟩ := ite_batch_ok h
  obtain ⟨_, h⟩ := ite_batch_ok h
  obtain ⟨_, h⟩ := ite_batch_ok h
  obtain ⟨h7, h⟩ := ite_batch_ok h
  obtain ⟨_, h⟩ := ite_batch_ok h
  obtain ⟨_, h⟩ := ite_batch_ok h
  obtain ⟨_, h⟩ := ite_batch_ok h
  obtain ⟨h10, h⟩ := ite_batch_ok h
  obtain ⟨_, h⟩ := ite_batch_ok h
  obtain ⟨h12, _⟩ := ite_batch_ok h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, bne_eq_false_iff_eq] at h1 h2 h7 h10 h12
  exact ⟨by omega, h2, h7, h10, h12.1⟩

theorem verifyShards_accept {S : SysKey} {inp : ByteList} {lch fch z0 : ExtGl} :
    ∀ (H : ShardHeaderList) (P : ShardProofList) (N : OpenedRound) (shard : Nat) (acc : ExtGl),
    (verifyShardsWithFloor 1 S H P N shard inp lch fch z0 acc).ok ≠ 0 →
    List.Forall₂ (fun hd p => ∃ sh pins,
      (verifyShardWithFloor 1 S hd sh p inp lch fch z0 pins).ok ≠ 0) (headersL H) (proofsL P)
  | .nil, .nil, _, _, _, _ => by simp [headersL, proofsL]
  | .nil, .cons _ _, _, _, _, h => by simp [verifyShardsWithFloor] at h
  | .cons _ _, .nil, _, _, _, h => by simp [verifyShardsWithFloor] at h
  | .cons hd hr, .cons p pr, N, shard, acc, h => by
    simp only [verifyShardsWithFloor] at h
    split at h
    · simp at h
    · rename_i hne
      exact .cons ⟨shard, nextPins N, by simpa using hne⟩ (verifyShards_accept hr pr _ _ _ h)

theorem shardPinsOk_accept : ∀ (C : SysCircuitList) (I : OptIdxList) (A : NatList)
    (pins : ExtGlListList), shardPinsOk C I A pins = 1 →
    (extssL pins).length ≤ (circuitsL C).length ∧
      ∀ es ∈ extssL pins, ∃ c ∈ circuitsL C, ∃ o, extGlListLen es = pinnedWidth c o
  | .nil, _, _, .nil, _ => by simp [extssL]
  | .nil, _, _, .cons _ _, h => by simp [shardPinsOk] at h
  | .cons _ _, .nil, A, _, h => by cases A <;> simp [shardPinsOk] at h
  | .cons _ _, .cons _ _, .nil, _, h => by simp [shardPinsOk] at h
  | .cons c crest, .cons o prest, .cons b arest, pins, h => by
    by_cases hb : b = 0
    · simp only [shardPinsOk, hb, beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := shardPinsOk_accept crest prest arest pins h
      refine ⟨by simp [circuitsL]; omega, fun es hm => ?_⟩
      obtain ⟨c', hc', o', e⟩ := h2 es hm
      exact ⟨c', by simp [circuitsL, hc'], o', e⟩
    · cases pins with
      | nil => simp [extssL]
      | cons row rows =>
        by_cases hl : extGlListLen row = pinnedWidth c o
        · simp [shardPinsOk, hb, hl] at h
          obtain ⟨h1, h2⟩ := shardPinsOk_accept crest prest arest rows h
          refine ⟨by simp [extssL, circuitsL]; omega, fun es hm => ?_⟩
          simp only [extssL, List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact ⟨c, by simp [circuitsL], o, hl⟩
          · obtain ⟨c', hc', o', e⟩ := h2 es hm
            exact ⟨c', by simp [circuitsL, hc'], o', e⟩
        · simp [shardPinsOk, hb, hl] at h

theorem pinsOk_accept (C : SysCircuitList) (I : OptIdxList) :
    ∀ (H : ShardHeaderList) (P : OpenedRound), pinsOk C I H P = 1 →
    (roundL P).length = (headersL H).length ∧
      ∀ ess ∈ roundL P, ∃ hd ∈ headersL H, shardPinsOk C I hd.active ess = 1
  | .nil, .nil, _ => by simp [roundL, headersL]
  | .nil, .cons _ _, h => by simp [pinsOk] at h
  | .cons _ _, .nil, h => by simp [pinsOk] at h
  | .cons hd hr, .cons pins pr, h => by
    by_cases hs : shardPinsOk C I hd.active pins = 0
    · simp [pinsOk, hs] at h
    · have hs1 : shardPinsOk C I hd.active pins = 1 :=
        (shardPinsOk_bit _ _ _ _).resolve_left hs
      simp only [pinsOk, hs, beq_iff_eq, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := pinsOk_accept C I hr pr h
      refine ⟨by simp [roundL, headersL, h1], fun ess hm => ?_⟩
      simp only [roundL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨hd, by simp [headersL], hs1⟩
      · obtain ⟨hd', hm', e⟩ := h2 ess hm
        exact ⟨hd', by simp [headersL, hm'], e⟩

theorem batchClaims_toL : ∀ H : ShardHeaderList,
    (batchClaims H).toL = (headersL H).flatMap (fun hd => hd.claims.toL)
  | .nil => by simp [batchClaims, headersL, U64ListList.toL]
  | .cons hd hr => by
    rw [batchClaims, u64ListListAppend_toL, batchClaims_toL hr]
    simp [headersL]

/-! ## Assembling the bounds -/

/-- **The closure pairs bound the messages**: accepted pairs number at most `2^16` and every
message has three arguments. -/
def ClosurePairsBoundsLeaf : Prop :=
  ∀ {M : BatchMessageList}, assertClosurePairs M u64Zero u64Zero 0 ≠ 0 →
    (messagesL M).length ≤ 2 ^ 17 ∧ ∀ m ∈ messagesL M, m.args.toL.length = 3

theorem forall₂_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a : α}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab rest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, r⟩ := forall₂_left rest h
      exact ⟨b, by simp [hb], r⟩

theorem forall₂_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {b : β}, b ∈ l₂ → ∃ a ∈ l₁, R a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab rest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, r⟩ := forall₂_right rest h
      exact ⟨a, by simp [ha], r⟩

theorem length_le_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α} {a : α}, a ∈ l → (f a).length ≤ (l.flatMap f).length
  | x :: xs, a, hm => by
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := length_le_flatMap (f := f) hm
      omega

/-- **An accepted batch has every list below `2^32`**: on a key with `u16` quantities, with
claims the caller bounds, a batch the reader parsed (lists below `2^56`) that
`verifyBatchWithFloor 1` accepts is well formed for the bound `2^32`. -/
theorem batchProofWf_of_accept (Lsb : ShardBoundsLeaf) (Lcp : ClosurePairsBoundsLeaf)
    {S : SysKey} {B : BatchProof} (hacc : (verifyBatchWithFloor 1 S B).ok = 1) (hS : SysOk S)
    (hcl : ClaimsShort (batchClaims B.headers))
    (wf : ProofDes.BatchProofOk S.params.pinning B) :
    ProofDes.BatchProofWf (2 ^ 32) S.params.pinning B := by
  obtain ⟨hn, hpl, hpr, hch, hsh⟩ := verifyBatch_accept hacc
  obtain ⟨wfH, wfM, wfP, wfN⟩ := wf
  have fa := verifyShards_accept _ _ _ _ _ hsh
  rw [shardHeaderListLen_eq] at hn
  rw [shardProofListLen_eq, shardHeaderListLen_eq] at hpl
  obtain ⟨hml, hargs⟩ := Lcp hpr
  refine ⟨⟨by omega, fun hd hm => ?_⟩, ⟨by omega, fun m hm => ?_⟩, ⟨by omega, fun q hm => ?_⟩, ?_⟩
  · obtain ⟨q, hq, sh, pins, hok⟩ := forall₂_left fa hm
    obtain ⟨a1, a2, -⟩ := Lsb hS (wfH.2 hd hm) (wfP.2 q hq) hok
    obtain ⟨-, hcap, -, hcw, hlt⟩ := wfH.2 hd hm
    have hsub : ∀ xs ∈ hd.claims.toL, xs ∈ (batchClaims B.headers).toL := by
      intro xs hx
      rw [batchClaims_toL]
      exact List.mem_flatMap.mpr ⟨hd, hm, hx⟩
    have hlen : hd.claims.toL.length < 2 ^ 32 := by
      have := length_le_flatMap (f := fun hd : ShardHeader => hd.claims.toL) hm
      rw [← batchClaims_toL] at this
      have := hcl.1
      omega
    exact ⟨a1, hcap, a2, ⟨hlen, fun xs hx => ⟨hcl.2 xs (hsub xs hx), (hcw.2 xs hx).2⟩⟩, hlt⟩
  · obtain ⟨⟨-, hu⟩, hlt, hok, hgl⟩ := wfM.2 m hm
    exact ⟨⟨by rw [hargs m hm]; omega, hu⟩, hlt, hok, hgl⟩
  · obtain ⟨hd, hd_mem, sh, pins, hok⟩ := forall₂_right fa hm
    exact (Lsb hS (wfH.2 hd hd_mem) (wfP.2 q hm) hok).2.2
  · rcases wfN with ⟨h0, hN⟩ | ⟨h1, hNw⟩
    · exact .inl ⟨h0, hN⟩
    · refine .inr ⟨h1, ?_⟩
      have hpo : pinsOk S.circuits S.prepIndices B.headers B.pinned = 1 := by
        rcases pinsOk_bit S.circuits S.prepIndices B.headers B.pinned with e | e
        · exfalso
          apply hch
          simp [batchChallenges, h1, e]
        · exact e
      obtain ⟨hl, hall⟩ := pinsOk_accept _ _ _ _ hpo
      refine ⟨by omega, fun ess hm => ?_⟩
      obtain ⟨hd, -, hsp⟩ := hall ess hm
      obtain ⟨hrows, hrow⟩ := shardPinsOk_accept _ _ _ _ hsp
      have hc := hS.2.2.2.2.2.2.2.2.1
      refine ⟨by omega, fun es he => ⟨?_, (hNw.2 ess hm).2 es he |>.2⟩⟩
      obtain ⟨c, hcm, o, e⟩ := hrow es he
      have hw := hS.widths c hcm
      rw [extGlListLen_eq_pins] at e
      rw [e]
      unfold pinnedWidth
      split <;> omega

end Refine.StarkVerifier

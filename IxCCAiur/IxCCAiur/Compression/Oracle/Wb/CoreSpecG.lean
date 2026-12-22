import IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG
import IxCCAiur.Compression.CompressWrapSpec

set_option linter.unusedTactic false

/-! # Oracle-Parametric Structural Lemmas for `CompressWrapCoreSpec`, `CompressWrapSpec`, and `RecursionEntryPure` (`Oracle.Wb.CoreSpecG`)

Lifts the structural soundness, zero-or-one, length, claims-extraction, and entry-point lemmas of
`IxCCAiur.Compression.CompressWrapCoreSpec`, `IxCCAiur.Compression.CompressWrapSpec`, and
`IxCCAiur.Compression.RecursionEntryPure` that are not already covered in
`IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG` to an arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn`, reusing `CompressWrapPureG`, `CompressWrapCoreSpecG`,
`WireBridge.Frontier`, and all hash-free helpers directly.

1. **Sampler & PoW structural lemmas:**
   - `sampleExtNG_ok_zero_or_one`, `sampleExtNG_len`, `sampleQueryIndicesG_len`,
   - `pcsCheckWitnessG_zero_bits_eq`, `pcsCheckWitnessG_zero_bits_canonical`,
   - `pcsBetasG_ok_zero_or_one`, `pcsBetasG_sound`.
2. **Batched pruned MMCS structural & soundness lemmas:**
   - `leafHashAtG_ok`, `leafHashAtG_ok_zero_or_one`, `injectMaybeG_ok`,
     `injectMaybeG_ok_zero_or_one`,
   - `MmcsStepG`, `MmcsPathValidG`,
   - `frontierLevelFuelG_ok_zero_or_one`, `frontierLevelFuelG_sound`,
   - `frontierLeavesG_ok_zero_or_one`, `frontierLeavesG_sound`,
   - `frontierFoldG_ok_zero_or_one`, `frontierFoldG_sound`,
   - `mmcsVerifyMultiG_zero_or_one`, `mmcsVerifyMultiG_implies_singleton_cap`,
     `mmcsVerifyMultiG_sound`.
3. **PCS / multi-arity FRI structural & soundness lemmas:**
   - `verifyCommitMultiG_zero_or_one`, `pcsFriVerifyG_zero_or_one`,
   - `PcsFriAcceptedG`, `pcsFriVerifyG_sound`.
4. **Fiat–Shamir, shard, batch, and root `*_zero_or_one` and extraction lemmas:**
   - `shardFiatShamirG_ok_zero_or_one`, `batchFiatShamirG_ok_zero_or_one`,
     `pinnedFiatShamirG_ok_zero_or_one`, `batchChallengesG_ok_zero_or_one`,
   - `verifyShardWithFloorG_ok_zero_or_one`, `verifyShardG_ok_zero_or_one`,
     `verifyShardsWithFloorG_ok_zero_or_one`, `verifyShardsG_ok_zero_or_one`,
     `verifyBatchWithFloorG_ok_zero_or_one`, `verifyBatchG_ok_zero_or_one`,
     `verifyRootBytesWithFloorG_zero_or_one`, `verifyRootBytesG_zero_or_one`,
   - `verifyShardWithFloorG_lastAcc_eq`, `ShardCoreAcceptedG`, `verifyShardG_core_sound`,
   - `verifyBatchWithFloorG_claims_eq`, `verifyBatchG_claims_eq`.
5. **Production `CompressWrapSpec` soundness postconditions and theorems:**
   - `ShardAcceptedG`, `verifyShardG_sound`,
   - `ShardsAllAcceptedG`, `verifyShardsG_sound`,
   - `BatchAcceptedG`, `verifyBatchG_sound`,
   - `CompressWrapAcceptedG`, `verifyRootBytesG_sound`,
   - `compressWrapAcceptedG_statement_unique_or_collision`.
6. **Recursion-entry and aggregator-child unfolding / `*_zero_or_one` lemmas:**
   - `verifyBatchBytesCoreG_zero_or_one`, `verifyBatchBytesCoreG_eq_one_iff`,
   - `verifyMultiStarkProofWithFloorG_zero_or_one`,
     `verifyMultiStarkProofWithFloorG_eq_one_iff`,
   - `verifyMultiStarkProofPureG_zero_or_one`, `verifyMultiStarkProofPureG_eq_one_iff`,
   - `aggrVerifyChildBytesG_zero_or_one`, `aggrVerifyChildBytesG_eq_entry`,
   - `aggrVerifyChildBytesG_eq_one_iff`, `verifyRootBytesWithFloorG_stmt_eq_entry`,
   - `recursionEntryG_mirrorAccepts`, `recursionEntryG_iff_root`,
   - `verifyRootBytesG_of_core`, `verifyBatchBytesCoreG_of_root`,
   - `aggrVerifyChildBytesG_mirrorAccepts`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero `partial`/`unsafe`;
standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace WireBridgeG.CoreSpec

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG
open RecursionEntryPure WireBridge.Frontier

/-! ## Private Structural Helpers -/

private theorem ite_proj_zero_or_one {α : Type} (c : Prop) [Decidable c]
    (f : α → Nat) (a b : α) (ha : f a = 0 ∨ f a = 1) (hb : f b = 0 ∨ f b = 1) :
    f (if c then a else b) = 0 ∨ f (if c then a else b) = 1 := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

private theorem ite_nat_zero_or_one (c : Prop) [Decidable c] (a b : Nat)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (if c then a else b) = 0 ∨ (if c then a else b) = 1 :=
  ite_proj_zero_or_one c id a b ha hb

private theorem ite_verifyShard_ok {c : Prop} [Decidable c] {t : VerifyShardOut}
    (h : (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1) :
    ¬ c ∧ t.ok = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_verifyShard_lastAcc {c : Prop} [Decidable c] {t : VerifyShardOut} {v : ExtGl}
    (h : (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1)
    (ht : t.ok = 1 → t.lastAcc = v) :
    (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).lastAcc = v := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h ⊢; exact ht h

private theorem ite_verifyBatch_ok {c : Prop} [Decidable c] {t : VerifyBatchOut}
    (h : (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else t).ok = 1) :
    ¬ c ∧ t.ok = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_verifyBatch_claims {c : Prop} [Decidable c] {t : VerifyBatchOut}
    {v : U64ListList}
    (h : (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else t).ok = 1)
    (ht : t.ok = 1 → t.claims = v) :
    (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else t).claims = v := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h ⊢; exact ht h

private theorem ite_nat_zero_eq_one {c : Prop} [Decidable c] {t : Nat}
    (h : (if c then 0 else t) = 1) :
    ¬ c ∧ t = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem extIsZero_zero_or_one_aux (a : ExtGl) :
    extIsZero a = 0 ∨ extIsZero a = 1 := by
  unfold extIsZero glIsZero
  apply ite_nat_zero_or_one _ _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ _ (Or.inl rfl)
  exact ite_nat_zero_or_one _ _ _ (Or.inr rfl) (Or.inl rfl)

private theorem heightsFit_zero_or_one_aux (logBlowup logGmax : Nat) :
    ∀ ds : NatList, heightsFit ds logBlowup logGmax = 0 ∨ heightsFit ds logBlowup logGmax = 1
  | .nil => Or.inr rfl
  | .cons d rest => by
    unfold heightsFit
    exact ite_nat_zero_or_one _ _ _ (heightsFit_zero_or_one_aux logBlowup logGmax rest) (Or.inl rfl)

private theorem heightsFit_sound_aux (logBlowup logGmax : Nat) :
    ∀ logDegrees : NatList, heightsFit logDegrees logBlowup logGmax = 1 →
      ∀ ld, natInList logDegrees ld = 1 → ld + logBlowup ≤ logGmax
  | .nil, _, _, hm => by simp [natInList] at hm
  | .cons d rest, hok, ld, hm => by
    unfold heightsFit at hok
    by_cases hle : d + logBlowup ≤ logGmax
    · rw [ite_eq_left hle] at hok
      unfold natInList at hm
      by_cases heq : d = ld
      · subst heq; exact hle
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact heq)] at hm
        exact heightsFit_sound_aux logBlowup logGmax rest hok ld hm
    · rw [ite_eq_right hle] at hok; cases hok

private theorem flattenRowsChecked_ok_zero_or_one_aux :
    ∀ rows : U64ListList, (flattenRowsChecked rows).ok = 0 ∨ (flattenRowsChecked rows).ok = 1
  | .nil => Or.inr rfl
  | .cons r rr => by
    unfold flattenRowsChecked
    dsimp only
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem assertSameClaims_zero_or_one_aux :
    ∀ a b : U64ListList, assertSameClaims a b = 0 ∨ assertSameClaims a b = 1
  | .nil, .nil => Or.inr rfl
  | .nil, .cons _ _ => Or.inl rfl
  | .cons _ _, .nil => Or.inl rfl
  | .cons _ ra, .cons _ rb => by
    unfold assertSameClaims
    exact ite_nat_zero_or_one _ _ _ (assertSameClaims_zero_or_one_aux ra rb) (Or.inl rfl)

private theorem digestWordsEqNat_zero_or_one_aux (a b : Digest32Words) :
    digestWordsEqNat a b = 0 ∨ digestWordsEqNat a b = 1 := by
  unfold digestWordsEqNat
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem digestWordsEqNat_self_aux (a : Digest32Words) : digestWordsEqNat a a = 1 := by
  unfold digestWordsEqNat
  simp

private theorem digestWordsEqNat_eq_one_iff_aux (a b : Digest32Words) :
    digestWordsEqNat a b = 1 ↔ a = b := by
  constructor
  · intro h
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
    unfold digestWordsEqNat at h
    split at h
    · cases h
    · rename_i hne
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hne
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hne
      rfl
  · rintro rfl
    exact digestWordsEqNat_self_aux a

/-! ## Section 1: Sampler & PoW Structural Lemmas -/

theorem sampleExtNG_ok_zero_or_one (G : ByteOracleFn) :
    ∀ (st : CompressWrapPure.ChallengerState) (n : Nat),
      (sampleExtNG G st n).ok = 0 ∨ (sampleExtNG G st n).ok = 1
  | _, 0 => Or.inr rfl
  | st, n + 1 => by
    unfold sampleExtNG
    dsimp only
    split
    · exact Or.inl rfl
    · exact sampleExtNG_ok_zero_or_one G _ n

theorem sampleExtNG_len (G : ByteOracleFn) :
    ∀ (st : CompressWrapPure.ChallengerState) (n : Nat),
      (sampleExtNG G st n).ok = 1 →
      extGlListLen (sampleExtNG G st n).vals = n
  | _, 0, _ => rfl
  | st, n + 1, hok => by
    unfold sampleExtNG at hok ⊢
    dsimp only at hok ⊢
    by_cases h0 : (chSampleExtG G st).ok = 0
    · simp [h0] at hok
    · rw [ite_eq_right (by rw [beq_iff_eq]; exact h0)] at hok ⊢
      have ih := sampleExtNG_len G (chSampleExtG G st).state n hok
      simp only [extGlListLen, ih]
      omega

theorem sampleQueryIndicesG_len (G : ByteOracleFn) :
    ∀ (st : CompressWrapPure.ChallengerState) (n logGmax : Nat),
      bitListListLen (sampleQueryIndicesG G st n logGmax) = n
  | _, 0, _ => rfl
  | st, n + 1, logGmax => by
    unfold sampleQueryIndicesG
    simp only [bitListListLen, sampleQueryIndicesG_len G _ n logGmax]
    omega

theorem pcsCheckWitnessG_zero_bits_eq (G : ByteOracleFn) (input : ByteList) (witness : U64Bytes) :
    pcsCheckWitnessG G input witness 0 = pcsCheckWitness input witness 0 := by
  unfold pcsCheckWitnessG pcsCheckWitness
  simp only [beq_self_eq_true, ↓reduceIte]

/-- Zero-PoW witness canonicalization for `pcsCheckWitnessG`: when `bits = 0`, `pcsCheckWitnessG`
accepts iff `witness = u64Zero`. -/
theorem pcsCheckWitnessG_zero_bits_canonical (G : ByteOracleFn) (input : ByteList)
    (witness : U64Bytes) :
    (pcsCheckWitnessG G input witness 0).ok = 1 ↔ witness = u64Zero := by
  rw [pcsCheckWitnessG_zero_bits_eq]
  exact pcsCheckWitness_zero_bits_canonical input witness

theorem pcsBetasG_ok_zero_or_one (G : ByteOracleFn) :
    ∀ (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat),
      (pcsBetasG G input comms witnesses bits).ok = 0 ∨
        (pcsBetasG G input comms witnesses bits).ok = 1
  | _, .nil, .nil, _ => Or.inr rfl
  | _, .nil, .cons _ _, _ => Or.inl rfl
  | _, .cons _ _, .nil, _ => Or.inl rfl
  | input, .cons c crest, .cons w wrest, bits => by
    unfold pcsBetasG
    dsimp only
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact pcsBetasG_ok_zero_or_one G _ crest wrest bits

/-- Structural soundness of `pcsBetasG`: matching witness and challenge lengths and valid PoW
witnesses (canonical `< p_GL`, and equal to `u64Zero` when `bits = 0`). -/
theorem pcsBetasG_sound (G : ByteOracleFn) :
    ∀ (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat),
      (pcsBetasG G input comms witnesses bits).ok = 1 →
      u64ListLen witnesses = merkleCapListLen comms ∧
      extGlListLen (pcsBetasG G input comms witnesses bits).vals = merkleCapListLen comms ∧
      PowWitnessesValid bits witnesses
  | _, .nil, witnesses, _, hok => by
    cases witnesses with
    | nil => exact ⟨rfl, rfl, trivial⟩
    | cons _ _ => simp [pcsBetasG] at hok
  | input, .cons c crest, witnesses, bits, hok => by
    cases witnesses with
    | nil => simp [pcsBetasG] at hok
    | cons w wrest =>
      unfold pcsBetasG at hok ⊢
      dsimp only at hok ⊢
      generalize hpw : pcsCheckWitnessG G (snocCap input c) w bits = pw at hok ⊢
      by_cases hpw0 : pw.ok = 0
      · simp [hpw0] at hok
      · have hpw1 : pw.ok = 1 :=
          (hpw ▸ pcsCheckWitnessG_ok01 G (snocCap input c) w bits).resolve_left hpw0
        have hpwf : (pw.ok == 0) = false := beq_false_of_ne hpw0
        simp only [hpwf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        generalize hsb : chSampleExtG G pw.state = sb at hok ⊢
        by_cases hsb0 : sb.ok = 0
        · simp [hsb0] at hok
        · have hsbf : (sb.ok == 0) = false := beq_false_of_ne hsb0
          simp only [hsbf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          have ih := pcsBetasG_sound G sb.state.input crest wrest bits hok
          have hpws := pcsCheckWitnessG_sound G (hpw.symm ▸ hpw1)
          refine ⟨by simp [u64ListLen, merkleCapListLen, ih.1],
            by simp [extGlListLen, merkleCapListLen, ih.2.1],
            ⟨hpws.1, fun hb0 => (hpws.2.1 hb0).1, ih.2.2⟩⟩

/-! ## Section 2: Batched Pruned MMCS Structural & Soundness Lemmas -/

theorem leafHashAtG_ok (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList) (target : Nat) :
    (leafHashAtG G rows lhs target).ok = (leafHashAt rows lhs target).ok := rfl

theorem leafHashAtG_ok_zero_or_one (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList)
    (target : Nat) :
    (leafHashAtG G rows lhs target).ok = 0 ∨ (leafHashAtG G rows lhs target).ok = 1 :=
  flattenRowsChecked_ok_zero_or_one_aux (selectRows rows lhs target)

theorem injectMaybeG_ok (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList) (lh : Nat)
    (d : DigestBytes) :
    (injectMaybeG G rows lhs lh d).ok = (injectMaybe rows lhs lh d).ok := by
  unfold injectMaybeG injectMaybe
  split <;> rfl

theorem injectMaybeG_ok_zero_or_one (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList)
    (lh : Nat) (d : DigestBytes) :
    (injectMaybeG G rows lhs lh d).ok = 0 ∨ (injectMaybeG G rows lhs lh d).ok = 1 := by
  unfold injectMaybeG
  split
  · exact Or.inr rfl
  · exact leafHashAtG_ok_zero_or_one G rows lhs lh

/-- One authenticated upward MMCS Merkle step from `node` to `parent` at tree level `k`,
parameterized by `G` (`compressOrderedG` + `injectMaybeG`). -/
def MmcsStepG (G : ByteOracleFn) (lhs : NatList) (k : Nat) (node parent : FrontierNode) : Prop :=
  ∃ b restBits sib,
    node.bits = .cons b restBits ∧
    (b = 0 ∨ b = 1) ∧
    parent.idx = bitsToNum restBits ∧
    parent.bits = restBits ∧
    selectRowsLe parent.rows lhs k = selectRowsLe node.rows lhs k ∧
    let inj := injectMaybeG G parent.rows lhs k (compressOrderedG G b node.digest sib)
    inj.ok = 1 ∧ parent.digest = inj.digest

/-- Valid `levels`-step oracle-`G` MMCS authentication path from `node` to the unique Merkle cap
root `root`. -/
def MmcsPathValidG (G : ByteOracleFn) : Nat → NatList → FrontierNode → DigestBytes → Prop
  | 0, _, node, root => node.idx = 0 ∧ node.digest = root
  | levels + 1, lhs, node, root =>
    ∃ parent : FrontierNode,
      MmcsStepG G lhs levels node parent ∧
      MmcsPathValidG G levels lhs parent root

theorem frontierLevelFuelG_ok_zero_or_one (G : ByteOracleFn) (lhs : NatList) (levels : Nat) :
    ∀ (f : Nat) (ns : FrontierList) (pr : DigestBytesList),
      (frontierLevelFuelG G f ns pr lhs levels).ok = 0 ∨
        (frontierLevelFuelG G f ns pr lhs levels).ok = 1
  | 0, _, _ => Or.inl rfl
  | _ + 1, .nil, _ => Or.inr rfl
  | _ + 1, .cons a rest, pr => by
    unfold frontierLevelFuelG
    dsimp only
    cases ha : a.bits with
    | nil => exact Or.inl rfl
    | cons abit _ =>
      dsimp only
      cases rest with
      | nil =>
        cases pr with
        | nil => exact Or.inl rfl
        | cons sib _ =>
          exact injectMaybeG_ok_zero_or_one G a.rows lhs levels (compressOrderedG G abit a.digest sib)
      | cons b _ =>
        dsimp only
        cases hb : b.bits with
        | nil => exact Or.inl rfl
        | cons _ _ =>
          dsimp only
          apply ite_proj_zero_or_one _ FrontierFoldRes.ok _ _
          · dsimp only
            exact ite_nat_zero_or_one _ _ _ (Or.inr rfl) (Or.inl rfl)
          · cases pr with
            | nil => exact Or.inl rfl
            | cons _ _ =>
              dsimp only
              exact ite_nat_zero_or_one _ _ _ (Or.inr rfl) (Or.inl rfl)

theorem frontierLevelFuelG_sound (G : ByteOracleFn) (lhs : NatList) (levels : Nat) :
    ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList),
      FrontierAllWF (levels + 1) nodes →
      FrontierStrictlySorted nodes →
      (frontierLevelFuelG G fuel nodes proof lhs levels).ok = 1 →
      let out := (frontierLevelFuelG G fuel nodes proof lhs levels).nodes
      FrontierAllWF levels out ∧
      FrontierStrictlySorted out ∧
      (∀ p, FrontierMem p out → ∃ n, FrontierMem n nodes ∧ n.idx / 2 = p.idx) ∧
      (∀ n, FrontierMem n nodes → ∃ p, FrontierMem p out ∧ MmcsStepG G lhs levels n p)
  | 0, _, _, _, _, hok => by simp [frontierLevelFuelG] at hok
  | _ + 1, .nil, _, _, _, _ =>
    ⟨trivial, trivial, (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | fuel + 1, .cons a rest, proof, ⟨hwa, hwr⟩, hsort, hok => by
    rcases haBits : a.bits with _ | ⟨abit, aParentBits⟩
    · have := hwa.2.1; rw [haBits] at this; simp [bitListLen] at this
    have hab01 : abit = 0 ∨ abit = 1 := by
      have := hwa.1; rw [haBits] at this; exact this.1
    have haParentWF : ValidBits aParentBits ∧ bitListLen aParentBits = levels := by
      have h1 := hwa.1; have h2 := hwa.2.1
      rw [haBits] at h1 h2; simp only [ValidBits, bitListLen] at h1 h2
      exact ⟨h1.2, by omega⟩
    have haIdxDiv : a.idx / 2 = bitsToNum aParentBits := by
      have := hwa.2.2; rw [haBits] at this; simp only [bitsToNum] at this
      rcases hab01 with rfl | rfl <;> omega
    cases rest with
    | nil =>
      cases proof with
      | nil =>
        unfold frontierLevelFuelG at hok; dsimp only at hok; rw [haBits] at hok; simp at hok
      | cons sib prest =>
        unfold frontierLevelFuelG at hok ⊢
        dsimp only at hok ⊢
        rw [haBits] at hok ⊢
        dsimp only at hok ⊢
        refine ⟨⟨⟨haParentWF.1, haParentWF.2, rfl⟩, trivial⟩, trivial, ?_, ?_⟩
        · intro p hp
          rcases hp with rfl | hm
          · exact ⟨a, Or.inl rfl, haIdxDiv⟩
          · cases hm
        · intro n hn
          rcases hn with rfl | hm
          · exact ⟨_, Or.inl rfl, ⟨abit, aParentBits, sib, haBits, hab01, rfl, rfl, rfl, hok, rfl⟩⟩
          · cases hm
    | cons b brest =>
      rcases hwr with ⟨hwb, hwbr⟩
      rcases hbBits : b.bits with _ | ⟨bbit, bParentBits⟩
      · have := hwb.2.1; rw [hbBits] at this; simp [bitListLen] at this
      have hbb01 : bbit = 0 ∨ bbit = 1 := by
        have := hwb.1; rw [hbBits] at this; exact this.1
      have hbParentWF : ValidBits bParentBits ∧ bitListLen bParentBits = levels := by
        have h1 := hwb.1; have h2 := hwb.2.1
        rw [hbBits] at h1 h2; simp only [ValidBits, bitListLen] at h1 h2
        exact ⟨h1.2, by omega⟩
      have hbIdxDiv : b.idx / 2 = bitsToNum bParentBits := by
        have := hwb.2.2; rw [hbBits] at this; simp only [bitsToNum] at this
        rcases hbb01 with rfl | rfl <;> omega
      unfold frontierLevelFuelG at hok ⊢
      dsimp only at hok ⊢
      rw [haBits, hbBits] at hok ⊢
      dsimp only at hok ⊢
      by_cases hpar : bitsToNum aParentBits = bitsToNum bParentBits
      · rw [ite_eq_left (beq_iff_eq.mpr hpar)] at hok ⊢
        dsimp only at hok ⊢
        set sameOk := assertSameClaims (selectRowsLe a.rows lhs levels)
          (selectRowsLe b.rows lhs levels)
        set merged := injectMaybeG G a.rows lhs levels (v6MerkleCompressG G a.digest b.digest)
        generalize htailEq : frontierLevelFuelG G fuel brest proof lhs levels = tail at hok ⊢
        have hfl : sameOk = 1 ∧ merged.ok = 1 ∧ tail.ok = 1 := by
          by_cases h1 : sameOk = 1
          · by_cases h2 : merged.ok = 1
            · by_cases h3 : tail.ok = 1
              · exact ⟨h1, h2, h3⟩
              · simp [h1, h2, beq_false_of_ne h3] at hok
            · simp [h1, beq_false_of_ne h2] at hok
          · simp [beq_false_of_ne h1] at hok
        have hsameRows : selectRowsLe a.rows lhs levels = selectRowsLe b.rows lhs levels :=
          (assertSameClaims_eq_one_iff _ _).mp hfl.1
        have hab0 : abit = 0 ∧ bbit = 1 := by
          have habLt : a.idx < b.idx := hsort.1
          have hae := hwa.2.2; have hbe := hwb.2.2
          rw [haBits] at hae; rw [hbBits] at hbe
          simp only [bitsToNum] at hae hbe
          rcases hab01 with rfl | rfl <;> rcases hbb01 with rfl | rfl <;> omega
        have hparBits : aParentBits = bParentBits :=
          bitsToNum_inj haParentWF.1 hbParentWF.1 (haParentWF.2.trans hbParentWF.2.symm) hpar
        have ih := frontierLevelFuelG_sound G lhs levels fuel brest proof hwbr
          (frontierStrictlySorted_tail (frontierStrictlySorted_tail hsort))
          (htailEq.symm ▸ hfl.2.2)
        rw [htailEq] at ih
        refine ⟨⟨⟨haParentWF.1, haParentWF.2, rfl⟩, ih.1⟩, ?_, ?_, ?_⟩
        · refine frontierStrictlySorted_cons_of_lt ?_ ih.2.1
          intro p hp
          obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hp
          have hbn : b.idx < n.idx := frontierStrictlySorted_lt_of_mem hsort.2 hnm
          have hbe := hwb.2.2; rw [hbBits, hab0.2] at hbe; simp only [bitsToNum] at hbe
          dsimp only
          omega
        · intro p hp
          rcases hp with rfl | hpt
          · exact ⟨a, Or.inl rfl, haIdxDiv⟩
          · obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hpt
            exact ⟨n, Or.inr (Or.inr hnm), hndiv⟩
        · intro n hn
          rcases hn with rfl | rfl | hnbr
          · refine ⟨_, Or.inl rfl,
              ⟨abit, aParentBits, b.digest, haBits, hab01, rfl, rfl, rfl, ?_, ?_⟩⟩
            · simp only [compressOrderedG, hab0.1, beq_self_eq_true, ↓reduceIte]; exact hfl.2.1
            · simp only [compressOrderedG, hab0.1, beq_self_eq_true, ↓reduceIte]; rfl
          · refine ⟨_, Or.inl rfl,
              ⟨bbit, bParentBits, a.digest, hbBits, hbb01, hpar, hparBits, hsameRows, ?_, ?_⟩⟩
            · simp only [compressOrderedG, hab0.2, show ((1 : Nat) == 0) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]; exact hfl.2.1
            · simp only [compressOrderedG, hab0.2, show ((1 : Nat) == 0) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]; rfl
          · obtain ⟨p, hpm, hstep⟩ := ih.2.2.2 n hnbr
            exact ⟨p, Or.inr hpm, hstep⟩
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact hpar)] at hok ⊢
        cases proof with
        | nil => simp at hok
        | cons sib prest =>
          dsimp only at hok ⊢
          set merged := injectMaybeG G a.rows lhs levels (compressOrderedG G abit a.digest sib)
          generalize htailEq :
            frontierLevelFuelG G fuel (.cons b brest) prest lhs levels = tail at hok ⊢
          have hfl : merged.ok = 1 ∧ tail.ok = 1 := by
            by_cases h1 : merged.ok = 1
            · by_cases h2 : tail.ok = 1
              · exact ⟨h1, h2⟩
              · simp [h1, beq_false_of_ne h2] at hok
            · simp [beq_false_of_ne h1] at hok
          have ih := frontierLevelFuelG_sound G lhs levels fuel (.cons b brest) prest ⟨hwb, hwbr⟩
            hsort.2 (htailEq.symm ▸ hfl.2)
          rw [htailEq] at ih
          refine ⟨⟨⟨haParentWF.1, haParentWF.2, rfl⟩, ih.1⟩, ?_, ?_, ?_⟩
          · refine frontierStrictlySorted_cons_of_lt ?_ ih.2.1
            intro p hp
            obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hp
            have hlt_ab : bitsToNum aParentBits < bitsToNum bParentBits := by
              have : a.idx < b.idx := hsort.1; omega
            dsimp only
            rcases hnm with rfl | hnbr
            · omega
            · have hbn : b.idx < n.idx := frontierStrictlySorted_lt_of_mem hsort.2 hnbr
              omega
          · intro p hp
            rcases hp with rfl | hpt
            · exact ⟨a, Or.inl rfl, haIdxDiv⟩
            · obtain ⟨n, hnm, hndiv⟩ := ih.2.2.1 p hpt
              exact ⟨n, Or.inr hnm, hndiv⟩
          · intro n hn
            rcases hn with rfl | hrest
            · exact ⟨_, Or.inl rfl,
                ⟨abit, aParentBits, sib, haBits, hab01, rfl, rfl, rfl, hfl.1, rfl⟩⟩
            · obtain ⟨p, hpm, hstep⟩ := ih.2.2.2 n hrest
              exact ⟨p, Or.inr hpm, hstep⟩

theorem frontierFoldG_sound (G : ByteOracleFn) (lhs : NatList) :
    ∀ (levels : Nat) (nodes : FrontierList) (proof : DigestBytesList) (root : FrontierNode),
      FrontierAllWF levels nodes →
      FrontierStrictlySorted nodes →
      (frontierFoldG G nodes proof lhs levels).ok = 1 →
      (frontierFoldG G nodes proof lhs levels).nodes = .cons root .nil →
      root.idx = 0 →
      ∀ n, FrontierMem n nodes → MmcsPathValidG G levels lhs n root.digest
  | 0, _, _, root, _, _, _, hnodes, hidx0, _, hm => by
    unfold frontierFoldG at hnodes
    dsimp only at hnodes
    rw [hnodes] at hm
    rcases hm with rfl | hm2
    · exact ⟨hidx0, rfl⟩
    · cases hm2
  | levels + 1, nodes, proof, root, hwf, hsort, hok, hnodes, hidx0, n, hm => by
    unfold frontierFoldG at hok hnodes
    dsimp only at hok hnodes
    generalize hstEq :
      frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs levels = st at hok hnodes
    by_cases hst0 : st.ok = 0
    · simp [hst0] at hok
    · have hst1 : st.ok = 1 :=
        (hstEq ▸ frontierLevelFuelG_ok_zero_or_one G lhs levels _ _ _).resolve_left hst0
      have hstf : (st.ok == 0) = false := beq_false_of_ne hst0
      simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hok hnodes
      have hlev := frontierLevelFuelG_sound G lhs levels (frontierLen nodes + 1) nodes proof
        hwf hsort (hstEq.symm ▸ hst1)
      rw [hstEq] at hlev
      obtain ⟨p, hpm, hstep⟩ := hlev.2.2.2 n hm
      exact ⟨p, hstep,
        frontierFoldG_sound G lhs levels st.nodes st.proof root hlev.1 hlev.2.1
          hok hnodes hidx0 p hpm⟩

theorem frontierLeavesG_sound (G : ByteOracleFn) (lhs : NatList) (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3),
      ValidQueryIndices logMax indices →
      (frontierLeavesG G indices rows lhs logMax).ok = 1 →
      let out := (frontierLeavesG G indices rows lhs logMax).nodes
      FrontierAllWF logMax out ∧
      (∀ idxBits qRows, QueryPairMem idxBits qRows indices rows →
        (leafHashAtG G qRows lhs logMax).ok = 1 ∧
        FrontierMem { idx := bitsToNum idxBits, bits := idxBits, rows := qRows,
                      digest := (leafHashAtG G qRows lhs logMax).digest } out)
  | .nil, .nil, _, _ => ⟨trivial, fun _ _ hm => by cases hm⟩
  | .nil, .cons _ _, _, hok => by simp [frontierLeavesG] at hok
  | .cons _ _, .nil, _, hok => by simp [frontierLeavesG] at hok
  | .cons bits irest, .cons r rrest, ⟨hvb, hlb, hvrest⟩, hok => by
    unfold frontierLeavesG at hok ⊢
    dsimp only at hok ⊢
    set d := leafHashAtG G r lhs logMax
    generalize htEq : frontierLeavesG G irest rrest lhs logMax = tail at hok ⊢
    have hfl : d.ok = 1 ∧ tail.ok = 1 := by
      by_cases h1 : d.ok = 1
      · by_cases h2 : tail.ok = 1
        · exact ⟨h1, h2⟩
        · simp [h1, beq_false_of_ne h2] at hok
      · simp [beq_false_of_ne h1] at hok
    have ih := frontierLeavesG_sound G lhs logMax irest rrest hvrest (htEq.symm ▸ hfl.2)
    rw [htEq] at ih
    refine ⟨⟨⟨hvb, hlb, rfl⟩, ih.1⟩, ?_⟩
    intro idxBits qRows hm
    rcases hm with ⟨rfl, rfl⟩ | hmr
    · exact ⟨hfl.1, Or.inl rfl⟩
    · obtain ⟨hd, hmem⟩ := ih.2 idxBits qRows hmr
      exact ⟨hd, Or.inr hmem⟩

theorem frontierLeavesG_ok_zero_or_one (G : ByteOracleFn) (lhs : NatList) (logMax : Nat) :
    ∀ indices rows,
      (frontierLeavesG G indices rows lhs logMax).ok = 0 ∨
        (frontierLeavesG G indices rows lhs logMax).ok = 1
  | .nil, .nil => Or.inr rfl
  | .nil, .cons _ _ => Or.inl rfl
  | .cons _ _, .nil => Or.inl rfl
  | .cons _ _, .cons _ _ => by
    unfold frontierLeavesG; dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem frontierFoldG_ok_zero_or_one (G : ByteOracleFn) (lhs : NatList) :
    ∀ levels nodes proof,
      (frontierFoldG G nodes proof lhs levels).ok = 0 ∨
        (frontierFoldG G nodes proof lhs levels).ok = 1
  | 0, _, _ => Or.inr rfl
  | levels + 1, _, _ => by
    unfold frontierFoldG; dsimp only; split
    · exact Or.inl rfl
    · exact frontierFoldG_ok_zero_or_one G lhs levels _ _

theorem mmcsVerifyMultiG_zero_or_one (G : ByteOracleFn) (cap : DigestBytesList) (rows : U64List3)
    (lhs : NatList) (indices : BitListList) (proof : DigestBytesList) (logMax : Nat) :
    mmcsVerifyMultiG G cap rows lhs indices proof logMax = 0 ∨
      mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1 := by
  unfold mmcsVerifyMultiG
  dsimp only
  repeat' (first | exact Or.inl rfl | exact Or.inr rfl | split)
  unfold digestBytesEq
  split <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem mmcsVerifyMultiG_implies_singleton_cap (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat}
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    ∃ r : DigestBytes, cap = .cons r .nil := by
  unfold mmcsVerifyMultiG at hok
  dsimp only at hok
  iterate 8 (split at hok; · cases hok)
  cases cap with
  | nil => cases hok
  | cons r cr =>
    cases cr with
    | nil => exact ⟨r, rfl⟩
    | cons _ _ => cases hok

/-- **Batched pruned MMCS verification soundness for arbitrary `G`**: mirrors
`CompressWrapSpec.mmcsVerifyMulti_sound`. -/
theorem mmcsVerifyMultiG_sound (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (hvIdx : ValidQueryIndices logMax indices)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    u64List3Len rows = bitListListLen indices ∧
    ∃ expected : DigestBytes,
      cap = .cons expected .nil ∧
      (∀ idxBits qRows, QueryPairMem idxBits qRows indices rows →
        (leafHashAtG G qRows lhs logMax).ok = 1 ∧
        MmcsPathValidG G logMax lhs
          { idx := bitsToNum idxBits, bits := idxBits, rows := qRows,
            digest := (leafHashAtG G qRows lhs logMax).digest }
          expected) ∧
      (∀ idx1 r1 idx2 r2,
        QueryPairMem idx1 r1 indices rows →
        QueryPairMem idx2 r2 indices rows →
        bitsToNum idx1 = bitsToNum idx2 →
        r1 = r2 ∧ (leafHashAtG G r1 lhs logMax).digest = (leafHashAtG G r2 lhs logMax).digest) := by
  unfold mmcsVerifyMultiG at hok
  by_cases hlen : u64List3Len rows ≠ bitListListLen indices
  · rw [ite_eq_left (bne_iff_ne.mpr hlen)] at hok; cases hok
  · have hlenEq : u64List3Len rows = bitListListLen indices := Classical.not_not.mp hlen
    rw [ite_eq_right (by rw [bne_iff_ne]; exact hlen)] at hok
    dsimp only at hok
    generalize hlEq : frontierLeavesG G indices rows lhs logMax = leavesRes at hok
    by_cases hl0 : leavesRes.ok = 0
    · simp [hl0] at hok
    · have hl1 : leavesRes.ok = 1 :=
        (hlEq ▸ frontierLeavesG_ok_zero_or_one G lhs logMax indices rows).resolve_left hl0
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hl0)] at hok
      generalize hsEq :
        frontierSortFuel (frontierLen leavesRes.nodes + 2) leavesRes.nodes = sortedRes at hok
      by_cases hs0 : sortedRes.ok = 0
      · simp [hs0] at hok
      · have hs1 : sortedRes.ok = 1 :=
          (hsEq ▸ frontierSortFuel_ok_zero_or_one _ _).resolve_left hs0
        rw [ite_eq_right (by rw [beq_iff_eq]; exact hs0)] at hok
        generalize hfEq : frontierFoldG G sortedRes.nodes proof lhs logMax = foldRes at hok
        by_cases hf0 : foldRes.ok = 0
        · simp [hf0] at hok
        · have hf1 : foldRes.ok = 1 :=
            (hfEq ▸ frontierFoldG_ok_zero_or_one G lhs _ _ _).resolve_left hf0
          rw [ite_eq_right (by rw [beq_iff_eq]; exact hf0)] at hok
          cases hpr : foldRes.proof with
          | cons _ _ => rw [hpr] at hok; cases hok
          | nil =>
            rw [hpr] at hok
            cases hfn : foldRes.nodes with
            | nil => rw [hfn] at hok; cases hok
            | cons root noMore =>
              rw [hfn] at hok
              cases noMore with
              | cons _ _ => cases hok
              | nil =>
                dsimp only at hok
                by_cases hidx : root.idx ≠ 0
                · rw [ite_eq_left (bne_iff_ne.mpr hidx)] at hok; cases hok
                · have hidx0 : root.idx = 0 := Classical.not_not.mp hidx
                  rw [ite_eq_right (by rw [bne_iff_ne]; exact hidx)] at hok
                  cases cap with
                  | nil => cases hok
                  | cons expected capRest =>
                    cases capRest with
                    | cons _ _ => cases hok
                    | nil =>
                      have hexp : expected = root.digest :=
                        (digestBytesEq_eq_one_iff expected root.digest).mp hok
                      have hleaves :=
                        frontierLeavesG_sound G lhs logMax indices rows hvIdx (hlEq.symm ▸ hl1)
                      rw [hlEq] at hleaves
                      have hsorted := frontierSortFuel_sound logMax (frontierLen leavesRes.nodes + 2)
                        leavesRes.nodes hleaves.1 (by omega) (hsEq.symm ▸ hs1)
                      rw [hsEq] at hsorted
                      have hfold := frontierFoldG_sound G lhs logMax sortedRes.nodes proof root
                        hsorted.1 hsorted.2.1 (hfEq.symm ▸ hf1) (hfEq.symm ▸ hfn) hidx0
                      refine ⟨hlenEq, expected, rfl, ?_, ?_⟩
                      · intro idxBits qRows hm
                        obtain ⟨hlok, hmem⟩ := hleaves.2 idxBits qRows hm
                        have hmemS : FrontierMem _ sortedRes.nodes := (hsorted.2.2 _).mpr hmem
                        exact ⟨hlok, hexp ▸ hfold _ hmemS⟩
                      · intro idx1 r1 idx2 r2 hm1 hm2 hidxEq
                        obtain ⟨_, hmem1⟩ := hleaves.2 idx1 r1 hm1
                        obtain ⟨_, hmem2⟩ := hleaves.2 idx2 r2 hm2
                        have hm1S := (hsorted.2.2 _).mpr hmem1
                        have hm2S := (hsorted.2.2 _).mpr hmem2
                        have huniq : ∀ xs : FrontierList, FrontierStrictlySorted xs →
                            ∀ a b, FrontierMem a xs → FrontierMem b xs → a.idx = b.idx → a = b := by
                          intro xs; induction xs with
                          | nil => intro _ _ _ h; cases h
                          | cons hd tl ih =>
                            intro hss a b ha hb hi
                            rcases ha with rfl | hat <;> rcases hb with rfl | hbt
                            · rfl
                            · have := frontierStrictlySorted_lt_of_mem hss hbt; omega
                            · have := frontierStrictlySorted_lt_of_mem hss hat; omega
                            · exact ih (frontierStrictlySorted_tail hss) a b hat hbt hi
                        have heqNode := huniq sortedRes.nodes hsorted.2.1 _ _ hm1S hm2S hidxEq
                        exact ⟨congrArg FrontierNode.rows heqNode,
                          congrArg FrontierNode.digest heqNode⟩

/-! ## Section 3: PCS / Multi-Arity FRI Structural & Soundness Lemmas -/

theorem verifyCommitMultiG_zero_or_one (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 0 ∨
        verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 1
  | .nil, .nil, _, _, _, _ => Or.inr rfl
  | .nil, .cons _ _, _, _, _, _ => Or.inl rfl
  | .cons _ _, .nil, _, _, _, _ => Or.inl rfl
  | .cons _ srest, .cons _ crest, _, _, _, maxLogArity => by
    unfold verifyCommitMultiG; dsimp only
    apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
    apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
    apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
    apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
    exact verifyCommitMultiG_zero_or_one G srest crest _ _ _ maxLogArity

theorem pcsFriVerifyG_zero_or_one (G : ByteOracleFn) (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (opening : FriProof) (s1c s2c qc prepCommit : DigestBytesList)
    (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) :
    pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
      prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 = 0 ∨
    pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
      prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 = 1 := by
  unfold pcsFriVerifyG
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  cases opening.inputOpenings with
  | nil => exact Or.inl rfl
  | cons _ r1 =>
    cases r1 with
    | nil => exact Or.inl rfl
    | cons _ r2 =>
      cases r2 with
      | nil => exact Or.inl rfl
      | cons _ _ =>
        dsimp only
        apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
        apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
        apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
        apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
        apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
        exact verifyCommitMultiG_zero_or_one G _ _ _ _ _ _

/-- Soundness postcondition of `pcsFriVerifyG`, mirroring `CompressWrapSpec.PcsFriAccepted`. -/
structure PcsFriAcceptedG (G : ByteOracleFn) (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) : Prop where
  commitPow_count :
    u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits
  commitOpen_count :
    commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits
  finalPoly_len : extGlListLen opening.finalPoly = 2 ^ logFinalPolyLen
  tensor_challenges_le_32 :
    let distinctHs := collectHeightsDesc logDegrees logBlowup .nil
    let maxW0 := roundMaxWidth stage1 0
    let maxW1 := roundMaxWidth stage2 maxW0
    let maxW2 := roundMaxWidth qOpened maxW1
    let maxW := match prepOpt with
      | .noPreprocessed => maxW2
      | .somePreprocessed pr => roundMaxWidth pr maxW2
    let maxOpen := maxOpeningsAcrossHeights distinctHs logBlowup logDegrees prepOpt prepIndices pinning 0
    tensorNumChallenges maxW + tensorNumChallenges maxOpen ≤ 32
  logGmax_le_32 :
    sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen) ≤ 32
  heights_fit : ∀ ld, natInList logDegrees ld = 1 →
    ld + logBlowup ≤
      sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen)
  commitPow_valid : PowWitnessesValid commitPowBits opening.commitPowWitnesses
  queryPow_canonical_ltP : glLtPBytes opening.queryPowWitness = 1
  queryPow_zero_canonical : queryPowBits = 0 → opening.queryPowWitness = u64Zero
  input_s1_cap_singleton : ∃ r, s1c = .cons r .nil
  input_s2_cap_singleton : ∃ r, s2c = .cons r .nil
  input_q_cap_singleton : ∃ r, qc = .cons r .nil
  raw_accepted : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
    s1c s2c qc prepCommit prepIndices logDegrees zeta
    logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1

/-- **PCS / FRI verification soundness for arbitrary `G`**: mirrors
`CompressWrapSpec.pcsFriVerify_sound`. -/
theorem pcsFriVerifyG_sound (G : ByteOracleFn) {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {opening : FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    PcsFriAcceptedG G postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 := by
  have hraw := hok
  unfold pcsFriVerifyG at hok
  dsimp only at hok
  by_cases hc1 : u64ListLen opening.commitPowWitnesses ≠ merkleCapListLen opening.commitPhaseCommits
  · rw [ite_eq_left (bne_iff_ne.mpr hc1)] at hok; cases hok
  · have hcw : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits :=
      Classical.not_not.mp hc1
    rw [ite_eq_right (by rw [bne_iff_ne]; exact hc1)] at hok
    obtain ⟨-, hok⟩ := ite_nat_zero_eq_one hok
    by_cases hc3 :
        commitStepListLen opening.commitPhaseOpenings ≠ merkleCapListLen opening.commitPhaseCommits
    · rw [ite_eq_left (bne_iff_ne.mpr hc3)] at hok; cases hok
    · have hco :
          commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits :=
        Classical.not_not.mp hc3
      rw [ite_eq_right (by rw [bne_iff_ne]; exact hc3)] at hok
      by_cases hc4 : extGlListLen opening.finalPoly ≠ pow2NatSmall logFinalPolyLen
      · rw [ite_eq_left (bne_iff_ne.mpr hc4)] at hok; cases hok
      · have hfp : extGlListLen opening.finalPoly = 2 ^ logFinalPolyLen := by
          rw [← pow2NatExact_eq, ← pow2NatSmall_eq_pow2NatExact]; exact Classical.not_not.mp hc4
        rw [ite_eq_right (by rw [bne_iff_ne]; exact hc4)] at hok
        obtain ⟨htc, hok⟩ := ite_nat_zero_eq_one hok
        generalize hcolEq : sampleExtNG G _ _ = colRes at hok
        by_cases hcol0 : colRes.ok = 0
        · simp [hcol0] at hok
        · rw [ite_eq_right (by rw [beq_iff_eq]; exact hcol0)] at hok
          generalize hopenEq : sampleExtNG G colRes.state _ = openRes at hok
          by_cases hopen0 : openRes.ok = 0
          · simp [hopen0] at hok
          · rw [ite_eq_right (by rw [beq_iff_eq]; exact hopen0)] at hok
            generalize hbetaEq : pcsBetasG G openRes.state.input opening.commitPhaseCommits
              opening.commitPowWitnesses commitPowBits = betaRes at hok
            by_cases hbeta0 : betaRes.ok = 0
            · simp [hbeta0] at hok
            · have hbeta1 : betaRes.ok = 1 :=
                (hbetaEq ▸ pcsBetasG_ok_zero_or_one G _ _ _ _).resolve_left hbeta0
              rw [ite_eq_right (by rw [beq_iff_eq]; exact hbeta0)] at hok
              generalize hqpwEq :
                pcsCheckWitnessG G _ opening.queryPowWitness queryPowBits = qpwRes at hok
              by_cases hqpw0 : qpwRes.ok = 0
              · simp [hqpw0] at hok
              · have hqpw1 : qpwRes.ok = 1 :=
                  (hqpwEq ▸ pcsCheckWitnessG_ok01 G _ _ _).resolve_left hqpw0
                rw [ite_eq_right (by rw [beq_iff_eq]; exact hqpw0)] at hok
                by_cases hgm : sumNatList (extractStepArities opening.commitPhaseOpenings) +
                    (logBlowup + logFinalPolyLen) ≥ 33
                · rw [ite_eq_left hgm] at hok; cases hok
                · rw [ite_eq_right hgm] at hok
                  by_cases hhf : heightsFit logDegrees logBlowup
                      (sumNatList (extractStepArities opening.commitPhaseOpenings) +
                        (logBlowup + logFinalPolyLen)) = 0
                  · simp [hhf] at hok
                  · have hhf1 := (heightsFit_zero_or_one_aux _ _ logDegrees).resolve_left hhf
                    rw [ite_eq_right (by rw [beq_iff_eq]; exact hhf)] at hok
                    cases hio : opening.inputOpenings with
                    | nil => rw [hio] at hok; cases hok
                    | cons boS1 io1 =>
                      cases io1 with
                      | nil => rw [hio] at hok; cases hok
                      | cons boS2 io2 =>
                        cases io2 with
                        | nil => rw [hio] at hok; cases hok
                        | cons boQ _ =>
                          rw [hio] at hok; dsimp only at hok
                          set logGmax := sumNatList (extractStepArities opening.commitPhaseOpenings) +
                            (logBlowup + logFinalPolyLen)
                          set hall := heightsAll logDegrees logBlowup
                          set indices := sampleQueryIndicesG G qpwRes.state numQueries logGmax
                          by_cases hs1 : mmcsVerifyMultiG G s1c boS1.openedValues hall indices
                              boS1.openingProof logGmax = 0
                          · simp [hs1] at hok
                          · have hs1_1 :=
                              (mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left hs1
                            rw [ite_eq_right (by rw [beq_iff_eq]; exact hs1)] at hok
                            by_cases hs2 : mmcsVerifyMultiG G s2c boS2.openedValues hall indices
                                boS2.openingProof logGmax = 0
                            · simp [hs2] at hok
                            · have hs2_1 :=
                                (mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left hs2
                              rw [ite_eq_right (by rw [beq_iff_eq]; exact hs2)] at hok
                              by_cases hsq : mmcsVerifyMultiG G qc boQ.openedValues hall indices
                                  boQ.openingProof logGmax = 0
                              · simp [hsq] at hok
                              · have hsq_1 :=
                                  (mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left hsq
                                have hpb := pcsBetasG_sound G _ _ _ _ (hbetaEq.symm ▸ hbeta1)
                                have hqp := pcsCheckWitnessG_sound G (hqpwEq.symm ▸ hqpw1)
                                exact ⟨hcw, hco, hfp,
                                  by cases prepOpt <;> (dsimp only at htc ⊢; omega),
                                  by omega,
                                  heightsFit_sound_aux _ _ _ hhf1, hpb.2.2,
                                  hqp.1, fun hb0 => (hqp.2.1 hb0).1,
                                  mmcsVerifyMultiG_implies_singleton_cap G hs1_1,
                                  mmcsVerifyMultiG_implies_singleton_cap G hs2_1,
                                  mmcsVerifyMultiG_implies_singleton_cap G hsq_1, hraw⟩

/-! ## Section 4: Fiat–Shamir, Shard, Batch, and Root `*_zero_or_one` & Core Extraction -/

theorem shardFiatShamirG_ok_zero_or_one (G : ByteOracleFn) (input : ByteList) (shard : Nat)
    (s2 q : DigestBytesList) (accs : ExtGlList) :
    (shardFiatShamirG G input shard s2 q accs).ok = 0 ∨
      (shardFiatShamirG G input shard s2 q accs).ok = 1 := by
  unfold shardFiatShamirG
  apply ite_proj_zero_or_one _ ShardFsOut.ok _ _ (Or.inl rfl)
  exact ite_proj_zero_or_one _ ShardFsOut.ok _ _ (Or.inl rfl) (Or.inr rfl)

theorem batchFiatShamirG_ok_zero_or_one (G : ByteOracleFn) (tLimbs : U64List)
    (prepCap : DigestBytesList) (headers : ShardHeaderList) (messages : BatchMessageList) :
    (batchFiatShamirG G tLimbs prepCap headers messages).ok = 0 ∨
      (batchFiatShamirG G tLimbs prepCap headers messages).ok = 1 := by
  unfold batchFiatShamirG
  apply ite_proj_zero_or_one _ BatchFsOut.ok _ _ (Or.inl rfl)
  exact ite_proj_zero_or_one _ BatchFsOut.ok _ _ (Or.inl rfl) (Or.inr rfl)

theorem pinnedFiatShamirG_ok_zero_or_one (G : ByteOracleFn) (tLimbs : U64List)
    (prepCap : DigestBytesList) (headers : ShardHeaderList) (messages : BatchMessageList)
    (pinned : OpenedRound) :
    (pinnedFiatShamirG G tLimbs prepCap headers messages pinned).ok = 0 ∨
      (pinnedFiatShamirG G tLimbs prepCap headers messages pinned).ok = 1 := by
  unfold pinnedFiatShamirG
  apply ite_proj_zero_or_one _ BatchChOut.ok _ _ (Or.inl rfl)
  apply ite_proj_zero_or_one _ BatchChOut.ok _ _ (Or.inl rfl)
  exact ite_proj_zero_or_one _ BatchChOut.ok _ _ (Or.inl rfl) (Or.inr rfl)

theorem batchChallengesG_ok_zero_or_one (G : ByteOracleFn) (sys : SysKey)
    (headers : ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    (batchChallengesG G sys headers messages pinned).ok = 0 ∨
      (batchChallengesG G sys headers messages pinned).ok = 1 := by
  unfold batchChallengesG
  dsimp only
  split
  · split
    · exact Or.inl rfl
    · exact pinnedFiatShamirG_ok_zero_or_one G _ _ _ _ _
  · split
    · exact Or.inl rfl
    · exact batchFiatShamirG_ok_zero_or_one G _ _ _ _

theorem verifyShardWithFloorG_ok_zero_or_one (G : ByteOracleFn) (ef : Nat) (sys : SysKey)
    (header : ShardHeader) (shard : Nat) (proof : ShardProof) (input : ByteList)
    (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    (verifyShardWithFloorG G ef sys header shard proof input lch fch z0 pins).ok = 0 ∨
      (verifyShardWithFloorG G ef sys header shard proof input lch fch z0 pins).ok = 1 := by
  unfold verifyShardWithFloorG
  repeat apply ite_proj_zero_or_one _ VerifyShardOut.ok _ _ (Or.inl rfl)
  exact Or.inr rfl

theorem verifyShardG_ok_zero_or_one (G : ByteOracleFn) (sys : SysKey)
    (header : ShardHeader) (shard : Nat) (proof : ShardProof) (input : ByteList)
    (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    (verifyShardG G sys header shard proof input lch fch z0 pins).ok = 0 ∨
      (verifyShardG G sys header shard proof input lch fch z0 pins).ok = 1 :=
  verifyShardWithFloorG_ok_zero_or_one G 1 sys header shard proof input lch fch z0 pins

theorem verifyShardsWithFloorG_ok_zero_or_one (G : ByteOracleFn) (ef : Nat) (sys : SysKey) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G ef sys headers proofs pinned shard input lch fch z0 acc).ok = 0 ∨
        (verifyShardsWithFloorG G ef sys headers proofs pinned shard input lch fch z0 acc).ok = 1
  | .nil, .nil, _, _, _, _, _, _, _ => Or.inr rfl
  | .nil, .cons _ _, _, _, _, _, _, _, _ => Or.inl rfl
  | .cons _ _, .nil, _, _, _, _, _, _, _ => Or.inl rfl
  | .cons _ hrest, .cons _ prest, _, shard, input, lch, fch, z0, _ => by
    unfold verifyShardsWithFloorG; dsimp only
    exact ite_proj_zero_or_one _ VerifyShardOut.ok _ _ (Or.inl rfl)
      (verifyShardsWithFloorG_ok_zero_or_one G ef sys hrest prest _ (shard + 1) input lch fch z0 _)

theorem verifyShardsG_ok_zero_or_one (G : ByteOracleFn) (sys : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
    (input : ByteList) (lch fch z0 acc : ExtGl) :
    (verifyShardsG G sys headers proofs pinned shard input lch fch z0 acc).ok = 0 ∨
      (verifyShardsG G sys headers proofs pinned shard input lch fch z0 acc).ok = 1 :=
  verifyShardsWithFloorG_ok_zero_or_one G 1 sys headers proofs pinned shard input lch fch z0 acc

theorem verifyBatchWithFloorG_ok_zero_or_one (G : ByteOracleFn) (ef : Nat) (sys : SysKey)
    (batch : BatchProof) :
    (verifyBatchWithFloorG G ef sys batch).ok = 0 ∨
      (verifyBatchWithFloorG G ef sys batch).ok = 1 := by
  unfold verifyBatchWithFloorG
  repeat apply ite_proj_zero_or_one _ VerifyBatchOut.ok _ _ (Or.inl rfl)
  exact Or.inr rfl

theorem verifyBatchG_ok_zero_or_one (G : ByteOracleFn) (sys : SysKey) (batch : BatchProof) :
    (verifyBatchG G sys batch).ok = 0 ∨ (verifyBatchG G sys batch).ok = 1 :=
  verifyBatchWithFloorG_ok_zero_or_one G 1 sys batch

theorem verifyRootBytesWithFloorG_zero_or_one (G : ByteOracleFn) (ef : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes = 0 ∨
    verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes = 1 := by
  unfold verifyRootBytesWithFloorG
  repeat apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  exact assertSameClaims_zero_or_one_aux _ _

theorem verifyRootBytesG_zero_or_one (G : ByteOracleFn)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes = 0 ∨
    verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes = 1 :=
  verifyRootBytesWithFloorG_zero_or_one G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
    keyBytes claimsBytes proofBytes

theorem verifyShardWithFloorG_lastAcc_eq (G : ByteOracleFn) {ef : Nat} {sys : SysKey}
    {header : ShardHeader} {shard : Nat} {proof : ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G ef sys header shard proof input lch fch z0 pins).ok = 1) :
    (verifyShardWithFloorG G ef sys header shard proof input lch fch z0 pins).lastAcc =
      lastAcc proof.intermediateAccs := by
  unfold verifyShardWithFloorG at hok ⊢
  repeat (first | exact rfl | (apply ite_verifyShard_lastAcc hok; intro hok))

/-- Pure (non-`ExtGL`) verification postcondition for a single production shard
(`verifyShardG`), mirroring `CompressWrapSpec.ShardCoreAccepted`. -/
structure ShardCoreAcceptedG (G : ByteOracleFn) (sys : SysKey) (header : ShardHeader)
    (shard : Nat) (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl)
    (pins : ExtGlListList) : Prop where
  capHeight_zero : sys.params.capHeight = 0
  maxLogArity_bounds : 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3
  securityFloor : SecurityFloorHolds sys.params
  numCircuits_pos : extGlListLen proof.intermediateAccs ≠ 0
  active_bits : AllBits proof.active
  logDegrees_ok : AllLogDegreesLe32 proof.logDegrees
  active_match : header.active = proof.active
  stage1_match : header.stage1 = proof.commitments.stage1
  logDegrees_match : header.logDegrees = proof.logDegrees
  active_len : natListLen proof.active = sysCircuitListLen sys.circuits
  countOnes_match : countOnes proof.active = natListLen proof.logDegrees
  prep_presence_match :
    (sys.prepCommit = .noCommit ∧ proof.preprocessedOpened = .noPreprocessed) ∨
    (∃ c p, sys.prepCommit = .someCommit c ∧ proof.preprocessedOpened = .somePreprocessed p)
  fs_ok : (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
            proof.intermediateAccs).ok = 1
  zeta_not_zero : extIsZero (shardFiatShamirG G input shard proof.commitments.stage2
    proof.commitments.quotient proof.intermediateAccs).zeta ≠ 1
  claimsAcc_ok : (claimsAcc extZero header.claims lch fch).ok = 1
  ood_ok :
    let ac := selectActiveCircuits sys.circuits proof.active
    let ap := selectActivePrep sys.prepIndices proof.active
    let fs := shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs
    let acc0Res := claimsAcc extZero header.claims lch fch
    oodLoop ac.circuits ap.prepIndices proof.logDegrees proof.intermediateAccs
      proof.stage1Opened proof.stage2Opened proof.preprocessedOpened proof.quotientOpened
      acc0Res.lastAcc lch fch fs.alpha fs.zeta = 1
  pinned_openings_ok :
    (pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
      (selectActiveCircuits sys.circuits proof.active).circuits
      (selectActivePrep sys.prepIndices proof.active).prepIndices pins
      proof.stage1Opened proof.preprocessedOpened).ok = 1
  pcs_accepted :
    let ac := selectActiveCircuits sys.circuits proof.active
    let ap := selectActivePrep sys.prepIndices proof.active
    let fs := shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs
    let po := pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
      ac.circuits ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
    PcsFriAcceptedG G fs.postZetaInput po.stage1 proof.stage2Opened
      proof.quotientOpened po.prepOpt proof.openingProof
      proof.commitments.stage1 proof.commitments.stage2 proof.commitments.quotient
      (optCommitCap sys.prepCommit) ap.prepIndices proof.logDegrees fs.zeta
      sys.params.logBlowup sys.params.logFinalPolyLen sys.params.maxLogArity
      sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits
      sys.params.pinning z0
  lastAcc_eq :
    (verifyShardG G sys header shard proof input lch fch z0 pins).lastAcc =
      lastAcc proof.intermediateAccs

/-- Pure (non-`ExtGL`) single-shard soundness for arbitrary `G`, mirroring
`CompressWrapSpec.verifyShard_core_sound`. -/
theorem verifyShardG_core_sound (G : ByteOracleFn) {sys : SysKey} {header : ShardHeader}
    {shard : Nat} {proof : ShardProof} {input : ByteList} {lch fch z0 : ExtGl}
    {pins : ExtGlListList}
    (hok : (verifyShardG G sys header shard proof input lch fch z0 pins).ok = 1) :
    ShardCoreAcceptedG G sys header shard proof input lch fch z0 pins := by
  have hlastEq : (verifyShardG G sys header shard proof input lch fch z0 pins).lastAcc =
      lastAcc proof.intermediateAccs := verifyShardWithFloorG_lastAcc_eq G hok
  unfold verifyShardG verifyShardWithFloorG at hok
  obtain ⟨hcap, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨har, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨_, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hfl, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hnc, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨_, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨_, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨_, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hbits, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨halen, hok⟩ := ite_verifyShard_ok hok
  generalize hac : selectActiveCircuits sys.circuits proof.active = ac at hok
  generalize hap : selectActivePrep sys.prepIndices proof.active = ap at hok
  obtain ⟨_, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨_, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hactEq, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hs1Eq, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hldEq, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hldOk, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hco, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hpm, hok⟩ := ite_verifyShard_ok hok
  generalize hfs : shardFiatShamirG G input shard proof.commitments.stage2
    proof.commitments.quotient proof.intermediateAccs = fs at hok
  obtain ⟨hfsRaw, hok⟩ := ite_verifyShard_ok hok
  generalize hacc0 : claimsAcc extZero header.claims lch fch = acc0Res at hok
  obtain ⟨hacc0Ok, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hood, hok⟩ := ite_verifyShard_ok hok
  generalize hpo : pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
    ac.circuits ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened = po at hok
  obtain ⟨hpoRaw, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hpcs, _⟩ := ite_verifyShard_ok hok
  have hfl1 : checkSecurityFloor sys.params = 1 := by
    simp only [bne_iff_ne, beq_iff_eq, Bool.and_eq_true, not_and] at hfl
    exact (checkSecurityFloor_zero_or_one sys.params).resolve_left (hfl (by decide))
  have hpo1 : po.ok = 1 := by
    have h01 := pinnedOpenings_ok_zero_or_one sys.params.pinning z0 proof.logDegrees
      sys.params.logBlowup ac.circuits ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
    rw [hpo] at h01
    exact h01.resolve_left (by simpa [beq_iff_eq] using hpoRaw)
  have hfsOk : fs.ok ≠ 0 ∧ extIsZero fs.zeta ≠ 1 := by
    simpa [Bool.or_eq_true, beq_iff_eq, not_or] using hfsRaw
  have hfs1 : fs.ok = 1 := by
    have h01 := shardFiatShamirG_ok_zero_or_one G input shard
      proof.commitments.stage2 proof.commitments.quotient proof.intermediateAccs
    rw [hfs] at h01
    exact h01.resolve_left hfsOk.1
  have hacc0_1 : acc0Res.ok = 1 := by
    have h01 := claimsAcc_ok_zero_or_one extZero header.claims lch fch
    rw [hacc0] at h01
    exact h01.resolve_left (by simpa [beq_iff_eq] using hacc0Ok)
  have hood1 : oodLoop ac.circuits ap.prepIndices proof.logDegrees
      proof.intermediateAccs proof.stage1Opened proof.stage2Opened
      proof.preprocessedOpened proof.quotientOpened
      acc0Res.lastAcc lch fch fs.alpha fs.zeta = 1 :=
    (oodLoop_zero_or_one _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left
      (by simpa [beq_iff_eq] using hood)
  have hpcs1 : pcsFriVerifyG G fs.postZetaInput po.stage1
      proof.stage2Opened proof.quotientOpened po.prepOpt
      proof.openingProof proof.commitments.stage1 proof.commitments.stage2
      proof.commitments.quotient (optCommitCap sys.prepCommit)
      ap.prepIndices proof.logDegrees fs.zeta sys.params.logBlowup
      sys.params.logFinalPolyLen sys.params.maxLogArity
      sys.params.numQueries sys.params.commitPowBits
      sys.params.queryPowBits sys.params.pinning z0 = 1 :=
    (pcsFriVerifyG_zero_or_one G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left
      (by simpa [beq_iff_eq] using hpcs)
  exact
    { capHeight_zero := by simpa [bne_iff_ne] using hcap
      maxLogArity_bounds := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at har; omega
      securityFloor := checkSecurityFloor_sound hfl1
      numCircuits_pos := by simpa [beq_iff_eq] using hnc
      active_bits := assertBits_sound proof.active
        ((assertBits_zero_or_one proof.active).resolve_left (by simpa [beq_iff_eq] using hbits))
      logDegrees_ok := assertLogDegreesOk_sound proof.logDegrees
        ((assertLogDegreesOk_zero_or_one _).resolve_left (by simpa [beq_iff_eq] using hldOk))
      active_match := (assertSameNatList_eq_one_iff _ _).mp
        ((assertSameNatList_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hactEq))
      stage1_match := (assertSameCap_eq_one_iff _ _).mp
        ((assertSameCap_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hs1Eq))
      logDegrees_match := (assertSameNatList_eq_one_iff _ _).mp
        ((assertSameNatList_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hldEq))
      active_len := by simpa [bne_iff_ne] using halen
      countOnes_match := by simpa [bne_iff_ne] using hco
      prep_presence_match := by
        cases hpc : sys.prepCommit <;> cases hpo' : proof.preprocessedOpened
        · exact Or.inl ⟨rfl, rfl⟩
        · simp [hpc, hpo'] at hpm
        · simp [hpc, hpo'] at hpm
        · exact Or.inr ⟨_, _, rfl, rfl⟩
      fs_ok := by rw [hfs]; exact hfs1
      zeta_not_zero := by rw [hfs]; exact hfsOk.2
      claimsAcc_ok := by rw [hacc0]; exact hacc0_1
      ood_ok := by dsimp only; rw [hac, hap, hfs, hacc0]; exact hood1
      pinned_openings_ok := by rw [hac, hap, hpo]; exact hpo1
      pcs_accepted := by dsimp only; rw [hac, hap, hfs, hpo]; exact pcsFriVerifyG_sound G hpcs1
      lastAcc_eq := hlastEq }

/-- Claims-extraction lemma for an accepted `verifyBatchWithFloorG`. -/
theorem verifyBatchWithFloorG_claims_eq (G : ByteOracleFn) {ef : Nat} {sys : SysKey}
    {batch : BatchProof}
    (hok : (verifyBatchWithFloorG G ef sys batch).ok = 1) :
    (verifyBatchWithFloorG G ef sys batch).claims = batchClaims batch.headers := by
  unfold verifyBatchWithFloorG at hok ⊢
  repeat (first | exact rfl | (apply ite_verifyBatch_claims hok; intro hok))

/-- Claims-extraction lemma for an accepted `verifyBatchG`, mirroring
`CompressWrapSpec.verifyBatch_claims_eq`. -/
theorem verifyBatchG_claims_eq (G : ByteOracleFn) {sys : SysKey} {batch : BatchProof}
    (hok : (verifyBatchG G sys batch).ok = 1) :
    (verifyBatchG G sys batch).claims = batchClaims batch.headers :=
  verifyBatchWithFloorG_claims_eq G hok

/-! ## Section 5: Production `CompressWrapSpec` Soundness for Arbitrary `G` -/

/-- Complete verification postcondition for a single production shard (`verifyShardG`), mirroring
`CompressWrapSpec.ShardAccepted`. -/
structure ShardAcceptedG (G : ByteOracleFn) (sys : SysKey) (header : ShardHeader) (shard : Nat)
    (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) : Prop where
  capHeight_zero : sys.params.capHeight = 0
  maxLogArity_bounds : 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3
  securityFloor : SecurityFloorHolds sys.params
  numCircuits_pos : extGlListLen proof.intermediateAccs ≠ 0
  active_bits : AllBits proof.active
  logDegrees_ok : AllLogDegreesLe32 proof.logDegrees
  active_match : header.active = proof.active
  stage1_match : header.stage1 = proof.commitments.stage1
  logDegrees_match : header.logDegrees = proof.logDegrees
  active_len : natListLen proof.active = sysCircuitListLen sys.circuits
  countOnes_match : countOnes proof.active = natListLen proof.logDegrees
  prep_presence_match :
    (sys.prepCommit = .noCommit ∧ proof.preprocessedOpened = .noPreprocessed) ∨
    (∃ c p, sys.prepCommit = .someCommit c ∧ proof.preprocessedOpened = .somePreprocessed p)
  fs_ok : (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
            proof.intermediateAccs).ok = 1
  zeta_nonzero : extGlToExtGL (shardFiatShamirG G input shard proof.commitments.stage2
    proof.commitments.quotient proof.intermediateAccs).zeta ≠
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero
  claimsAcc_ok : (claimsAcc extZero header.claims lch fch).ok = 1
  ood_valid :
    let ac := selectActiveCircuits sys.circuits proof.active
    let ap := selectActivePrep sys.prepIndices proof.active
    let fs := shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs
    let acc0Res := claimsAcc extZero header.claims lch fch
    OodLoopValid ac.circuits ap.prepIndices proof.logDegrees proof.intermediateAccs
      proof.stage1Opened proof.stage2Opened proof.preprocessedOpened proof.quotientOpened
      acc0Res.lastAcc lch fch fs.alpha fs.zeta
  pinned_openings_ok :
    (pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
      (selectActiveCircuits sys.circuits proof.active).circuits
      (selectActivePrep sys.prepIndices proof.active).prepIndices pins
      proof.stage1Opened proof.preprocessedOpened).ok = 1
  pcs_accepted :
    let ac := selectActiveCircuits sys.circuits proof.active
    let ap := selectActivePrep sys.prepIndices proof.active
    let fs := shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs
    let po := pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
      ac.circuits ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
    PcsFriAcceptedG G fs.postZetaInput po.stage1 proof.stage2Opened
      proof.quotientOpened po.prepOpt proof.openingProof
      proof.commitments.stage1 proof.commitments.stage2 proof.commitments.quotient
      (optCommitCap sys.prepCommit) ap.prepIndices proof.logDegrees fs.zeta
      sys.params.logBlowup sys.params.logFinalPolyLen sys.params.maxLogArity
      sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits
      sys.params.pinning z0
  lastAcc_eq :
    (verifyShardG G sys header shard proof input lch fch z0 pins).lastAcc =
      lastAcc proof.intermediateAccs

/-- Single-shard soundness for arbitrary `G`, mirroring `CompressWrapSpec.verifyShard_sound`. -/
theorem verifyShardG_sound (G : ByteOracleFn) {sys : SysKey} {header : ShardHeader} {shard : Nat}
    {proof : ShardProof} {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardG G sys header shard proof input lch fch z0 pins).ok = 1) :
    ShardAcceptedG G sys header shard proof input lch fch z0 pins := by
  have hc := verifyShardG_core_sound G hok
  exact
    { capHeight_zero := hc.capHeight_zero
      maxLogArity_bounds := hc.maxLogArity_bounds
      securityFloor := hc.securityFloor
      numCircuits_pos := hc.numCircuits_pos
      active_bits := hc.active_bits
      logDegrees_ok := hc.logDegrees_ok
      active_match := hc.active_match
      stage1_match := hc.stage1_match
      logDegrees_match := hc.logDegrees_match
      active_len := hc.active_len
      countOnes_match := hc.countOnes_match
      prep_presence_match := hc.prep_presence_match
      fs_ok := hc.fs_ok
      zeta_nonzero := fun hz => hc.zeta_not_zero ((extGlToExtGL_isZero_iff _).mpr hz)
      claimsAcc_ok := hc.claimsAcc_ok
      ood_valid := oodLoop_sound _ _ _ _ _ _ _ _ _ _ _ _ _ hc.ood_ok
      pinned_openings_ok := hc.pinned_openings_ok
      pcs_accepted := hc.pcs_accepted
      lastAcc_eq := hc.lastAcc_eq }

/-- Every `(header, proof)` pair in `(headers, proofs)` passes `ShardAcceptedG G`, mirroring
`CompressWrapSpec.ShardsAllAccepted`. -/
def ShardsAllAcceptedG (G : ByteOracleFn) (sys : SysKey) :
    ShardHeaderList → ShardProofList → OpenedRound → Nat → ByteList → ExtGl → ExtGl → ExtGl → Prop
  | .nil, .nil, _, _, _, _, _, _ => True
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0 =>
    ShardAcceptedG G sys h shard p input lch fch z0 (nextPins pinned) ∧
    ShardsAllAcceptedG G sys hrest prest (restPins pinned) (shard + 1) input lch fch z0
  | _, _, _, _, _, _, _, _ => False

theorem verifyShardsG_sound (G : ByteOracleFn) (sys : SysKey) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsG G sys headers proofs pinned shard input lch fch z0 acc).ok = 1 →
      ShardsAllAcceptedG G sys headers proofs pinned shard input lch fch z0 ∧
      (verifyShardsG G sys headers proofs pinned shard input lch fch z0 acc).lastAcc =
        foldShardAccs acc proofs
  | .nil, .nil, _, _, _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | .nil, .cons _ _, _, _, _, _, _, _, _, hok => by
    simp [verifyShardsG, verifyShardsWithFloorG] at hok
  | .cons _ _, .nil, _, _, _, _, _, _, _, hok => by
    simp [verifyShardsG, verifyShardsWithFloorG] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hok => by
    unfold verifyShardsG verifyShardsWithFloorG at hok ⊢
    dsimp only at hok ⊢
    by_cases hr0 :
        (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 (nextPins pinned)).ok = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hr0)] at hok; cases hok
    · have hr1 : (verifyShardG G sys h shard p input lch fch z0 (nextPins pinned)).ok = 1 :=
        (verifyShardWithFloorG_ok_zero_or_one G 1 sys h shard p input lch fch z0
          (nextPins pinned)).resolve_left hr0
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok ⊢
      have hsa := verifyShardG_sound G hr1
      obtain ⟨hrestAcc, hrestLast⟩ := verifyShardsG_sound G sys hrest prest (restPins pinned)
        (shard + 1) input lch fch z0
        (extAdd acc
          (verifyShardWithFloorG G 1 sys h shard p input lch fch z0 (nextPins pinned)).lastAcc) hok
      refine ⟨⟨hsa, hrestAcc⟩, ?_⟩
      unfold verifyShardsG at hrestLast
      rw [hrestLast]
      have hl : (verifyShardWithFloorG G 1 sys h shard p input lch fch z0
          (nextPins pinned)).lastAcc = lastAcc p.intermediateAccs := hsa.lastAcc_eq
      rw [hl]; rfl

/-- Complete verification postcondition for a production multi-shard batch (`verifyBatchG`),
mirroring `CompressWrapSpec.BatchAccepted`. -/
structure BatchAcceptedG (G : ByteOracleFn) (sys : SysKey) (batch : BatchProof) : Prop where
  numShards_bounds : 1 ≤ shardHeaderListLen batch.headers ∧ shardHeaderListLen batch.headers ≤ 65536
  proofs_len_match : shardProofListLen batch.proofs = shardHeaderListLen batch.headers
  capHeight_zero : sys.params.capHeight = 0
  maxLogArity_bounds : 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3
  securityFloor : SecurityFloorHolds sys.params
  lookups_bounded : LookupsBounded sys.circuits
  batchRows_bounded :
    totalBatchWeightedRows (circuitRowWeights sys.circuits) batch.headers ≤ maxBatchRows
  row_budget_ok : rowBudgetOk sys batch.headers = 1
  memseg_pairs_valid : MemsegPairsValid u64Zero u64Zero 0 batch.messages
  no_forbidden_memseg : assertNoForbiddenMemseg sys.circuits = 1
  closure_widths_valid : ClosureWidthsValid (systemRomWidths sys.circuits) batch.messages
  closure_pairs_bounded :
    batchMessagePairCount batch.messages ≤
      shardHeaderListLen batch.headers * natListLen (systemRomWidths sys.circuits)
  batchFs_ok :
    (batchChallengesG G sys batch.headers batch.messages batch.pinned).ok = 1
  messagesAcc_ok :
    let bfs := batchChallengesG G sys batch.headers batch.messages batch.pinned
    (messagesAcc extZero batch.messages bfs.lch bfs.fch).ok = 1
  shards_accepted :
    let bfs := batchChallengesG G sys batch.headers batch.messages batch.pinned
    ShardsAllAcceptedG G sys batch.headers batch.proofs batch.pinned 0 bfs.input bfs.lch bfs.fch bfs.z0
  logup_global_closure :
    let bfs := batchChallengesG G sys batch.headers batch.messages batch.pinned
    let mAcc := messagesAcc extZero batch.messages bfs.lch bfs.fch
    extGlToExtGL (foldShardAccs mAcc.lastAcc batch.proofs) =
      IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero
  claims_eq : (verifyBatchG G sys batch).claims = batchClaims batch.headers

/-- **Production multi-shard batch soundness for arbitrary `G`**, mirroring
`CompressWrapSpec.verifyBatch_sound`. -/
theorem verifyBatchG_sound (G : ByteOracleFn) {sys : SysKey} {batch : BatchProof}
    (hok : (verifyBatchG G sys batch).ok = 1) :
    BatchAcceptedG G sys batch := by
  have hclaimsEq : (verifyBatchG G sys batch).claims = batchClaims batch.headers :=
    verifyBatchG_claims_eq G hok
  unfold verifyBatchG verifyBatchWithFloorG at hok
  dsimp only at hok
  obtain ⟨hns, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hplen, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hlk, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨_, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hbr, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hadm, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hcp, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hfm, hok⟩ := ite_verifyBatch_ok hok
  generalize hcw :
    assertClosureWidthsLoop batch.messages (systemRomWidths sys.circuits) 0 = cw at hok
  obtain ⟨hcwRaw, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨_, hok⟩ := ite_verifyBatch_ok hok
  generalize hbfs : batchChallengesG G sys batch.headers batch.messages batch.pinned = bfs at hok
  obtain ⟨hbfsOk, hok⟩ := ite_verifyBatch_ok hok
  generalize hmAcc : messagesAcc extZero batch.messages bfs.lch bfs.fch = mAcc at hok
  obtain ⟨hmAccOk, hok⟩ := ite_verifyBatch_ok hok
  generalize htot : verifyShardsWithFloorG G 1 sys batch.headers batch.proofs batch.pinned 0
    bfs.input bfs.lch bfs.fch bfs.z0 mAcc.lastAcc = total at hok
  obtain ⟨htotRaw, _⟩ := ite_verifyBatch_ok hok
  have hnsB : 1 ≤ shardHeaderListLen batch.headers ∧ shardHeaderListLen batch.headers ≤ 65536 := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hns; omega
  have hplenEq : shardProofListLen batch.proofs = shardHeaderListLen batch.headers := by
    simpa [bne_iff_ne] using hplen
  have hcwOk : cw.fst ≠ 0 ∧
      ¬ cw.snd > shardHeaderListLen batch.headers * natListLen (systemRomWidths sys.circuits) := by
    simpa [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] using hcwRaw
  have hcw1 : cw.fst = 1 := by
    have h01 := assertClosureWidthsLoop_fst_zero_or_one (systemRomWidths sys.circuits)
      batch.messages 0
    rw [hcw] at h01
    exact h01.resolve_left hcwOk.1
  obtain ⟨hcwValid, hcwCnt⟩ := assertClosureWidthsLoop_sound (systemRomWidths sys.circuits)
    batch.messages 0 (by rw [hcw]; exact hcw1)
  rw [hcw, Nat.zero_add] at hcwCnt
  have hbfs1 : bfs.ok = 1 := by
    have h01 := batchChallengesG_ok_zero_or_one G sys batch.headers batch.messages batch.pinned
    rw [hbfs] at h01
    exact h01.resolve_left (by simpa [beq_iff_eq] using hbfsOk)
  have hmAcc1 : mAcc.ok = 1 := by
    have h01 := messagesAcc_ok_zero_or_one extZero batch.messages bfs.lch bfs.fch
    rw [hmAcc] at h01
    exact h01.resolve_left (by simpa [beq_iff_eq] using hmAccOk)
  have htotOk : total.ok ≠ 0 ∧ extIsZero total.lastAcc ≠ 0 := by
    simpa [Bool.or_eq_true, beq_iff_eq, not_or] using htotRaw
  have htot1 : total.ok = 1 := by
    have h01 := verifyShardsWithFloorG_ok_zero_or_one G 1 sys batch.headers batch.proofs
      batch.pinned 0 bfs.input bfs.lch bfs.fch bfs.z0 mAcc.lastAcc
    rw [htot] at h01
    exact h01.resolve_left htotOk.1
  have hzero1 : extIsZero total.lastAcc = 1 :=
    (extIsZero_zero_or_one_aux total.lastAcc).resolve_left htotOk.2
  obtain ⟨hShards, hLastEq⟩ := verifyShardsG_sound G sys batch.headers batch.proofs batch.pinned 0
    bfs.input bfs.lch bfs.fch bfs.z0 mAcc.lastAcc
    (by change (verifyShardsWithFloorG G 1 _ _ _ _ _ _ _ _ _ _).ok = 1; rw [htot]; exact htot1)
  have htotLast : total.lastAcc = foldShardAccs mAcc.lastAcc batch.proofs := by
    rw [← htot]; exact hLastEq
  have hfirst : sys.params.capHeight = 0 ∧
      (1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3) ∧
      SecurityFloorHolds sys.params := by
    cases hh : batch.headers with
    | nil => simp [hh, shardHeaderListLen] at hnsB
    | cons _ _ =>
      cases hp : batch.proofs with
      | nil => simp [hh, hp, shardHeaderListLen, shardProofListLen] at hplenEq; omega
      | cons _ _ =>
        rw [hh, hp] at hShards
        exact ⟨hShards.1.capHeight_zero, hShards.1.maxLogArity_bounds, hShards.1.securityFloor⟩
  exact
    { numShards_bounds := hnsB
      proofs_len_match := hplenEq
      capHeight_zero := hfirst.1
      maxLogArity_bounds := hfirst.2.1
      securityFloor := hfirst.2.2
      lookups_bounded := lookupsCountOk_sound sys.circuits
        ((lookupsCountOk_zero_or_one sys.circuits).resolve_left (by simpa [beq_iff_eq] using hlk))
      batchRows_bounded := by
        simpa using batchRowsOk_sound (circuitRowWeights sys.circuits) batch.headers 0
          (Nat.zero_le _) ((batchRowsOk_zero_or_one _ _ _).resolve_left
            (by simpa [beq_iff_eq] using hbr))
      row_budget_ok := (rowBudgetOk_zero_or_one sys _).resolve_left
        (by unfold rowBudgetOk; simpa [beq_iff_eq] using hadm)
      memseg_pairs_valid := assertClosurePairs_sound batch.messages u64Zero u64Zero 0
        ((assertClosurePairs_zero_or_one _ _ _ _).resolve_left (by simpa [beq_iff_eq] using hcp))
      no_forbidden_memseg := (assertNoForbiddenMemseg_zero_or_one sys.circuits).resolve_left
        (by simpa [beq_iff_eq] using hfm)
      closure_widths_valid := hcwValid
      closure_pairs_bounded := by rw [← hcwCnt]; omega
      batchFs_ok := by rw [hbfs]; exact hbfs1
      messagesAcc_ok := by dsimp only; rw [hbfs, hmAcc]; exact hmAcc1
      shards_accepted := by dsimp only; rw [hbfs]; exact hShards
      logup_global_closure := by
        dsimp only
        rw [hbfs, hmAcc, ← htotLast]
        exact (extGlToExtGL_isZero_iff total.lastAcc).mp hzero1
      claims_eq := hclaimsEq }

/-- Pure postcondition of `verifyRootBytesG`, mirroring `CompressWrapSpec.CompressWrapAccepted`. -/
structure CompressWrapAcceptedG (G : ByteOracleFn)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Prop where
  reserved_zero : r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 0 ∧ r5 = 0 ∧ r6 = 0 ∧ r7 = 0
  valid_keyBytes : ValidBytes keyBytes
  valid_claimsBytes : ValidBytes claimsBytes
  valid_proofBytes : ValidBytes proofBytes
  keyBytes_len_le : byteListLen keyBytes ≤ 1024 * 2 ^ 64
  claimsBytes_len_le : byteListLen claimsBytes ≤ 1024 * 2 ^ 64
  statement_digest_eq :
    computeStatementDigest keyBytes claimsBytes =
      { w0 := s0, w1 := s1, w2 := s2, w3 := s3, w4 := s4, w5 := s5, w6 := s6, w7 := s7 }
  statement_words_eq_pure :
    [s0, s1, s2, s3, s4, s5, s6, s7] =
      Ix.Cert.AiurCompression.rootStatementWords
        (Blake3.Pure.digest (byteListToUInt8List keyBytes))
        (byteListToUInt8List claimsBytes)
  statement_words_lt : ∀ w ∈ [s0, s1, s2, s3, s4, s5, s6, s7], w < 2 ^ 32
  sys_ok : (readSystem keyBytes).ok = 1
  sys_rest_nil : (readSystem keyBytes).rest = .nil
  sys_header_pin :
    (readU16LE keyBytes).val = 7 ∧
    (readU16LE (readU16LE keyBytes).rest).val = 3 ∧
    (readU16LE (readU16LE (readU16LE keyBytes).rest).rest).val = 1
  sys_wf : SysKeyWellFormed (readSystem keyBytes).val
  sys_no_trailing :
    ∀ extra : ByteList, extra ≠ .nil → (readSystem (byteListAppend keyBytes extra)).ok = 0
  claims_ok : (readClaims claimsBytes).ok = 1
  claims_rest_nil : (readClaims claimsBytes).rest = .nil
  claims_canonical : CanonicalClaims (readClaims claimsBytes).val
  claims_no_trailing :
    ∀ extra : ByteList, extra ≠ .nil → (readClaims (byteListAppend claimsBytes extra)).ok = 0
  batch_ok : (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).ok = 1
  batch_rest_nil : (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).rest = .nil
  batch_wf :
    BatchProofDecodedWellFormed (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val
  batch_no_trailing :
    ∀ extra : ByteList, extra ≠ .nil →
      (readBatchProof (readSystem keyBytes).val.params.pinning (byteListAppend proofBytes extra)).ok = 0
  batch_accepted :
    BatchAcceptedG G (readSystem keyBytes).val
      (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val
  claims_match :
    batchClaims (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val.headers =
      (readClaims claimsBytes).val

/-- **Root verifier soundness for arbitrary `G`**, mirroring
`CompressWrapSpec.verifyRootBytes_sound`. -/
theorem verifyRootBytesG_sound (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : ByteList}
    (hok : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes = 1) :
    CompressWrapAcceptedG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes := by
  unfold verifyRootBytesG verifyRootBytesWithFloorG at hok
  obtain ⟨hres, hok⟩ := ite_nat_zero_eq_one hok
  generalize hstmt : computeStatementDigest keyBytes claimsBytes = stmt at hok
  obtain ⟨hs, hok⟩ := ite_nat_zero_eq_one hok
  generalize hpSys : readSystem keyBytes = pSys at hok
  obtain ⟨hsys0, hok⟩ := ite_nat_zero_eq_one hok
  generalize hpClaims : readClaims claimsBytes = pClaims at hok
  obtain ⟨hcl0, hok⟩ := ite_nat_zero_eq_one hok
  generalize hpBatch : readBatchProof pSys.val.params.pinning proofBytes = pBatch at hok
  obtain ⟨hba0, hok⟩ := ite_nat_zero_eq_one hok
  generalize hvb : verifyBatchWithFloorG G 1 pSys.val pBatch.val = vb at hok
  obtain ⟨hvb0, hok⟩ := ite_nat_zero_eq_one hok
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hres hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩ := hres
  obtain ⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩ := hs
  have hstmtEq : stmt =
      { w0 := s0, w1 := s1, w2 := s2, w3 := s3, w4 := s4, w5 := s5, w6 := s6, w7 := s7 } := by
    cases stmt; dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7
    subst hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7; rfl
  have hsys1 : (readSystem keyBytes).ok = 1 := by
    have h01 := readSystem_ok_zero_or_one keyBytes
    rw [hpSys] at h01 ⊢
    exact h01.resolve_left (by simpa [beq_iff_eq] using hsys0)
  have hcl1 : (readClaims claimsBytes).ok = 1 := by
    have h01 := readClaims_ok_zero_or_one claimsBytes
    rw [hpClaims] at h01 ⊢
    exact h01.resolve_left (by simpa [beq_iff_eq] using hcl0)
  have hba1 : (readBatchProof pSys.val.params.pinning proofBytes).ok = 1 := by
    have h01 := readBatchProof_ok_zero_or_one pSys.val.params.pinning proofBytes
    rw [hpBatch] at h01 ⊢
    exact h01.resolve_left (by simpa [beq_iff_eq] using hba0)
  have hvb1 : (verifyBatchG G pSys.val pBatch.val).ok = 1 := by
    have h01 := verifyBatchWithFloorG_ok_zero_or_one G 1 pSys.val pBatch.val
    rw [hvb] at h01
    change (verifyBatchWithFloorG G 1 pSys.val pBatch.val).ok = 1
    rw [hvb]
    exact h01.resolve_left (by simpa [beq_iff_eq] using hvb0)
  have hsameClaims : vb.claims = pClaims.val :=
    (assertSameClaims_eq_one_iff vb.claims pClaims.val).mp hok
  obtain ⟨hsysRest, hsysV, hsys6, hsys3, hsys1v, hsysWf, hsysLen, hsysNoTr⟩ :=
    readSystem_sound keyBytes hsys1
  obtain ⟨hclRest, hclV, hclCan, hclLen, hclNoTr⟩ :=
    readClaims_sound claimsBytes hcl1
  obtain ⟨hbaRest, hbaV, hbaWf, hbaNoTr⟩ :=
    readBatchProof_sound _ proofBytes hba1
  obtain ⟨hstmtPure, hstmtLt⟩ := computeStatementDigest_eq_pure hsysV hclV hsysLen hclLen
  have hwordsEq : digest32WordsToList (computeStatementDigest keyBytes claimsBytes) =
      [s0, s1, s2, s3, s4, s5, s6, s7] := by
    rw [hstmt, hstmtEq]; rfl
  have hbatchAcc := verifyBatchG_sound G hvb1
  have hclaimsMatch : batchClaims pBatch.val.headers = pClaims.val := by
    have hce := hbatchAcc.claims_eq
    change (verifyBatchWithFloorG G 1 pSys.val pBatch.val).claims = _ at hce
    rw [hvb] at hce
    rw [← hce, hsameClaims]
  exact
    { reserved_zero := ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩
      valid_keyBytes := hsysV
      valid_claimsBytes := hclV
      valid_proofBytes := hbaV
      keyBytes_len_le := hsysLen
      claimsBytes_len_le := hclLen
      statement_digest_eq := by rw [hstmt, hstmtEq]
      statement_words_eq_pure := by rw [← hwordsEq]; exact hstmtPure
      statement_words_lt := by rw [← hwordsEq]; exact hstmtLt
      sys_ok := hsys1
      sys_rest_nil := hsysRest
      sys_header_pin := ⟨hsys6, hsys3, hsys1v⟩
      sys_wf := hsysWf
      sys_no_trailing := hsysNoTr
      claims_ok := hcl1
      claims_rest_nil := hclRest
      claims_canonical := hclCan
      claims_no_trailing := hclNoTr
      batch_ok := by rw [hpSys]; exact hba1
      batch_rest_nil := by rw [hpSys]; exact hbaRest
      batch_wf := by rw [hpSys]; exact hbaWf
      batch_no_trailing := by rw [hpSys]; exact hbaNoTr
      batch_accepted := by rw [hpSys, hpBatch]; exact hbatchAcc
      claims_match := by rw [hpSys, hpBatch, hpClaims]; exact hclaimsMatch }

theorem compressWrapAcceptedG_statement_unique_or_collision
    {G₁ G₂ : ByteOracleFn}
    {r0 r1 r2 r3 r4 r5 r6 r7 r0' r1' r2' r3' r4' r5' r6' r7' s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {k₁ c₁ p₁ k₂ c₂ p₂ : ByteList}
    (h₁ : CompressWrapAcceptedG G₁ r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 k₁ c₁ p₁)
    (h₂ : CompressWrapAcceptedG G₂ r0' r1' r2' r3' r4' r5' r6' r7' s0 s1 s2 s3 s4 s5 s6 s7 k₂ c₂ p₂) :
    StatementDigestCollision k₁ c₁ k₂ c₂ ∨
    (k₁ = k₂ ∧ c₁ = c₂ ∧
      (readSystem k₁).val = (readSystem k₂).val ∧
      (readClaims c₁).val = (readClaims c₂).val) := by
  have heq : computeStatementDigest k₁ c₁ = computeStatementDigest k₂ c₂ := by
    rw [h₁.statement_digest_eq, h₂.statement_digest_eq]
  rcases computeStatementDigest_injective_or_collision
      h₁.valid_keyBytes h₁.valid_claimsBytes h₂.valid_keyBytes h₂.valid_claimsBytes
      h₁.keyBytes_len_le h₁.claimsBytes_len_le h₂.keyBytes_len_le h₂.claimsBytes_len_le heq with
    hcol | ⟨hk, hc⟩
  · exact Or.inl hcol
  · subst hk hc; exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 6: Recursion Entry & Aggregator Child Unfolding / `*_zero_or_one` Lemmas -/

theorem verifyBatchBytesCoreG_zero_or_one (G : ByteOracleFn) (ef : Nat)
    (kb cb pb : ByteList) :
    verifyBatchBytesCoreG G ef kb cb pb = 0 ∨ verifyBatchBytesCoreG G ef kb cb pb = 1 := by
  unfold verifyBatchBytesCoreG
  repeat apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  exact assertSameClaims_zero_or_one_aux _ _

theorem verifyBatchBytesCoreG_eq_one_iff (G : ByteOracleFn) {ef : Nat} {kb cb pb : ByteList} :
    verifyBatchBytesCoreG G ef kb cb pb = 1 ↔
      (readSystem kb).ok = 1 ∧
      (readClaims cb).ok = 1 ∧
      (readBatchProof (readSystem kb).val.params.pinning pb).ok = 1 ∧
      (verifyBatchWithFloorG G ef (readSystem kb).val
        (readBatchProof (readSystem kb).val.params.pinning pb).val).ok = 1 ∧
      (verifyBatchWithFloorG G ef (readSystem kb).val
        (readBatchProof (readSystem kb).val.params.pinning pb).val).claims =
          (readClaims cb).val := by
  unfold verifyBatchBytesCoreG
  dsimp only
  constructor
  · intro h
    obtain ⟨hs, h⟩ := ite_nat_zero_eq_one h
    obtain ⟨hc, h⟩ := ite_nat_zero_eq_one h
    obtain ⟨hb, h⟩ := ite_nat_zero_eq_one h
    obtain ⟨hv, h⟩ := ite_nat_zero_eq_one h
    simp only [beq_iff_eq] at hs hc hb hv
    exact ⟨(readSystem_ok_zero_or_one kb).resolve_left hs,
      (readClaims_ok_zero_or_one cb).resolve_left hc,
      (readBatchProof_ok_zero_or_one _ pb).resolve_left hb,
      (verifyBatchWithFloorG_ok_zero_or_one G ef _ _).resolve_left hv,
      (assertSameClaims_eq_one_iff _ _).mp h⟩
  · rintro ⟨hs, hc, hb, hv, hsame⟩
    rw [hs, hc, hb, hv]
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
    exact (assertSameClaims_eq_one_iff _ _).mpr hsame

theorem verifyMultiStarkProofWithFloorG_zero_or_one (G : ByteOracleFn) (ef : Nat)
    (sd cd : Digest32Words) (kb cb pb : ByteList) :
    verifyMultiStarkProofWithFloorG G ef sd cd kb cb pb = 0 ∨
      verifyMultiStarkProofWithFloorG G ef sd cd kb cb pb = 1 := by
  unfold verifyMultiStarkProofWithFloorG
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  exact verifyBatchBytesCoreG_zero_or_one G ef kb cb pb

theorem verifyMultiStarkProofWithFloorG_eq_one_iff (G : ByteOracleFn) {ef : Nat}
    {sd cd : Digest32Words} {kb cb pb : ByteList} :
    verifyMultiStarkProofWithFloorG G ef sd cd kb cb pb = 1 ↔
      packDigest (blake3HashBytes kb) = sd ∧ packDigest (blake3HashBytes cb) = cd ∧
        verifyBatchBytesCoreG G ef kb cb pb = 1 := by
  unfold verifyMultiStarkProofWithFloorG
  constructor
  · intro h
    obtain ⟨h1, h⟩ := ite_nat_zero_eq_one h
    obtain ⟨h2, h⟩ := ite_nat_zero_eq_one h
    simp only [beq_iff_eq] at h1 h2
    refine ⟨(digestWordsEqNat_eq_one_iff_aux _ _).mp
        ((digestWordsEqNat_zero_or_one_aux _ _).resolve_left h1),
      (digestWordsEqNat_eq_one_iff_aux _ _).mp
        ((digestWordsEqNat_zero_or_one_aux _ _).resolve_left h2),
      h⟩
  · rintro ⟨rfl, rfl, h⟩
    simp only [digestWordsEqNat_self_aux, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, h]

theorem verifyMultiStarkProofPureG_zero_or_one (G : ByteOracleFn) (sd cd : Digest32Words)
    (kb cb pb : ByteList) :
    verifyMultiStarkProofPureG G sd cd kb cb pb = 0 ∨
      verifyMultiStarkProofPureG G sd cd kb cb pb = 1 :=
  verifyMultiStarkProofWithFloorG_zero_or_one G 1 sd cd kb cb pb

theorem verifyMultiStarkProofPureG_eq_one_iff (G : ByteOracleFn) {sd cd : Digest32Words}
    {kb cb pb : ByteList} :
    verifyMultiStarkProofPureG G sd cd kb cb pb = 1 ↔
      packDigest (blake3HashBytes kb) = sd ∧ packDigest (blake3HashBytes cb) = cd ∧
        verifyBatchBytesCoreG G 1 kb cb pb = 1 :=
  verifyMultiStarkProofWithFloorG_eq_one_iff G

theorem aggrVerifyChildBytesG_zero_or_one (G : ByteOracleFn) (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words) (kb cb pb : ByteList) :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 0 ∨
      aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 1 := by
  unfold aggrVerifyChildBytesG
  apply ite_nat_zero_or_one _ _ _ (Or.inl rfl)
  exact verifyBatchBytesCoreG_zero_or_one G 1 kb cb pb

theorem aggrVerifyChildBytesG_eq_entry (G : ByteOracleFn) (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words) (kb cb pb : ByteList) :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb =
      verifyMultiStarkProofPureG G (if kind == 0 then ixvmVkDigest else selfVkDigest)
        (packDigest (blake3HashBytes cb)) kb cb pb := by
  unfold aggrVerifyChildBytesG verifyMultiStarkProofPureG verifyMultiStarkProofWithFloorG
  simp only [digestWordsEqNat_self_aux, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]

theorem aggrVerifyChildBytesG_eq_one_iff (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteList} :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 1 ↔
      packDigest (blake3HashBytes kb) = (if kind == 0 then ixvmVkDigest else selfVkDigest) ∧
        verifyBatchBytesCoreG G 1 kb cb pb = 1 := by
  rw [aggrVerifyChildBytesG_eq_entry, verifyMultiStarkProofPureG_eq_one_iff]
  simp only [true_and]

theorem verifyRootBytesWithFloorG_stmt_eq_entry (G : ByteOracleFn) (ef : Nat)
    (kb cb pb : ByteList) :
    verifyRootBytesWithFloorG G ef 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb =
    verifyMultiStarkProofWithFloorG G ef (packDigest (blake3HashBytes kb))
      (packDigest (blake3HashBytes cb)) kb cb pb := by
  unfold verifyRootBytesWithFloorG verifyMultiStarkProofWithFloorG verifyBatchBytesCoreG
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    digestWordsEqNat_self_aux, Nat.one_ne_zero, beq_iff_eq]

theorem recursionEntryG_mirrorAccepts (G : ByteOracleFn) {ef : Nat} {sd cd : Digest32Words}
    {kb cb pb : ByteList}
    (hacc : verifyMultiStarkProofWithFloorG G ef sd cd kb cb pb = 1) :
    verifyRootBytesWithFloorG G ef 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  obtain ⟨rfl, rfl, -⟩ := (verifyMultiStarkProofWithFloorG_eq_one_iff G).mp hacc
  rw [verifyRootBytesWithFloorG_stmt_eq_entry]
  exact hacc

theorem recursionEntryG_iff_root (G : ByteOracleFn) (ef : Nat) (kb cb pb : ByteList) :
    verifyMultiStarkProofWithFloorG G ef (packDigest (blake3HashBytes kb))
        (packDigest (blake3HashBytes cb)) kb cb pb = 1 ↔
      verifyRootBytesWithFloorG G ef 0 0 0 0 0 0 0 0
        (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
        (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
        (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
        (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  rw [verifyRootBytesWithFloorG_stmt_eq_entry]

theorem verifyRootBytesG_of_core (G : ByteOracleFn) {ef : Nat} {kb cb pb : ByteList}
    (h : verifyBatchBytesCoreG G ef kb cb pb = 1) :
    verifyRootBytesWithFloorG G ef 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  rw [verifyRootBytesWithFloorG_stmt_eq_entry]
  exact (verifyMultiStarkProofWithFloorG_eq_one_iff G).mpr ⟨rfl, rfl, h⟩

theorem verifyBatchBytesCoreG_of_root (G : ByteOracleFn)
    {ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteList}
    (h : verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb = 1) :
    verifyBatchBytesCoreG G ef kb cb pb = 1 := by
  unfold verifyRootBytesWithFloorG at h
  dsimp only at h
  obtain ⟨-, h⟩ := ite_nat_zero_eq_one h
  obtain ⟨-, h⟩ := ite_nat_zero_eq_one h
  obtain ⟨hs, h⟩ := ite_nat_zero_eq_one h
  obtain ⟨hc, h⟩ := ite_nat_zero_eq_one h
  obtain ⟨hb, h⟩ := ite_nat_zero_eq_one h
  obtain ⟨hv, h⟩ := ite_nat_zero_eq_one h
  unfold verifyBatchBytesCoreG
  dsimp only
  rw [ite_eq_right hs, ite_eq_right hc, ite_eq_right hb, ite_eq_right hv]
  exact h

theorem aggrVerifyChildBytesG_mirrorAccepts (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteList}
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 1) :
    packDigest (blake3HashBytes kb) = (if kind == 0 then ixvmVkDigest else selfVkDigest) ∧
    verifyRootBytesWithFloorG G 1 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  rw [aggrVerifyChildBytesG_eq_entry] at hacc
  exact ⟨((verifyMultiStarkProofWithFloorG_eq_one_iff G).mp hacc).1,
    recursionEntryG_mirrorAccepts G hacc⟩

/-! ## Section 7: Axiom Fences -/

/-- info: 'WireBridgeG.CoreSpec.mmcsVerifyMultiG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMultiG_sound

/-- info: 'WireBridgeG.CoreSpec.pcsFriVerifyG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsFriVerifyG_sound

/-- info: 'WireBridgeG.CoreSpec.verifyShardG_core_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyShardG_core_sound

/-- info: 'WireBridgeG.CoreSpec.verifyBatchG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchG_sound

/-- info: 'WireBridgeG.CoreSpec.verifyRootBytesG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesG_sound

/-- info: 'WireBridgeG.CoreSpec.aggrVerifyChildBytesG_mirrorAccepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrVerifyChildBytesG_mirrorAccepts

end WireBridgeG.CoreSpec

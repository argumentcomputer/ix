import IxCCAiur.Compression.Refine.Lenient.Mirror
import Mathlib.Tactic.SplitIfs

/-! # The lenient mirror is monotone in the sampler fuel (`Refine.Lenient`)

A rejection sampler that accepts with fuel `k` accepts with every larger fuel, with the same
result: the first `k` words are drawn the same way. Every function of the lenient mirror rejects
as soon as one of its samples is rejected, so a run accepted at fuel `k` draws only accepted
samples, and at fuel `k' ≥ k` it draws the same ones and returns the same result.

`…F_mono`: `k ≤ k'` and `(fF k …).ok ≠ 0` (or `fF k … ≠ 0`) give `fF k' … = fF k …`. -/

set_option autoImplicit false

namespace Refine.Lenient

open StarkWire CompressWrapPure RecursionEntryPure

theorem ne_zero_of_not_beq {a : Nat} (h : ¬(a == 0) = true) : a ≠ 0 := by simpa using h

theorem ne_zero_of_not_beq_or {a : Nat} {b : Bool} (h : ¬(a == 0 || b) = true) : a ≠ 0 := by
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
  exact h.1


/-! ## Samplers -/

theorem chSampleGlF_ok01 : ∀ (fuel : Nat) (st : ChallengerState),
    (chSampleGlF fuel st).ok = 0 ∨ (chSampleGlF fuel st).ok = 1
  | 0, _ => Or.inl rfl
  | fuel + 1, st => by
    unfold chSampleGlF chSampleGlFuel
    dsimp only
    split
    · exact Or.inr rfl
    · exact chSampleGlF_ok01 fuel _

/-- One more word of fuel: `chSampleGlF (k + 1)` either is `chSampleGlF k` or tried all `k`
words without accepting one. -/
theorem chSampleGlF_mono : ∀ {k k' : Nat} {st : ChallengerState}, k ≤ k' →
    (chSampleGlF k st).ok ≠ 0 → chSampleGlF k' st = chSampleGlF k st
  | 0, _, _, _, hok => absurd rfl hok
  | k + 1, k', st, hle, hok => by
    obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
    unfold chSampleGlF chSampleGlFuel at hok ⊢
    dsimp only at hok ⊢
    split
    · rfl
    · rename_i hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hok
      exact chSampleGlF_mono (k := k) (by omega) hok

theorem chSampleExtF_mono {k k' : Nat} {st : ChallengerState} (hle : k ≤ k')
    (hok : (chSampleExtF k st).ok ≠ 0) : chSampleExtF k' st = chSampleExtF k st := by
  simp only [chSampleExtF] at hok ⊢
  split_ifs at hok with h0 h1 h2
  all_goals simp only [beq_iff_eq] at *
  · exact absurd rfl hok
  · exact absurd rfl hok
  · exact absurd rfl hok
  · rw [chSampleGlF_mono hle h0, chSampleGlF_mono hle h1, chSampleGlF_mono hle h2]

theorem sampleExtNF_mono {k k' : Nat} (hle : k ≤ k') :
    ∀ (n : Nat) (st : ChallengerState), (sampleExtNF k st n).ok ≠ 0 →
      sampleExtNF k' st n = sampleExtNF k st n
  | 0, _, _ => rfl
  | n + 1, st, hok => by
    simp only [sampleExtNF] at hok ⊢
    split_ifs at hok with h0
    · exact absurd rfl hok
    · simp only [beq_iff_eq] at h0
      rw [chSampleExtF_mono hle h0, sampleExtNF_mono hle n _ hok]

theorem pcsBetasF_mono {k k' : Nat} (hle : k ≤ k') :
    ∀ (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat),
      (pcsBetasF k input comms witnesses bits).ok ≠ 0 →
      pcsBetasF k' input comms witnesses bits = pcsBetasF k input comms witnesses bits
  | _, .nil, _, _, _ => by cases ‹U64List› <;> rfl
  | input, .cons c rest, .nil, bits, _ => rfl
  | input, .cons c rest, .cons w wrest, bits, hok => by
    simp only [pcsBetasF] at hok ⊢
    split_ifs at hok with h0 h1
    · exact absurd rfl hok
    · exact absurd rfl hok
    · simp only [beq_iff_eq] at h1
      rw [chSampleExtF_mono hle h1, pcsBetasF_mono hle _ rest wrest bits hok]

theorem pcsFriVerifyF_mono {k k' : Nat} (hle : k ≤ k') {postZetaInput : ByteList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {opening : FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList} {logDegrees : NatList}
    {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning : Nat}
    {z0 : ExtGl}
    (hok : pcsFriVerifyF k postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
      prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 ≠ 0) :
    pcsFriVerifyF k' postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
      prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 =
    pcsFriVerifyF k postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
      prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
      commitPowBits queryPowBits pinning z0 := by
  cases prepOpt
  all_goals
    simp only [pcsFriVerifyF] at hok ⊢
    iterate 8 (split at hok; exact absurd rfl hok)
    rename_i hcol hopen hbeta
    rw [sampleExtNF_mono hle _ _ (ne_zero_of_not_beq hcol)]
    rw [sampleExtNF_mono hle _ _ (ne_zero_of_not_beq hopen)]
    rw [pcsBetasF_mono hle _ _ _ _ (ne_zero_of_not_beq hbeta)]

/-! ## Fiat–Shamir -/

theorem batchFiatShamirF_mono {k k' : Nat} (hle : k ≤ k') {tlimbs : U64List}
    {prep : DigestBytesList} {headers : ShardHeaderList} {messages : BatchMessageList}
    (hok : (batchFiatShamirF k tlimbs prep headers messages).ok ≠ 0) :
    batchFiatShamirF k' tlimbs prep headers messages =
      batchFiatShamirF k tlimbs prep headers messages := by
  simp only [batchFiatShamirF] at hok ⊢
  iterate 2 (split at hok; exact absurd rfl hok)
  rename_i hl hf
  rw [chSampleExtF_mono hle (ne_zero_of_not_beq hl)]
  rw [chSampleExtF_mono hle (ne_zero_of_not_beq hf)]

theorem shardFiatShamirF_mono {k k' : Nat} (hle : k ≤ k') {input : ByteList} {shard : Nat}
    {s2 q : DigestBytesList} {accs : ExtGlList}
    (hok : (shardFiatShamirF k input shard s2 q accs).ok ≠ 0) :
    shardFiatShamirF k' input shard s2 q accs = shardFiatShamirF k input shard s2 q accs := by
  simp only [shardFiatShamirF] at hok ⊢
  iterate 2 (split at hok; exact absurd rfl hok)
  rename_i ha hz
  rw [chSampleExtF_mono hle (ne_zero_of_not_beq ha)]
  rw [chSampleExtF_mono hle (ne_zero_of_not_beq hz)]

theorem pinnedFiatShamirF_mono {k k' : Nat} (hle : k ≤ k') {tlimbs : U64List}
    {prep : DigestBytesList} {headers : ShardHeaderList} {messages : BatchMessageList}
    {pinned : OpenedRound}
    (hok : (pinnedFiatShamirF k tlimbs prep headers messages pinned).ok ≠ 0) :
    pinnedFiatShamirF k' tlimbs prep headers messages pinned =
      pinnedFiatShamirF k tlimbs prep headers messages pinned := by
  simp only [pinnedFiatShamirF] at hok ⊢
  split at hok
  · exact absurd rfl hok
  rename_i hz
  rw [chSampleExtF_mono hle (ne_zero_of_not_beq hz)]
  generalize roundOnto pinned .nil = pins at hok ⊢
  cases pins
  all_goals
    simp only at hok ⊢
    iterate 2 (split at hok; exact absurd rfl hok)
    rename_i hl hf
    rw [chSampleExtF_mono hle (ne_zero_of_not_beq hl)]
    rw [chSampleExtF_mono hle (ne_zero_of_not_beq hf)]

theorem batchChallengesF_mono {k k' : Nat} (hle : k ≤ k') {sys : SysKey}
    {headers : ShardHeaderList} {messages : BatchMessageList} {pinned : OpenedRound}
    (hok : (batchChallengesF k sys headers messages pinned).ok ≠ 0) :
    batchChallengesF k' sys headers messages pinned =
      batchChallengesF k sys headers messages pinned := by
  simp only [batchChallengesF] at hok ⊢
  by_cases hp : (sys.params.pinning == 1) = true
  · simp only [hp, ↓reduceIte] at hok ⊢
    by_cases hs : (pinsOk sys.circuits sys.prepIndices headers pinned == 0) = true
    · simp only [hs, ↓reduceIte] at hok
      exact absurd rfl hok
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      rw [pinnedFiatShamirF_mono hle hok]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases pinned with
    | cons _ _ => rfl
    | nil =>
      simp only at hok ⊢
      rw [batchFiatShamirF_mono hle hok]

/-! ## The verifier -/

theorem verifyShardWithFloorF_mono {k k' : Nat} (hle : k ≤ k') {enforceFloor : Nat}
    {sys : SysKey} {header : ShardHeader} {shard : Nat} {proof : ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorF k enforceFloor sys header shard proof input lch fch z0 pins).ok
      ≠ 0) :
    verifyShardWithFloorF k' enforceFloor sys header shard proof input lch fch z0 pins =
      verifyShardWithFloorF k enforceFloor sys header shard proof input lch fch z0 pins := by
  simp only [verifyShardWithFloorF] at hok ⊢
  by_cases hfs : (shardFiatShamirF k input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs).ok = 0
  · exfalso
    apply hok
    simp only [hfs, beq_self_eq_true, Bool.true_or, ↓reduceIte, ite_self]
  rw [shardFiatShamirF_mono hle hfs]
  by_cases hp : pcsFriVerifyF k
      (shardFiatShamirF k input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs).postZetaInput
      (pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
        (selectActiveCircuits sys.circuits proof.active).circuits
        (selectActivePrep sys.prepIndices proof.active).prepIndices pins proof.stage1Opened
        proof.preprocessedOpened).stage1
      proof.stage2Opened proof.quotientOpened
      (pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
        (selectActiveCircuits sys.circuits proof.active).circuits
        (selectActivePrep sys.prepIndices proof.active).prepIndices pins proof.stage1Opened
        proof.preprocessedOpened).prepOpt
      proof.openingProof proof.commitments.stage1 proof.commitments.stage2
      proof.commitments.quotient (optCommitCap sys.prepCommit)
      (selectActivePrep sys.prepIndices proof.active).prepIndices proof.logDegrees
      (shardFiatShamirF k input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs).zeta
      sys.params.logBlowup sys.params.logFinalPolyLen sys.params.maxLogArity
      sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits sys.params.pinning
      z0 = 0
  · exfalso
    apply hok
    simp only [hp, beq_self_eq_true, ↓reduceIte, ite_self]
  rw [pcsFriVerifyF_mono hle hp]

theorem verifyShardsWithFloorF_mono {k k' : Nat} (hle : k ≤ k') {enforceFloor : Nat}
    {sys : SysKey} :
    ∀ {headers : ShardHeaderList} {proofs : ShardProofList} {pinned : OpenedRound} {shard : Nat}
      {input : ByteList} {lch fch z0 acc : ExtGl},
      (verifyShardsWithFloorF k enforceFloor sys headers proofs pinned shard input lch fch z0
        acc).ok ≠ 0 →
      verifyShardsWithFloorF k' enforceFloor sys headers proofs pinned shard input lch fch z0 acc =
        verifyShardsWithFloorF k enforceFloor sys headers proofs pinned shard input lch fch z0 acc
  | .nil, .nil, _, _, _, _, _, _, _, _ => rfl
  | .nil, .cons _ _, _, _, _, _, _, _, _, _ => rfl
  | .cons _ _, .nil, _, _, _, _, _, _, _, _ => rfl
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hok => by
    simp only [verifyShardsWithFloorF] at hok ⊢
    split at hok
    · exact absurd rfl hok
    rename_i hr
    rw [verifyShardWithFloorF_mono hle (ne_zero_of_not_beq hr)]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    exact verifyShardsWithFloorF_mono hle hok

private theorem ite_batch_ne_zero {c : Prop} [Decidable c] {a : VerifyBatchOut}
    (h : (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else a).ok ≠ 0) :
    ¬ c ∧ a.ok ≠ 0 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

theorem verifyBatchWithFloorF_mono {k k' : Nat} (hle : k ≤ k') {enforceFloor : Nat}
    {sys : SysKey} {batch : BatchProof}
    (hok : (verifyBatchWithFloorF k enforceFloor sys batch).ok ≠ 0) :
    verifyBatchWithFloorF k' enforceFloor sys batch = verifyBatchWithFloorF k enforceFloor sys batch := by
  unfold verifyBatchWithFloorF at hok ⊢
  dsimp +zetaHave only at hok ⊢
  obtain ⟨h1, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h2, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h3, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h4, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h5, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h6, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h7, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h8, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h9, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨h10, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hbc, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hm, hok⟩ := ite_batch_ne_zero hok
  obtain ⟨hsh, _⟩ := ite_batch_ne_zero hok
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rw [batchChallengesF_mono hle (ne_zero_of_not_beq hbc)]
  simp only [hbc, hm]
  rw [verifyShardsWithFloorF_mono hle (ne_zero_of_not_beq_or hsh)]

theorem verifyBatchBytesCoreF_mono {k k' : Nat} (hle : k ≤ k') {enforceFloor : Nat}
    {keyBytes claimsBytes proofBytes : ByteList}
    (hok : verifyBatchBytesCoreF k enforceFloor keyBytes claimsBytes proofBytes ≠ 0) :
    verifyBatchBytesCoreF k' enforceFloor keyBytes claimsBytes proofBytes =
      verifyBatchBytesCoreF k enforceFloor keyBytes claimsBytes proofBytes := by
  simp only [verifyBatchBytesCoreF] at hok ⊢
  repeat' (split at hok <;> (try exact absurd rfl hok))
  all_goals
    rw [verifyBatchWithFloorF_mono hle
      (ne_zero_of_not_beq ‹¬((verifyBatchWithFloorF k _ _ _).ok == 0) = true›)]

theorem verifyMultiStarkProofWithFloorF_mono {k k' : Nat} (hle : k ≤ k') {enforceFloor : Nat}
    {systemDigest claimsDigest : Digest32Words} {sysBytes claimsBytes proofBytes : ByteList}
    (hok : verifyMultiStarkProofWithFloorF k enforceFloor systemDigest claimsDigest sysBytes
      claimsBytes proofBytes ≠ 0) :
    verifyMultiStarkProofWithFloorF k' enforceFloor systemDigest claimsDigest sysBytes claimsBytes
        proofBytes =
      verifyMultiStarkProofWithFloorF k enforceFloor systemDigest claimsDigest sysBytes claimsBytes
        proofBytes := by
  simp only [verifyMultiStarkProofWithFloorF] at hok ⊢
  by_cases h1 : (digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) systemDigest == 0) = true
  · simp only [h1, ↓reduceIte] at hok
    exact absurd rfl hok
  by_cases h2 : (digestWordsEqNat (packDigest (blake3HashBytes claimsBytes)) claimsDigest == 0)
      = true
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hok
    exact absurd rfl hok
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  rw [verifyBatchBytesCoreF_mono hle hok]

theorem verifyMultiStarkProofPureF_mono {k k' : Nat} (hle : k ≤ k')
    {systemDigest claimsDigest : Digest32Words} {sysBytes claimsBytes proofBytes : ByteList}
    (hok : verifyMultiStarkProofPureF k systemDigest claimsDigest sysBytes claimsBytes proofBytes
      ≠ 0) :
    verifyMultiStarkProofPureF k' systemDigest claimsDigest sysBytes claimsBytes proofBytes =
      verifyMultiStarkProofPureF k systemDigest claimsDigest sysBytes claimsBytes proofBytes :=
  verifyMultiStarkProofWithFloorF_mono hle hok

theorem aggrVerifyChildBytesF_mono {k k' : Nat} (hle : k ≤ k') {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {sysBytes claimsBytes proofBytes : ByteList}
    (hok : aggrVerifyChildBytesF k kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes
      ≠ 0) :
    aggrVerifyChildBytesF k' kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes =
      aggrVerifyChildBytesF k kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes := by
  simp only [aggrVerifyChildBytesF] at hok ⊢
  by_cases h1 : (digestWordsEqNat (packDigest (blake3HashBytes sysBytes))
      (if kind == 0 then ixvmVkDigest else selfVkDigest) == 0) = true
  · simp only [h1, ↓reduceIte] at hok
    exact absurd rfl hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  rw [verifyBatchBytesCoreF_mono hle hok]

end Refine.Lenient

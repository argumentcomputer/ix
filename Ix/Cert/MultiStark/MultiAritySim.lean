import CryptixProofs.CertiFRI.P3.ByteLinkHybridLogAll
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixedMulti
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedMultiCost
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedExtractMultiField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractSim
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseImported
import CryptixProofs.CertiFRI.P3.SetupKeyedSim
import CryptixProofs.CertiFRI.P3.BitsDischarge
import CryptixProofs.CertiFRI.P3.KeyChecks

set_option autoImplicit false

/-! # Simultaneous byte-ROM extraction for the strong multi-arity pinned verifier

Multi-arity (`Profile.multiArity = true`) counterpart of
`CryptixProofs.CertiFRI/P3/VerifyBytesPinnedExtractSim.lean` and the simultaneous `124`-bit corollaries of
`CryptixProofs.CertiFRI/P3/VerifyBytesPinnedBits.lean` for the **strong** pinned byte-level verifier
`Profile.verifyBytesPinned` (quotient-domain bound `Stark.quotientLog`, not weak `qlog = 0`).

Every building block in `CryptixProofs.CertiFRI` is already public — no `private` helper is required:

* `ByteLinkHybrid.prob_le_hybridLossCost_log_all` (wrapping `prob_le_of_simulator_log_all_cost`)
  applies the transcript hybrid to an arbitrary event of the final byte-level log of any
  computation `E`, with weighted query cost `M`.
* `ByteLinkPinnedFixed.fixedSoundM` and `TranscriptSim.pinnedGrammarFamM_parsesBytes` build the
  variable-arity family-grammar simulator with step cost
  `transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9` and at most `5` squeeze queries per byte
  query.
* `VerifyBytesPinnedExtractMulti.extractedValidBytesFieldM_of_goodValidField` transfers field-level
  `GoodValidField` on the extended log to byte-level `ExtractedValidBytesField` on `E`'s log.
* `VerifyBytesPinnedExtractBase.extractedFieldPlainBaseValidBytes_of_valid` promotes
  `ExtractedValidBytesField` to `ExtractedFieldPlainBaseValidBytes` whenever
  `1 < θ * 2 ^ P.fri.logBlowup` and `Admissible.constraintsPlainOk sys = true`.
* `TightBound.simBound_bits_124_of_tight` and `TightBound.simBound_setup_bits_124` discharge the
  `124`-bit work bounds whenever `P.bounds.shards ≤ 2 ^ 16`.

## Scope and profiles

All theorems are polymorphic in `P : Profile` (so they cover arbitrary shard counts, including
single-shard `P.bounds.shards = 1` as in `tiling2HopProfile` for hops 2–3 and
`P.bounds.shards = 2 ^ 16` as in `segHopProfile` for hop 1, as well as arbitrary
`rejectInactivePreprocessed` and `statementChecks` settings):

* **Generic `P : Profile` with `P.multiArity = true`** from an ideal-model `GoodValidField` bound
  (`prob_logInvalidAcceptedMulti_field_le`,
  `verifyBytesPinned_knowledgeField_multi_sim_of_ideal_*`) or from a pinned multi-arity tensor PCS
  `RbrSound` bound (`verifyBytesPinned_knowledgeField_multi_sim_of_pcs_tight`).
* **Concrete `lb = 4` pinned presets** (the two multi-arity presets with `Preset.pinned = true` in
  CertiFRI, covering hops 1–3 of the 4-hop `lean-tiling2-v1` shrinker ladder):
  * `ep1Balanced`: `FriParams.compact400KBBalanced` (`lb = 4, lfp = 8, mla = 3, q = 58, cpow = 0,
    qpow = 28`, `L = 8`, `θ = 77 / 256`).
  * `ep1Compact`: `FriParams.ultraCompact400KBZk` (`lb = 4, lfp = 8, mla = 3, q = 55, cpow = 0,
    qpow = 30`, `L = 10`, `θ = 37 / 128`, non-hiding proof shape).
  * Unified `Preset`-indexed wrappers (`pre = .balanced ∨ pre = .ultraZk`), plus `afterSetup`,
    `Profile.keyChecksPinned`, and `Profile.keyChecksPinnedImported` entry points.

Note on `lb = 5` and `ep1Fast`: CertiFRI restricts `Preset.pinned` to `binary`, `balanced`, and
`ultraZk` (`Cryptix.CertiFRI.P3/KeyChecks.lean`), and `GoldilocksExt3JohnsonPinnedMulti.lean` exports
128-bit `rbrSound_pcsTensorPMulti_*` only for `compact400KBBalanced` and `ultraCompact400KBZk`
(in Ix, `lb = 5` is used exclusively by the unpinned terminal hop 4 via
`Profile.verifyCompactSingleBytes`, not `Profile.verifyBytesPinned`). Any future `lb = 5` pinned
PCS `RbrSound` theorem plugs directly into `verifyBytesPinned_knowledgeField_multi_sim_of_pcs_tight`.
-/

namespace Ix.Cert.MultiStark.MultiAritySim

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.PcsRbr
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Encoding Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink
  Cryptix.CertiFRI.P3.ByteLinkHybrid Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.ByteFaithful Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed
  Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed Cryptix.CertiFRI.P3.VerifyBytesPinnedImported
  Cryptix.CertiFRI.P3.IdealCoords Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.PinnedWalkMulti
  Cryptix.CertiFRI.P3.ChainCoupling Cryptix.CertiFRI.P3.TightBound Cryptix.CertiFRI.P3.KeyChecked Cryptix.CertiFRI.P3.SetupKeyed
  Cryptix.CertiFRI.P3.VerifyBytesPinnedExtract Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField
  Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase
  Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim

/-! ## Generic preset parameter sanity checks -/

/-- Exact FRI parameters of `ep1Balanced` (`FriParams.compact400KBBalanced`). -/
theorem ep1Balanced_fri_eq :
    FriParams.compact400KBBalanced =
      { logBlowup := 4, logFinalPolyLen := 8, maxLogArity := 3,
        numQueries := 58, commitPowBits := 0, queryPowBits := 28 } :=
  rfl

/-- Exact FRI parameters of `ep1Compact` (`FriParams.ultraCompact400KBZk`), used by hops 1–3 of
the `lean-tiling2-v1` shrinker ladder. -/
theorem ep1Compact_fri_eq :
    FriParams.ultraCompact400KBZk =
      { logBlowup := 4, logFinalPolyLen := 8, maxLogArity := 3,
        numQueries := 55, commitPowBits := 0, queryPowBits := 30 } :=
  rfl

/-! ## Generic multi-arity simultaneous extraction core -/

/-- On an accepted strong pinned batch with plain constraints and `1 < θ * 2 ^ P.fri.logBlowup`,
`LogInvalidAccepted` for the base-field predicate implies `LogInvalidAccepted` for the field
predicate (generalizing `logInvalidAccepted_field_of_plain_field_base` beyond `lb = 2`,
`θ = 569 / 1024`). -/
theorem logInvalidAccepted_field_of_plain_field_base_of_theta {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {θ : ℝ}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hθ : 1 < θ * 2 ^ P.fri.logBlowup) (hadm : sys.admissible = true)
    (hplainC : Admissible.constraintsPlainOk sys = true)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool} {l : Log ByteAns}
    (h : LogInvalidAccepted P k₀ verifyM
      (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds θ l d pb) l) :
    LogInvalidAccepted P k₀ verifyM
      (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds θ l d pb) l := by
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact h.mono fun _ _ _ _ hacc hv' =>
    extractedFieldPlainBaseValidBytes_of_valid hdec hsys hfixed hplainC hT hθ hacc hv'

/-- **Simultaneous knowledge soundness with balance in the field for any variable-arity pinned
profile**, for a weight `κ` bounding the simulator and a field-level `GoodValidField` bound
`hideal` (needed only when `sys.fri = P.fri`). Mirrors
`VerifyBytesPinnedExtractSim.prob_logInvalidAccepted_field_le` using
`ByteLinkHybrid.prob_le_hybridLossCost_log_all` (wrapping `prob_le_of_simulator_log_all_cost`),
the variable-arity family grammar `pinnedGrammarFamM`, `fixedSoundM`, and
`extractedValidBytesFieldM_of_goodValidField`. -/
theorem prob_logInvalidAcceptedMulti_field_le {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {L₀ : ℕ} {θ : ℝ}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → 0 < sys.fri.numQueries ∧ ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
              BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                (attempt out.1).2 ∧
              ¬ GoodValidField s₀ starkModel sys T θ P.bounds true l (attempt out.1))
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest))
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool} {Nv : ℕ}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) Nv verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → FixedAccepts P k₀ sys T l a)
    {κ : DomainSep.KeyedInput → ℕ}
    (hκ : ∀ x, transcriptLoad .v6Batch (P.bounds.shards + 1) x + 9 ≤ κ x)
    {A : Type} (E : OracleComp ByteAns A) {Q M : ℕ} (hQ : E.QueryBound Q)
    (hM : E.QueryCost κ M) :
    prob (fun _ l => LogInvalidAccepted P k₀ verifyM
        (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds θ l d pb) l) E [] ≤
      ((5 * Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) /
          2 ^ 128 +
        3 * ((M + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLossCost M Q := by
  set Valid : Log ByteAns → Digest → PinnedBatch → Prop :=
    fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds θ l d pb
  have hdec := decodeKey_keyWith (Key.wireOk_spec hw) hck
  have hsys := keyWith_toPinnedSystem hks
  by_cases hf : sys.fri = P.fri
  swap
  · refine (prob_mono_of_outcome (E' := fun _ _ => False) fun _ l _ hE => hf ?_).trans ?_
    · obtain ⟨d, st, hout, ⟨G, hG, hacc⟩, -⟩ := hE
      exact (fixedCheckOf_of_verifyBytesPinnedOf P k₀ sys T hdec hsys
        ((hfaith _ _ hout).1 G hG) hacc).2.1
    rw [prob_false]
    exact add_nonneg (add_nonneg (by positivity) (by positivity)) (hybridLossCost_nonneg _ _)
  obtain ⟨hqn0, hideal⟩ := hideal hf
  let S := simulator (fslots := 32) (slots := sys.fri.numQueries + 1) DigestWords.digestWords
    .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes)
    (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a)
    (FixedAccepts P k₀ sys T) (fixedSoundM P k₀ sys T hma hadm hpinOk hmainOk le_rfl le_rfl s₀)
  have hcost : ∀ s l x, (S.step s l x).QueryBound (κ x) := fun s _ x =>
    (queryBound_simStep_load DigestWords.digestWords .v6Batch _
      (pinnedGrammarFamM_parsesBytes P k₀ sys) s₀ s x).mono (hκ x)
  let pick : A × Log ByteAns → Digest × PinnedBatch := fun p =>
    pickAttempt P k₀ verifyM Valid p.2
  let cont : A × Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64)
        ((A × Log ByteAns) × Bool) := fun a =>
    batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true (.pure a) pick
  have hcont : ∀ a l out l'', Outcome (cont a) l out l'' → out.1 = a := by
    intro a l out l'' h
    obtain ⟨a', l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₁
    obtain ⟨_, l₂, -, h₃⟩ := outcome_bind.mp h₂
    exact outcome_bind_pure_fst h₃
  have hmain := prob_le_hybridLossCost_log_all S hcost E hQ hM
    (fun _ l => LogInvalidAccepted P k₀ verifyM Valid l) cont hcont
  set adv' := (S.forget A).adversaryLog (fun _ => .pure true) E id
  have hQi : adv'.QueryBound M :=
    (S.forget A).queryBound_adversaryLog_of_cost hcost id (queryCost_byteExperiment_true hM)
  have hQs : adv'.QueryBoundOn IsSqueezeQ (5 * Q) := by
    have h := (S.forget A).queryBoundOn_adversaryLog (P := IsSqueezeQ)
      (fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch
        (pinnedGrammarFamM P k₀ sys) s₀ s x) (computesByteVerifier_true A).queryBound hQ id
    exact h.mono (by rw [Nat.add_zero])
  have hideal' := hideal hQi hQs pick
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal'
  have hexp : adv'.bind cont =
      batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv' pick :=
    rfl
  rw [hexp] at hmain
  refine hmain.trans (add_le_add ((prob_mono (fun out L'' hE => ?_) _ _).trans
    (hideal'.trans ?_)) le_rfl)
  · obtain ⟨s, l2, L, hr, hco, hkeys, hb, hb', hpre, hEv⟩ := hE
    obtain ⟨hout, hnot⟩ := pickAttempt_spec hEv
    have hAcc := hfaith _ _ hout
    have hV := verifierAccepts_of_outcome hv _ _ hout
    let f : ∀ x, ByteLinkHybrid.IdealAns 32 (sys.fri.numQueries + 1) 64 x :=
      L''.toFun fun _ => Classical.ofNonempty
    have hf' : ∀ x y, L''.dlookup x = some y → f x = y := fun _ _ hxy => Log.toFun_of_dlookup _ hxy
    have hfacc := S.sound _ s l2 L (pick out.1) hr hco hb hb' hAcc f fun x y hxy =>
      hf' x y (dlookup_of_prefix hxy hpre)
    have hfacc' := hfacc
    rw [hma] at hfacc'
    have hcov : BatchCoveredPinned (sys.withFixedCommit (pick out.1).1) P.bounds.toBounds
        (pick out.1).2 := by
      obtain ⟨G0, hG0⟩ := exists_agrees out.1.2
      have h := hV G0 hG0
      simp only [fixedCheckOf, Bool.and_eq_true] at h
      exact batchCoveredPinned_of_pinnedBatchCheckOf h.2
    refine ⟨⟨f, hf', hfacc'⟩, hcov, fun hg => hnot ?_⟩
    rw [← hma] at hg
    exact extractedValidBytesFieldM_of_goodValidField hma hadm hpinOk hmainOk hqn0 s₀ hr hco hkeys
      hb hb' hpre hAcc f hf' hfacc hg
  · refine add_le_add ?_ le_rfl
    have hx : (0 : ℝ) ≤
        ((5 * Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    linarith

/-- **Simultaneous knowledge soundness (generic multi-arity, field witness, loose `QueryBound`)**
from a field-level `GoodValidField` bound. -/
theorem verifyBytesPinned_knowledgeField_multi_sim_of_ideal_checked_unique
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {L₀ : ℕ} {θ : ℝ}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → 0 < sys.fri.numQueries ∧ ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
              BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                (attempt out.1).2 ∧
              ¬ GoodValidField s₀ starkModel sys T θ P.bounds true l (attempt out.1))
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q : ℕ), E.QueryBound Q →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds θ l d pb) l) E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((c * Q + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            (((Q : ℕ) : ℝ) * ((Q : ℕ) - 1) + (Q : ℕ)) / 2 ^ 256 +
              1 / 2 ^ 256 * ((c * Q : ℕ) : ℝ) * (((c * Q : ℕ) : ℝ) + 1) / 2 := by
  intro N NT SQ c
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  refine ⟨verifyM, hv, fun A E Q hQ => ?_⟩
  have h := prob_logInvalidAcceptedMulti_field_le hw hck hks hma hadm hpinOk hmainOk s₀ hideal hv
    hfaith (κ := fun _ => c)
    (fun x => by have := transcriptLoad_le .v6Batch (P.bounds.shards + 1) x; omega) E hQ
    ((hQ.queryCost (wt := fun _ => c) (k := c) fun _ => le_rfl).mono (le_of_eq (mul_comm _ _)))
  unfold hybridLossCost at h
  exact h.trans (le_of_eq (add_assoc _ _ _).symm)

/-- **Simultaneous knowledge soundness (generic multi-arity, field witness, tight transcript-load
bound)** from a field-level `GoodValidField` bound. -/
theorem verifyBytesPinned_knowledgeField_multi_sim_of_ideal_checked_unique_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {L₀ : ℕ} {θ : ℝ}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → 0 < sys.fri.numQueries ∧ ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
              BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                (attempt out.1).2 ∧
              ¬ GoodValidField s₀ starkModel sys T θ P.bounds true l (attempt out.1))
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb => ExtractedValidBytesField k₀ sys T P.bounds θ l d pb) l) E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  intro N NT SQ
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithful P k₀ sys T
  exact ⟨verifyM, hv, fun A E Q W hQ hW =>
    prob_logInvalidAcceptedMulti_field_le hw hck hks hma hadm hpinOk hmainOk s₀ hideal hv hfaith
      (fun _ => le_rfl) E hQ
      (hW.add (hQ.queryCost (wt := fun _ => 9) (k := 9) fun _ => le_rfl))⟩

/-- **Simultaneous knowledge soundness (generic multi-arity, base-field tables, tight bound)** from
a field-level `GoodValidField` bound, whenever `1 < θ * 2 ^ P.fri.logBlowup` and constraints are
plain. -/
theorem verifyBytesPinned_knowledgeField_multi_sim_of_ideal_checked_unique_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {L₀ : ℕ} {θ : ℝ}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = true) (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest)
    (hideal : sys.fri = P.fri → 0 < sys.fri.numQueries ∧ ∀ {A : Type}
      {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
        (sys.fri.numQueries + 1) 64) A} {Q Qs : ℕ},
      adv.QueryBound Q → adv.QueryBoundOn IsSqueezeQ Qs →
      ∀ attempt : A → Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest,
        prob (fun out l =>
            (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model 32
                (sys.fri.numQueries + 1) 64 x,
              (∀ x y, l.dlookup x = some y → f x = y) ∧
                pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true) ∧
              BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) P.bounds.toBounds
                (attempt out.1).2 ∧
              ¬ GoodValidField s₀ starkModel sys T θ P.bounds true l (attempt out.1))
          (batchExperimentPinnedFixed s₀ starkModel sys T P.bounds.toBounds true adv attempt) [] ≤
          (Qs + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) *
              ((3 / 4 : ℝ) / 2 ^ 128) +
            3 * ((Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
              fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Digest)) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds θ l d pb) l) E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_of_ideal_checked_unique_tight hw hck hks hma hadm
      hpinOk hmainOk s₀ hideal
  exact ⟨verifyM, hv, fun A E Q W hQ hW => (prob_mono (fun _ l hl =>
    logInvalidAccepted_field_of_plain_field_base_of_theta hw hck hks hT hθ hadm hplainC hl)
    _ _).trans (h A E Q W hQ hW)⟩

/-- **Simultaneous knowledge soundness (generic multi-arity, base-field tables, tight bound)** from
a pinned multi-arity tensor PCS `RbrSound` bound (`(3 / 4) / 2 ^ 128`). Any future pinned preset
(for example `lb = 5` if a pinned `rbrSound_pcsTensorPMulti` theorem is added in `CryptixProofs.CertiFRI`)
instantiates this directly. -/
theorem verifyBytesPinned_knowledgeField_multi_sim_of_pcs_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {L₀ : ℕ} {θ : ℝ}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = true) (hqn0 : 0 < P.fri.numQueries)
    (hcpow : P.fri.commitPowBits ≤ 64) (hqpow : P.fri.queryPowBits ≤ 64)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ P.fri.logBlowup < θ ^ 2)
    (hlist : (θ - (1 / 2 : ℝ) ^ P.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ P.fri.logBlowup) <
      (L₀ : ℝ) + 1)
    (hθ : 1 < θ * 2 ^ P.fri.logBlowup)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest)
    (hrbr : sys.fri = P.fri → ∀ (hcap : 0 < sys.fri.maxLogArity) (d : Digest)
      (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedP starkModel (sys.withFixedCommit d) v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
          (scheduleOfShape sys.fri (v.pshape starkModel (sys.withFixedCommit d))))
          (doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (pinTensorCoordMulti starkModel (sys.withFixedCommit d) hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => (3 / 4 : ℝ) / 2 ^ 128) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds θ l d pb) l) E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  refine verifyBytesPinned_knowledgeField_multi_sim_of_ideal_checked_unique_plain_field_base_tight
    hw hck hks hT hma hθ hadm hpinOk hmainOk hplainC s₀ fun hf => ?_
  have hqn0' : 0 < sys.fri.numQueries := hf ▸ hqn0
  refine ⟨hqn0', fun hadv hadvS attempt => ?_⟩
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hgt1 : 1 < P.fri.maxLogArity := by
    simpa [Profile.multiArity, decide_eq_true_eq] using hma
  have hcap : 0 < sys.fri.maxLogArity := by rw [hf]; omega
  exact knowledge_pinnedFixedField_all_sq s₀ starkModel sys T θ P.bounds true
    (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    hθ0 hθ1 (hf ▸ hgap) (L := L₀) (hf ▸ hlist) (by positivity) le_rfl le_rfl (hf ▸ hcpow)
    (hf ▸ hqpow) (by decide) (fun d => ⟨hcap, fun v hs => hrbr hf hcap d v hs⟩)
    (fun d => roundErrP_le_128 (sys.withFixedCommit d) P.bounds.toBounds L₀ hC hZ hβ hγ hpin)
    (by positivity) hT hadv hadvS attempt

/-! ## Generic `simBound` → `124`-bit discharge helpers -/

/-- Lift a `simBound` simultaneous bound into the `124`-bit form charging baseline work
`2 * NT + N`, for any `P.bounds.shards ≤ 2 ^ 16`. -/
theorem simBound_prob_bits_124 {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true) (hS : P.bounds.shards ≤ 2 ^ 16)
    {A : Type} {Ev : A → Log ByteAns → Prop} {E : OracleComp ByteAns A} {Q W : ℕ}
    (h : prob Ev E [] ≤
      ((5 * Q + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) /
          2 ^ 128 +
        3 * ((W + Q * 9 + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLossCost (W + Q * 9) Q) :
    prob Ev E [] ≤
      (((fixedRootQueries starkModel sys T + Q) +
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) + W : ℕ) : ℝ) /
        2 ^ 124 :=
  prob_le_of_min_le h
    (simBound_bits_124_of_tight P.bounds.shards (fixedRootQueries starkModel sys T)
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Q W hS
      (two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
        (numQueries_lt_of_keyWith_toPinnedSystem hw hks))
      (pinnedSQ_le_two_mul_16 sys P.bounds _ hS))

/-- Lift a `simBound` simultaneous bound in the setup+verifier work shape
(`Qc = (NS + Q) + ND`, `Wc = NS * (S + 1) + W + ND * (S + 1)`) into the `124`-bit form
`((NS + Q) + ND + W) / 2 ^ 124`, for any `P.bounds.shards ≤ 2 ^ 16` and
`2 * NT + N ≤ NS + ND ≤ 2 ^ 48`. -/
theorem simBound_prob_setup_bits_124 {P : Profile}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hS : P.bounds.shards ≤ 2 ^ 16) {NS ND Q W : ℕ}
    (hLo : fixedRootQueries starkModel sys T +
      (fixedRootQueries starkModel sys T +
        ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) ≤ NS + ND)
    (hHi : NS + ND ≤ 2 ^ 48)
    {A : Type} {Ev : A → Log ByteAns → Prop} {E : OracleComp ByteAns A}
    (h : prob Ev E [] ≤
      ((5 * ((NS + Q) + ND) +
          P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 +
        3 * ((NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1) +
            ((NS + Q) + ND) * 9 +
            P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
            fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLossCost (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1) +
          ((NS + Q) + ND) * 9) ((NS + Q) + ND)) :
    prob Ev E [] ≤ (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124 :=
  prob_le_of_min_le h
    (simBound_setup_bits_124 P.bounds.shards (fixedRootQueries starkModel sys T)
      (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) NS ND Q W hS hHi
      (by omega)
      ((pinnedSQ_le_two_mul_16 sys P.bounds _ hS).trans (Nat.mul_le_mul_left 2 hLo)))

/-! ## Concrete `EP1` `lb = 4` pinned presets -/

/-- **Simultaneous knowledge soundness (tight, field balance, base-field tables) at
`FriParams.compact400KBBalanced`** (`lb = 4, q = 58, qpow = 28, mla = 3, lfp = 8`, `L = 8`,
`θ = 77 / 256`). -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_sim_checked_unique_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (77 / 256) l d pb) l) E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q :=
  verifyBytesPinned_knowledgeField_multi_sim_of_ideal_checked_unique_plain_field_base_tight
    hw hck hks hT (multiArity_compact400KBBalanced hfri)
    (by rw [hfri, ep1Balanced_fri_eq]; norm_num) hadm hpinOk hmainOk hplainC s₀
    fun hf => ⟨by rw [hf, hfri]; decide, fun hadv hadvS attempt =>
      knowledge_pinnedFixedField_compact400KBBalanced_all_sq s₀ sys T P.bounds (hf.trans hfri)
        hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **124-bit simultaneous knowledge soundness at `FriParams.compact400KBBalanced`** for
`P.bounds.shards ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_sim_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (77 / 256) l d pb) l) E [] ≤
          (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_ep1Balanced_sim_checked_unique_plain_field_base_tight
      hw hck hks hT hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A E Q W hQ hW =>
    simBound_prob_bits_124 hw hks hT hS (hb A E Q W hQ hW)⟩

/-- **124-bit simultaneous knowledge soundness at `FriParams.compact400KBBalanced`** in the
setup+verifier work shape, for `P.bounds.shards ≤ 2 ^ 16`. -/
theorem
    verifyBytesPinned_knowledgeField_ep1Balanced_sim_setup_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (NS ND Q W : ℕ),
        NT + (NT + N) ≤ NS + ND → NS + ND ≤ 2 ^ 48 →
        E.QueryBound ((NS + Q) + ND) →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1))
          (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (77 / 256) l d pb) l) E [] ≤
          (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_ep1Balanced_sim_checked_unique_plain_field_base_tight
      hw hck hks hT hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A E NS ND Q W hLo hHi hQ hW =>
    simBound_prob_setup_bits_124 (T := T) hS hLo hHi (hb A E _ _ hQ hW)⟩

/-- **Simultaneous knowledge soundness (tight, field balance, base-field tables) at
`FriParams.ultraCompact400KBZk`** (`lb = 4, q = 55, qpow = 30, cpow = 0, mla = 3, lfp = 8`,
`L = 10`, `θ = 37 / 128`, non-hiding proof shape) — the exact FRI parameters of hops 1–3
(`segHopProfile` and `tiling2HopProfile`) of the 4-hop `lean-tiling2-v1` shrinker ladder. -/
theorem verifyBytesPinned_knowledgeField_ep1Compact_sim_checked_unique_plain_field_base_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (37 / 128) l d pb) l) E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q :=
  verifyBytesPinned_knowledgeField_multi_sim_of_ideal_checked_unique_plain_field_base_tight
    hw hck hks hT (multiArity_ultraCompact400KBZk hfri)
    (by rw [hfri, ep1Compact_fri_eq]; norm_num) hadm hpinOk hmainOk hplainC s₀
    fun hf => ⟨by rw [hf, hfri]; decide, fun hadv hadvS attempt =>
      knowledge_pinnedFixedField_ultraCompact400KBZk_all_sq s₀ sys T P.bounds (hf.trans hfri)
        hadm hpinOk hmainOk hT le_rfl le_rfl (by norm_num) hadv hadvS attempt⟩

/-- **124-bit simultaneous knowledge soundness at `FriParams.ultraCompact400KBZk`** (`ep1Compact`)
for `P.bounds.shards ≤ 2 ^ 16` (covering both `segHopProfile` at `2 ^ 16` and `tiling2HopProfile`
at `1`). -/
theorem verifyBytesPinned_knowledgeField_ep1Compact_sim_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (37 / 128) l d pb) l) E [] ≤
          (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_ep1Compact_sim_checked_unique_plain_field_base_tight
      hw hck hks hT hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A E Q W hQ hW =>
    simBound_prob_bits_124 hw hks hT hS (hb A E Q W hQ hW)⟩

/-- **124-bit simultaneous knowledge soundness at `FriParams.ultraCompact400KBZk`** (`ep1Compact`)
in the setup+verifier work shape, for `P.bounds.shards ≤ 2 ^ 16`. -/
theorem
    verifyBytesPinned_knowledgeField_ep1Compact_sim_setup_checked_unique_plain_field_base_bits_124
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (NS ND Q W : ℕ),
        NT + (NT + N) ≤ NS + ND → NS + ND ≤ 2 ^ 48 →
        E.QueryBound ((NS + Q) + ND) →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1))
          (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (37 / 128) l d pb) l) E [] ≤
          (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_ep1Compact_sim_checked_unique_plain_field_base_tight
      hw hck hks hT hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A E NS ND Q W hLo hHi hQ hW =>
    simBound_prob_setup_bits_124 (T := T) hS hLo hHi (hb A E _ _ hQ hW)⟩

/-! ## Unified multi-arity preset wrappers (`Preset.balanced` and `Preset.ultraZk`) -/

/-- **Simultaneous knowledge soundness with balance in the field and base-field tables of the
strong multi-arity pinned byte-level verifier, at the tight bound**, for either pinned multi-arity
preset (`pre = .balanced` at `L = 8, θ = 77 / 256` or `pre = .ultraZk` at `L = 10, θ = 37 / 128`).
Multi-arity counterpart of
`Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`. -/
theorem verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight
    {P : Profile} {pre : Preset} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : pre.friOk P = true)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 pre.listBound P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds pre.theta l d pb) l) E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  rcases hpre with rfl | rfl
  · exact verifyBytesPinned_knowledgeField_ep1Balanced_sim_checked_unique_plain_field_base_tight
      hw hck hks hT (Preset.friOk_balanced hfri) hadm hpinOk hmainOk hplainC s₀
  · exact verifyBytesPinned_knowledgeField_ep1Compact_sim_checked_unique_plain_field_base_tight
      hw hck hks hT (Preset.friOk_ultraZk hfri) hadm hpinOk hmainOk hplainC s₀

/-- **124-bit simultaneous knowledge soundness of the strong multi-arity pinned byte-level
verifier** for `pre = .balanced ∨ pre = .ultraZk` and `P.bounds.shards ≤ 2 ^ 16`, charging the
baseline work `2 * NT + N`. Multi-arity counterpart of
`Cryptix.CertiFRI.P3.PinnedBits.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_bits_124`. -/
theorem verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_bits_124
    {P : Profile} {pre : Preset} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : pre.friOk P = true)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 pre.listBound P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds pre.theta l d pb) l) E [] ≤
          (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight
      hpre hw hck hks hT hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A E Q W hQ hW =>
    simBound_prob_bits_124 hw hks hT hS (hb A E Q W hQ hW)⟩

/-- **124-bit simultaneous knowledge soundness of the strong multi-arity pinned byte-level
verifier in the setup+verifier work shape**, for `pre = .balanced ∨ pre = .ultraZk` and
`P.bounds.shards ≤ 2 ^ 16`. -/
theorem verifyBytesPinned_knowledgeField_multi_sim_setup_checked_unique_plain_field_base_bits_124
    {P : Profile} {pre : Preset} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hS : P.bounds.shards ≤ 2 ^ 16)
    (hfri : pre.friOk P = true)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 pre.listBound P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (NS ND Q W : ℕ),
        NT + (NT + N) ≤ NS + ND → NS + ND ≤ 2 ^ 48 →
        E.QueryBound ((NS + Q) + ND) →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1))
          (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds pre.theta l d pb) l) E [] ≤
          (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight
      hpre hw hck hks hT hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun A E NS ND Q W hLo hHi hQ hW =>
    simBound_prob_setup_bits_124 (T := T) hS hLo hHi (hb A E _ _ hQ hW)⟩

/-- **Simultaneous knowledge soundness after an arbitrary setup** (multi-key / multi-hop): any
setup `gen` with at most `NG` queries followed by `adv` with at most `Q` queries and transcript load
at most `W`. -/
theorem
    verifyBytesPinned_knowledgeField_multi_sim_afterSetup_checked_unique_plain_field_base_tight
    {P : Profile} {pre : Preset} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hfri : pre.friOk P = true)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 pre.listBound P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (K : Type) (gen : OracleComp ByteAns K) (NG : ℕ), gen.QueryBound NG →
        ∀ (A : Type) (adv : K → OracleComp ByteAns A) (Q W : ℕ),
          (∀ k, (adv k).QueryBound Q) →
          (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          prob (fun _ l => LogInvalidAccepted P k₀ verifyM
              (fun l d pb =>
                ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds pre.theta l d pb) l)
            (afterSetup gen adv) [] ≤
            ((5 * (NG + Q) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((NG * (P.bounds.shards + 1) + W + (NG + Q) * 9 + SQ + NT : ℕ) : ℝ) ^ 2 /
                2 ^ 257 +
              hybridLossCost (NG * (P.bounds.shards + 1) + W + (NG + Q) * 9) (NG + Q) := by
  intro N NT SQ
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight
      hpre hw hck hks hT hfri hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, fun K gen NG hG A adv Q W hQ hW =>
    h _ (afterSetup gen adv) (NG + Q) _ (queryBound_afterSetup hG hQ)
      (queryCost_afterSetup_load hG hW)⟩

/-! ## Bundled key-checker entry points (`keyChecksPinned` and `keyChecksPinnedImported`) -/

/-- **Simultaneous tight extraction directly from CertiFRI's bundled `Profile.keyChecksPinned`**
for `pre = .balanced ∨ pre = .ultraZk`. -/
theorem
    verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight_of_check
    {P : Profile} {pre : Preset} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hkc : P.keyChecksPinned pre k₀ T balance true = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k₀ sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k₀ verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds pre.theta l d pb) l) E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  obtain ⟨sys', hks', hw, hck, hT, hsysOk⟩ := keyChecksPinned_spec hkc
  rw [hks] at hks'; cases hks'
  obtain ⟨-, hfri, hadm, hpinOk, hmainOk, -, hpl⟩ := pinnedSysOk_spec hsysOk
  exact verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight
    hpre hw hck hks hT hfri hadm hpinOk hmainOk (hpl rfl) s₀

/-- **Simultaneous tight extraction directly from CertiFRI's bundled
`Profile.keyChecksPinnedImported`** (matching `segOuterVerify_pinned_source_sound_bits_124` for
hop 1 `segHopProfile` and `tiling2KeyChecksPinned_of_run` for hops 2–3 `tiling2HopProfile`),
together with the canonical key-binding equalities for `vkBytes`. -/
theorem
    verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight_of_imported
    {P : Profile} {pre : Preset} {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hdec : decodeKey vkBytes = some k) (hks : k.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k sys T P.bounds pre.theta l d pb) l) E [] ≤
          ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
            hybridLossCost (W + Q * 9) Q := by
  obtain ⟨k', sys', hdec', hks', hw, hck, hT, hroot, hsysOk⟩ := keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hks] at hks'; cases hks'
  obtain ⟨-, hfri, hadm, hpinOk, hmainOk, -, hpl⟩ := pinnedSysOk_spec hsysOk
  have hkd : keyWith k (FixedKeygen.fixedRoot sys T) = k := keyWith_eq_self hroot
  have hsysW := toPinnedSystem_keyWith hks hroot
  have hck' : (keyWith k default).check = true := by
    rw [keyWith_check k default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdecE : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  refine ⟨hkd, ?_, fun G c m p => verifyBytesPinnedOf_congr_key (hdec.trans hdecE.symm) c m p, ?_⟩
  · rw [FixedKeygenEq.run_keygenBytes, hkd]
  · exact verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight
      (sys := sys.withFixedCommit default) hpre hw hck' (hsysW default) hT hfri hadm hpinOk
      hmainOk (hpl rfl) s₀

/-- **124-bit simultaneous extraction directly from `Profile.keyChecksPinnedImported`** for
`P.bounds.shards ≤ 2 ^ 16` and `pre = .balanced ∨ pre = .ultraZk`. -/
theorem
    verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_bits_124_of_imported
    {P : Profile} {pre : Preset} {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk) (hS : P.bounds.shards ≤ 2 ^ 16)
    (hdec : decodeKey vkBytes = some k) (hks : k.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ), E.QueryBound Q →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => LogInvalidAccepted P k verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k sys T P.bounds pre.theta l d pb) l) E [] ≤
          (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨k', sys', hdec', hks', hw, -, hT, hroot, -⟩ := keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hks] at hks'; cases hks'
  obtain ⟨h1, h2, h3, verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight_of_imported
      hpre hdec hks hkc s₀
  exact ⟨h1, h2, h3, verifyM, hv, fun A E Q W hQ hW =>
    simBound_prob_bits_124 (sys := sys.withFixedCommit default) hw
      (toPinnedSystem_keyWith hks hroot default) hT hS (hb A E Q W hQ hW)⟩

/-- **124-bit simultaneous extraction directly from `Profile.keyChecksPinnedImported`** in the
setup+verifier work shape, for `P.bounds.shards ≤ 2 ^ 16` and `pre = .balanced ∨ pre = .ultraZk`. -/
theorem
    verifyBytesPinned_knowledgeField_multi_sim_setup_bits_124_of_imported
    {P : Profile} {pre : Preset} {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk) (hS : P.bounds.shards ≤ 2 ^ 16)
    (hdec : decodeKey vkBytes = some k) (hks : k.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) (s₀ : Digest) :
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        P.verifyBytesPinnedOf G (encodeKey k) claimsBytes messagesBytes proofBytes) ∧
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (NS ND Q W : ℕ),
        NT + (NT + N) ≤ NS + ND → NS + ND ≤ 2 ^ 48 →
        E.QueryBound ((NS + Q) + ND) →
        E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1))
          (NS * (P.bounds.shards + 1) + W + ND * (P.bounds.shards + 1)) →
        prob (fun _ l => LogInvalidAccepted P k verifyM
            (fun l d pb =>
              ExtractedFieldPlainBaseValidBytes k sys T P.bounds pre.theta l d pb) l) E [] ≤
          (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨h1, h2, h3, verifyM, hv, hb⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight_of_imported
      hpre hdec hks hkc s₀
  exact ⟨h1, h2, h3, verifyM, hv, fun A E NS ND Q W hLo hHi hQ hW =>
    simBound_prob_setup_bits_124 (T := T) hS hLo hHi (hb A E _ _ hQ hW)⟩

/-! ## Axiom fences -/

/-- info: 'Ix.Cert.MultiStark.MultiAritySim.prob_logInvalidAcceptedMulti_field_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_logInvalidAcceptedMulti_field_le

/-- info: 'Ix.Cert.MultiStark.MultiAritySim.verifyBytesPinned_knowledgeField_multi_sim_of_pcs_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinned_knowledgeField_multi_sim_of_pcs_tight

/-- info: 'Ix.Cert.MultiStark.MultiAritySim.verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight

/-- info: 'Ix.Cert.MultiStark.MultiAritySim.verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_bits_124

/-- info: 'Ix.Cert.MultiStark.MultiAritySim.verifyBytesPinned_knowledgeField_multi_sim_setup_bits_124_of_imported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinned_knowledgeField_multi_sim_setup_bits_124_of_imported

end Ix.Cert.MultiStark.MultiAritySim

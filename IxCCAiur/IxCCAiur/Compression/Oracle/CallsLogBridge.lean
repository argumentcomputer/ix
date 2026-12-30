import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Oracle.Wb.TranscriptG
import IxCCAiur.Compression.Oracle.Wb.MmcsG
import IxCCAiur.Compression.Oracle.Wb.EntryBuffersG
import IxCCAiur.Compression.Oracle.Wb.AcceptG
import IxCCAiur.Compression.Oracle.Wb.StructG
import IxCCAiur.Compression.WireBridge.PcsCommit
import IxCCAiur.Compression.WireBridge.PcsInput
import IxCCAiur.Compression.WireBridge.PcsCommitsAgree
import IxCCAiur.Compression.WireBridge.PcsCommitsMulti
import IxCCAiur.Compression.WireBridge.PcsTranscriptMulti

/-! # Query-Coverage Bridge from `*GWithLog` Traces to `FixedCheckM` (`CallsLogBridge`)

Proves that the `CompressWrapPureG.OracleTrace` recorded by `CallsLogBase`'s `*GWithLog` verifier
mirror covers every `Cryptix.CertiFRI.P3.DomainSep.KeyedInput` query executed by
`Ix.Cert.Aggr.FixedCheckM` against an arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn`, bridging directly into
`CallsLogBase.pinnedBatchCheckWeakM_complete_of_aggrChildTrace`:

1. **Trace combinators and `FixedCheckM` evaluation lemmas:** monotonicity helpers for
   `logPure`/`logBind`/`logMap`, `List.Subset` on `tr.map Prod.fst`, `MerkleRO.allM`, and
   `OracleComp.run` equations for the sequential `FixedCheckM` helper computations.
2. **Transcript and challenger query coverage:** extends
   `CallsLogBase.runQueries_sampleWordM_eq_chSample8GWithLog` to exact query-list equalities for
   `sampleBaseWithM`, `sampleExt3M`, `sampleExtM`, `sampleBitsM`, `checkWitnessM`,
   `sampleExtManyM`, `sampleIndicesM`, `lookupChallengesM`, `pinnedFiatShamirGWithLog`,
   `batchFiatShamirGWithLog`, `batchChallengesGWithLog`, `mainChallengesM` /
   `shardFiatShamirGWithLog`, `commitPhaseM` / `pcsBetasGWithLog`, and both binary and multi-arity
   PCS transcript tails (`transcriptTailTensorM`, `transcriptTailTensorMultiM`).
3. **MMCS query coverage:** proves that `leafHashAtGWithLog`, `compressOrderedGWithLog`,
   `injectMaybeGWithLog`, `frontierLeavesGWithLog`, `frontierLevelFuelGWithLog`,
   `frontierFoldGWithLog`, and `mmcsVerifyMultiGWithLog` cover every `leafInput` and `nodeInput`
   query of `FixedCheckM.prunedVerifyM` (both `restorePathsM` and `verifyOpeningsM`) for both base
   (`Goldilocks`) and flattened cubic-extension (`GoldilocksExt3`) rows, together with
   `verifyCommitMultiGWithLog` coverage of `commitChecksM` and `commitChecksMultiM`.
4. **PCS, shard, batch, root, and child-verifier coverage:** composes transcript, input-MMCS, and
   commit-MMCS coverage through `pcsFriVerifyGWithLog`, `verifyShardWithFloorGWithLog`,
   `verifyShardsWithFloorGWithLog`, `verifyBatchWithFloorGWithLog`,
   `verifyBatchBytesCoreGWithLog`, `verifyRootBytesWithFloorGWithLog`, and
   `aggrVerifyChildBytesGWithLog` up to
   `pinnedBatchCheckWeakQueries` and `pinnedBatchCheckWeakM_complete_of_aggrVerifyChildBytesG`.

All public declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false
set_option exponentiation.threshold 300

namespace CallsLogBridge

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG
  RecursionEntryPure WireBridge WireBridge.Frontier CallsLogBase
open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.MerkleRO
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Encoding Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteQueries
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Ix.Cert.Aggr.Recursion (CallsLogged)
open Ix.Cert.Aggr.FixedCheckM (runQueries sampleBytesM sampleWordM sampleBaseWithM sampleExt3M
  sampleExtM sampleBitsM checkWitnessM sampleIndicesM sampleExtManyM commitPhaseM
  tensorScheduleSampleM tailAfterScheduleM transcriptTailTensorM transcriptTailTensorMultiM
  prunedVerifyM inputChecksM commitChecksM commitChecksMultiM verifyWithTensorM
  verifyWithTensorMultiM verifyFromTensorM verifyFromTensorMultiArityM mainChallengesM
  lookupChallengesM checkAfterChallengesPinnedM shardOkPinnedWithM verifyBatchPinnedWithM
  pinnedBatchCheckWithM pinnedBatchCheckWeakM pinnedBatchCheckQueries pinnedBatchCheckWeakQueries
  runQueries_pure runQueries_query runQueries_bind runQueries_mapQueries runQueries_allM_subset)

/-! ## Section 1: Trace Combinators and `FixedCheckM` Evaluation Helpers -/

@[simp] theorem fst_logPure {α : Type} (a : α) : (logPure a).1 = a := rfl

@[simp] theorem fst_logBind {α β : Type} (ma : α × OracleTrace) (f : α → β × OracleTrace) :
    (logBind ma f).1 = (f ma.1).1 := rfl

@[simp] theorem fst_logMap {α β : Type} (g : α → β) (ma : α × OracleTrace) :
    (logMap g ma).1 = g ma.1 := rfl

@[simp] theorem map_fst_logPure {α : Type} (a : α) :
    (logPure a).2.map Prod.fst = [] := rfl

@[simp] theorem map_fst_logBind {α β : Type} (ma : α × OracleTrace) (f : α → β × OracleTrace) :
    (logBind ma f).2.map Prod.fst = ma.2.map Prod.fst ++ (f ma.1).2.map Prod.fst :=
  List.map_append

@[simp] theorem map_fst_logMap {α β : Type} (g : α → β) (ma : α × OracleTrace) :
    (logMap g ma).2.map Prod.fst = ma.2.map Prod.fst := rfl

theorem mem_map_fst_iff {tr : OracleTrace} {x : DomainSep.KeyedInput} :
    x ∈ tr.map Prod.fst ↔ ∃ d : Digest, (x, d) ∈ tr := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hmem, rfl⟩ := List.mem_map.mp h
    exact ⟨b, hmem⟩
  · rintro ⟨d, hd⟩
    exact List.mem_map.mpr ⟨(x, d), hd, rfl⟩

theorem mem_map_fst_of_mem {tr : OracleTrace} {x : DomainSep.KeyedInput} {d : Digest}
    (h : (x, d) ∈ tr) : x ∈ tr.map Prod.fst :=
  mem_map_fst_iff.mpr ⟨d, h⟩

theorem subset_map_fst_iff {qs : List DomainSep.KeyedInput} {tr : OracleTrace} :
    qs ⊆ tr.map Prod.fst ↔ ∀ x ∈ qs, ∃ d : Digest, (x, d) ∈ tr :=
  ⟨fun h _ hx => mem_map_fst_iff.mp (h hx), fun h x hx => mem_map_fst_iff.mpr (h x hx)⟩

theorem map_fst_subset_of_subset {tr₁ tr₂ : OracleTrace} (h : tr₁ ⊆ tr₂) :
    tr₁.map Prod.fst ⊆ tr₂.map Prod.fst :=
  List.map_subset Prod.fst h

theorem subset_logBind_left {α β : Type} (ma : α × OracleTrace) (f : α → β × OracleTrace) :
    ma.2 ⊆ (logBind ma f).2 :=
  List.subset_append_left _ _

theorem subset_logBind_right {α β : Type} (ma : α × OracleTrace) (f : α → β × OracleTrace) :
    (f ma.1).2 ⊆ (logBind ma f).2 :=
  List.subset_append_right _ _

theorem subset_logMap {α β : Type} (g : α → β) (ma : α × OracleTrace) :
    ma.2 ⊆ (logMap g ma).2 :=
  List.Subset.refl _

private theorem logBind_ite_step {α β : Type} {f : α} {run : α × OracleTrace} {bad : β}
    {k : α → β × OracleTrace} {p : α → Bool} {r : β → Prop}
    (hfst : run.1 = f) (hbad : ¬ r bad)
    (hok : r (logBind run (fun a => if p a then logPure bad else k a)).1) :
    p f = false ∧ r (k f).1 ∧ run.2 ⊆ (logBind run (fun a => if p a then logPure bad else k a)).2 ∧
      (k f).2 ⊆ (logBind run (fun a => if p a then logPure bad else k a)).2 := by
  cases hp : p f with
  | true =>
    simp only [fst_logBind, hfst, hp, ↓reduceIte, fst_logPure] at hok
    exact absurd hok hbad
  | false =>
    refine ⟨rfl, ?_, List.subset_append_left _ _, ?_⟩
    · simpa only [fst_logBind, hfst, hp, Bool.false_eq_true, ↓reduceIte] using hok
    · intro e he
      exact List.mem_append_right _ (by simpa only [hfst, hp, Bool.false_eq_true, ↓reduceIte] using he)

private theorem runQueries_allM_map_subset {X : Type*} {Y : X → Type*} {γ : Type*}
    (G : ∀ x, Y x) (xs : List γ) (f : γ → OracleComp Y Bool) {qs : List X}
    (h : ∀ a ∈ xs, runQueries G (f a) ⊆ qs) :
    runQueries G (MerkleRO.allM (xs.map f)) ⊆ qs := by
  intro q hq
  obtain ⟨c, hc, hqc⟩ := runQueries_allM_subset G (xs.map f) q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  exact h a ha hqc

private theorem runQueries_ite_false_subset {X : Type*} {Y : X → Type*} (G : ∀ x, Y x)
    (b : Bool) (c : OracleComp Y Bool) {qs : List X} (h : b = true → runQueries G c ⊆ qs) :
    runQueries G (if b then c else .pure false) ⊆ qs := by
  cases b
  · exact List.nil_subset _
  · exact h rfl

private theorem foldl_observe3_eq_observeAll (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (ms : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    ms.foldl Cryptix.CertiFRI.P3.ChallengerState.observe3 s =
      (challengerOf .v6Batch G).observeAll s ms := rfl

private theorem observe3_eq_observe (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    s.observe3 o = (challengerOf .v6Batch G).observe s o := rfl

/-- `FixedCheckM.sampleBytesM` computes `ChallengerState.sampleBytes` against `G`. -/
theorem run_sampleBytesM (sep : DomainSep) (G : ByteOracleFn) :
    ∀ (count : Nat) (shift acc : UInt64) (s : Cryptix.CertiFRI.P3.ChallengerState),
      (sampleBytesM sep count shift acc s).run G =
        Cryptix.CertiFRI.P3.ChallengerState.sampleBytes (transcriptOf sep G) count shift acc s
  | 0, _, _, _ => rfl
  | count + 1, shift, acc, s => by
    unfold sampleBytesM Cryptix.CertiFRI.P3.ChallengerState.sampleBytes
    rcases ho : s.output with _ | ⟨b, rest⟩
    · rw [run_bind, run_query, sampleByte_of_output_nil sep G ho]
      exact run_sampleBytesM sep G count _ _ _
    · rw [run_sampleBytesM sep G count _ _ _]
      unfold Cryptix.CertiFRI.P3.ChallengerState.sampleByte
      rw [ho]

/-- `FixedCheckM.sampleWordM` computes `ChallengerState.sampleWord` against `G`. -/
theorem run_sampleWordM (sep : DomainSep) (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) :
    (sampleWordM sep s).run G = Cryptix.CertiFRI.P3.ChallengerState.sampleWord (transcriptOf sep G) s :=
  run_sampleBytesM sep G 8 0 0 s

/-- `FixedCheckM.sampleBaseWithM` computes `ChallengerState.sampleBaseWith` against `G`. -/
theorem run_sampleBaseWithM (sep : DomainSep) (G : ByteOracleFn) :
    ∀ (n : Nat) (s : Cryptix.CertiFRI.P3.ChallengerState),
      (sampleBaseWithM sep n s).run G =
        Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith (transcriptOf sep G) n s
  | 0, _ => rfl
  | n + 1, s => by
    unfold sampleBaseWithM Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith
    cases hs : s.exhausted
    · simp only [Bool.false_eq_true, ↓reduceIte, run_bind, run_sampleWordM]
      cases Goldilocks.ofCanonical?
          (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (transcriptOf sep G) s).1 with
      | some a => rfl
      | none => exact run_sampleBaseWithM sep G n _
    · rfl

/-- `FixedCheckM.sampleExt3M` computes `ChallengerState.sampleExt3?` against `G`. -/
theorem run_sampleExt3M (sep : DomainSep) (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) :
    (sampleExt3M sep s).run G =
      Cryptix.CertiFRI.P3.ChallengerState.sampleExt3? (transcriptOf sep G) s := by
  unfold sampleExt3M Cryptix.CertiFRI.P3.ChallengerState.sampleExt3? Cryptix.CertiFRI.P3.ChallengerState.sampleBase
  rw [run_bind, run_sampleBaseWithM]
  cases Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith (transcriptOf sep G)
      Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel s with
  | none => rfl
  | some p =>
    dsimp only
    rw [run_bind, run_sampleBaseWithM]
    cases Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith (transcriptOf sep G)
        Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel p.2 with
    | none => rfl
    | some q =>
      dsimp only
      rw [run_bind, run_sampleBaseWithM]
      cases Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith (transcriptOf sep G)
          Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel q.2 <;> rfl

/-- `FixedCheckM.sampleExtM` computes `(challengerOf sep G).sampleExt`. -/
theorem run_sampleExtM (sep : DomainSep) (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) :
    (sampleExtM sep s).run G = (challengerOf sep G).sampleExt s := by
  unfold sampleExtM
  rw [run_bind, run_sampleExt3M, run_pure]
  show _ = Cryptix.CertiFRI.P3.ChallengerState.sampleExt3 (transcriptOf sep G) s
  unfold Cryptix.CertiFRI.P3.ChallengerState.sampleExt3
  cases Cryptix.CertiFRI.P3.ChallengerState.sampleExt3? (transcriptOf sep G) s <;> rfl

/-- `FixedCheckM.sampleBitsM` computes `(challengerOf sep G).sampleBits`. -/
theorem run_sampleBitsM (sep : DomainSep) (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (bits : Nat) :
    (sampleBitsM sep s bits).run G = (challengerOf sep G).sampleBits s bits := by
  unfold sampleBitsM
  rw [run_bind, run_sampleWordM, run_pure]
  rfl

/-- `FixedCheckM.checkWitnessM` computes `(challengerOf sep G).checkWitness`. -/
theorem run_checkWitnessM (sep : DomainSep) (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (bits : Nat) (w : Goldilocks) :
    (checkWitnessM sep s bits w).run G = (challengerOf sep G).checkWitness s bits w := by
  unfold checkWitnessM Challenger.checkWitness
  cases hs : s.exhausted
  · have hok : (challengerOf sep G).ok s = true := by
      simp [challengerOf, challenger3With, hs]
    simp only [Bool.false_eq_true, ↓reduceIte, hok, Bool.not_true]
    by_cases hb : bits = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte, run_bind, run_sampleBitsM, run_pure]
      rfl
  · simp [challengerOf, challenger3With, hs]

/-- `FixedCheckM.sampleIndicesM` computes `(challengerOf sep G).sampleIndices`. -/
theorem run_sampleIndicesM (sep : DomainSep) (G : ByteOracleFn) (bits : Nat) :
    ∀ (count : Nat) (s : Cryptix.CertiFRI.P3.ChallengerState),
      (sampleIndicesM sep bits count s).run G = (challengerOf sep G).sampleIndices bits count s
  | 0, _ => rfl
  | count + 1, s => by
    unfold sampleIndicesM Challenger.sampleIndices
    rw [run_bind, run_sampleBitsM]
    dsimp only
    rw [run_bind, run_sampleIndicesM sep G bits count _, run_pure]

/-- `FixedCheckM.sampleExtManyM` computes `Fri.sampleExtMany`. -/
theorem run_sampleExtManyM (sep : DomainSep) (G : ByteOracleFn) :
    ∀ (k : Nat) (s : Cryptix.CertiFRI.P3.ChallengerState),
      (sampleExtManyM sep k s).run G = Fri.sampleExtMany (challengerOf sep G) k s
  | 0, _ => rfl
  | k + 1, s => by
    unfold sampleExtManyM Fri.sampleExtMany
    rw [run_bind, run_sampleExtM]
    dsimp only
    rw [run_bind, run_sampleExtManyM sep G k _, run_pure]

/-- `FixedCheckM.commitPhaseM` computes `Fri.commitPhase`. -/
theorem run_commitPhaseM (sep : DomainSep) (G : ByteOracleFn) (bits : Nat)
    (commits : Array Digest) (wits : Array Goldilocks) :
    ∀ (rounds : Nat) (s : Cryptix.CertiFRI.P3.ChallengerState),
      (commitPhaseM sep bits commits wits rounds s).run G =
        Fri.commitPhase (challengerOf sep G) bits commits wits rounds s
  | 0, _ => rfl
  | i + 1, s => by
    unfold commitPhaseM Fri.commitPhase
    rw [run_bind, run_commitPhaseM sep G bits commits wits i s]
    dsimp only
    rw [run_bind, run_checkWitnessM]
    rw [run_bind, run_sampleExtM, run_pure]
    rfl

/-- `FixedCheckM.tensorScheduleSampleM` computes `TensorSchedule.sample`. -/
theorem run_tensorScheduleSampleM (sep : DomainSep) (G : ByteOracleFn)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (mw mo : Nat) :
    (tensorScheduleSampleM sep s mw mo).run G =
      TensorSchedule.sample (challengerOf sep G) s mw mo := by
  unfold tensorScheduleSampleM TensorSchedule.sample
  rw [run_bind, run_sampleExtManyM]
  dsimp only
  rw [run_bind, run_sampleExtManyM, run_pure]

/-- `FixedCheckM.tailAfterScheduleM` computes `ByteQueries.tailAfterSchedule`. -/
theorem run_tailAfterScheduleM {InputProof CommitProof : Type} (sep : DomainSep) (G : ByteOracleFn)
    (params : FriParams) (shape : ClaimShape)
    (proof : Cryptix.CertiFRI.FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof)
    (rounds : Nat) (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    (sched : TensorSchedule GoldilocksExt3 × Cryptix.CertiFRI.P3.ChallengerState) :
    (tailAfterScheduleM sep params shape proof rounds finalMsg sched).run G =
      tailAfterSchedule (challengerOf sep G) params shape proof rounds finalMsg sched := by
  unfold tailAfterScheduleM tailAfterSchedule
  rw [run_bind, run_commitPhaseM]
  dsimp only
  rw [run_bind, run_checkWitnessM, run_bind, run_sampleIndicesM, run_pure]
  rfl

/-- `FixedCheckM.transcriptTailTensorM` computes `Fri.transcriptTailTensor`. -/
theorem run_transcriptTailTensorM {InputProof CommitProof : Type} (sep : DomainSep)
    (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams) (shape : ClaimShape)
    (proof : Cryptix.CertiFRI.FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    (transcriptTailTensorM sep s params shape proof).run G =
      transcriptTailTensor (challengerOf sep G) s params shape proof := by
  unfold transcriptTailTensorM
  rw [run_bind, run_tensorScheduleSampleM, run_tailAfterScheduleM]
  rfl

/-- `FixedCheckM.transcriptTailTensorMultiM` computes `Fri.transcriptTailTensorMulti`. -/
theorem run_transcriptTailTensorMultiM {InputProof CommitProof : Type} (sep : DomainSep)
    (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams) (shape : ClaimShape)
    (arities : List Nat)
    (proof : Cryptix.CertiFRI.FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    (transcriptTailTensorMultiM sep s params shape arities proof).run G =
      transcriptTailTensorMulti (challengerOf sep G) s params shape arities proof := by
  unfold transcriptTailTensorMultiM
  rw [run_bind, run_tensorScheduleSampleM, run_tailAfterScheduleM]
  rfl

/-- `FixedCheckM.mainChallengesM` computes `Stark.mainChallenges`. -/
theorem run_mainChallengesM (sep : DomainSep) (G : ByteOracleFn)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (proof : Cryptix.CertiFRI.P3.Wire.ShardProof) :
    (mainChallengesM sep s proof).run G = mainChallenges (challengerOf sep G) s proof := by
  unfold mainChallengesM mainChallenges
  rw [run_bind, run_sampleExtM]
  dsimp only
  rw [run_bind, run_sampleExtM, run_pure]
  rfl

/-- `FixedCheckM.lookupChallengesM` computes `Stark.lookupChallenges`. -/
theorem run_lookupChallengesM (sep : DomainSep) (G : ByteOracleFn)
    (s : Cryptix.CertiFRI.P3.ChallengerState) :
    (lookupChallengesM sep s).run G = lookupChallenges (challengerOf sep G) s := by
  unfold lookupChallengesM lookupChallenges
  rw [run_bind, run_sampleExtM]
  dsimp only
  rw [run_bind, run_sampleExtM, run_pure]
  rfl

/-! ## Section 2: Transcript and Challenger Query Coverage -/

/-- Under `ChallengerRel st s` and acceptance with fuel `k ≤ fuel`, `chSampleGlFuelGWithLog` records
the exact query list of `FixedCheckM.sampleBaseWithM .v6Batch fuel s`. -/
theorem runQueries_sampleBaseWithM_eq_chSampleGlFuelGWithLog (G : ByteOracleFn) :
    ∀ (k fuel : Nat) {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState},
      k ≤ fuel → ChallengerRel st s → (chSampleGlFuelG G k st).ok = 1 →
      runQueries G (sampleBaseWithM .v6Batch fuel s) =
        (chSampleGlFuelGWithLog G k st).2.map Prod.fst
  | 0, _, _, _, _, _, hok => by simp [chSampleGlFuelG] at hok
  | k + 1, fuel, st, s, hle, hrel, hok => by
    obtain ⟨fuel', rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hvW, hwEq, hrel'⟩ := chSample8G_eq_sampleWord G hrel
    have hlt64 : u64BytesToNat (chSample8G G st).word < 2 ^ 64 := u64BytesToNat_lt _ hvW
    have hp3_toNat :
        (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (transcriptOf .v6Batch G) s).1.toNat =
          u64BytesToNat (chSample8G G st).word := by
      rw [← hwEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    have hval := (chSample8GWithLog_tracks st).val_eq G
    have hq8 := runQueries_sampleWordM_eq_chSample8GWithLog G hrel
    unfold sampleBaseWithM chSampleGlFuelGWithLog
    unfold chSampleGlFuelG at hok
    simp only [hrel.notExhausted, Bool.false_eq_true, ↓reduceIte, runQueries_bind,
      run_sampleWordM, map_fst_logBind, hval, hq8]
    congr 1
    by_cases hltP : glLtPBytes (chSample8G G st).word = 1
    · have hltU64 : (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (transcriptOf .v6Batch G) s).1 <
          (18446744069414584321 : UInt64) := by
        rw [UInt64.lt_iff_toNat_lt, hp3_toNat]
        exact (glLtPBytes_eq_one_iff hvW).mp hltP
      simp only [hltP, beq_self_eq_true, ↓reduceIte, map_fst_logPure, Goldilocks.ofCanonical?,
        hltU64, ↓reduceDIte, runQueries_pure]
    · have hbf : (glLtPBytes (chSample8G G st).word == 1) = false := beq_false_of_ne hltP
      have hgeU64 : ¬ (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (transcriptOf .v6Batch G) s).1 <
          (18446744069414584321 : UInt64) := by
        rw [UInt64.lt_iff_toNat_lt, hp3_toNat]
        exact fun h => hltP ((glLtPBytes_eq_one_iff hvW).mpr h)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      simp only [Goldilocks.ofCanonical?, hgeU64, ↓reduceDIte]
      exact runQueries_sampleBaseWithM_eq_chSampleGlFuelGWithLog G k fuel' (by omega) hrel' hok

/-- `chSampleGlGWithLog` records the exact query list of
`sampleBaseWithM .v6Batch ChallengerState.rejectionFuel s`. -/
theorem runQueries_sampleBaseM_eq_chSampleGlGWithLog (G : ByteOracleFn)
    {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) (hok : (chSampleGlG G st).ok = 1) :
    runQueries G (sampleBaseWithM .v6Batch Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel s) =
      (chSampleGlGWithLog G st).2.map Prod.fst :=
  runQueries_sampleBaseWithM_eq_chSampleGlFuelGWithLog G 64
    Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel (by decide) hrel hok

/-- `chSampleExtGWithLog` records the exact query list of `FixedCheckM.sampleExt3M .v6Batch s`. -/
theorem runQueries_sampleExt3M_eq_chSampleExtGWithLog (G : ByteOracleFn)
    {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) (hok : (chSampleExtG G st).ok = 1) :
    runQueries G (sampleExt3M .v6Batch s) = (chSampleExtGWithLog G st).2.map Prod.fst := by
  unfold sampleExt3M chSampleExtGWithLog
  unfold chSampleExtG at hok
  dsimp only at hok ⊢
  rw [runQueries_bind, run_sampleBaseWithM, map_fst_logBind, (chSampleGlGWithLog_tracks st).val_eq G]
  have o0 : (chSampleGlG G st).ok = 1 :=
    (chSampleGlG_ok01 G st).resolve_left fun h => by simp [h] at hok
  have o0f : ((chSampleGlG G st).ok == 0) = false := by simp [o0]
  simp only [o0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  obtain ⟨a0, s1, hs1, -, -, -, -, hrel1⟩ := chSampleGlG_eq_sampleBaseStrict G hrel o0
  rw [runQueries_sampleBaseM_eq_chSampleGlGWithLog G hrel o0]
  congr 1
  rw [show Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith (transcriptOf .v6Batch G)
      Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel s = some (a0, s1) from hs1]
  dsimp only
  set st1 := (chSampleGlG G st).state
  rw [runQueries_bind, run_sampleBaseWithM, map_fst_logBind,
    (chSampleGlGWithLog_tracks st1).val_eq G]
  have o1 : (chSampleGlG G st1).ok = 1 :=
    (chSampleGlG_ok01 G st1).resolve_left fun h => by simp [h] at hok
  have o1f : ((chSampleGlG G st1).ok == 0) = false := by simp [o1]
  simp only [o1f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  obtain ⟨a1, s2, hs2, -, -, -, -, hrel2⟩ := chSampleGlG_eq_sampleBaseStrict G hrel1 o1
  rw [runQueries_sampleBaseM_eq_chSampleGlGWithLog G hrel1 o1]
  congr 1
  rw [show Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith (transcriptOf .v6Batch G)
      Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel s1 = some (a1, s2) from hs2]
  dsimp only
  set st2 := (chSampleGlG G st1).state
  have o2 : (chSampleGlG G st2).ok = 1 :=
    (chSampleGlG_ok01 G st2).resolve_left fun h => by simp [h] at hok
  obtain ⟨a2, s3, hs3, -, -, -, -, -⟩ := chSampleGlG_eq_sampleBaseStrict G hrel2 o2
  rw [runQueries_bind, run_sampleBaseWithM,
    show Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith (transcriptOf .v6Batch G)
      Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel s2 = some (a2, s3) from hs3,
    runQueries_pure, List.append_nil, map_fst_logMap]
  exact runQueries_sampleBaseM_eq_chSampleGlGWithLog G hrel2 o2

/-- `chSampleExtGWithLog` records the exact query list of `FixedCheckM.sampleExtM .v6Batch s`. -/
theorem runQueries_sampleExtM_eq_chSampleExtGWithLog (G : ByteOracleFn)
    {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) (hok : (chSampleExtG G st).ok = 1) :
    runQueries G (sampleExtM .v6Batch s) = (chSampleExtGWithLog G st).2.map Prod.fst := by
  simp only [sampleExtM, runQueries_bind, runQueries_pure, List.append_nil]
  exact runQueries_sampleExt3M_eq_chSampleExtGWithLog G hrel hok

/-- `chSampleBitsGWithLog` records the exact query list of `FixedCheckM.sampleBitsM .v6Batch s`. -/
theorem runQueries_sampleBitsM_eq_chSampleBitsGWithLog (G : ByteOracleFn)
    {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) (bits : Nat) :
    runQueries G (sampleBitsM .v6Batch s bits) = (chSampleBitsGWithLog G st bits).2.map Prod.fst := by
  simp only [sampleBitsM, chSampleBitsGWithLog, runQueries_bind, runQueries_pure, List.append_nil,
    map_fst_logMap]
  exact runQueries_sampleWordM_eq_chSample8GWithLog G hrel

/-- `pcsCheckWitnessGWithLog` records the exact query list of
`FixedCheckM.checkWitnessM .v6Batch s bits g`. -/
theorem runQueries_checkWitnessM_eq_pcsCheckWitnessGWithLog (G : ByteOracleFn) {input : ByteList}
    {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := .nil } s) (bits : Nat)
    {w : U64Bytes} {g : Goldilocks} (hw : U64Rel w g) (hv : ValidU64Bytes w)
    (hsz : s.input.size + 8 ≤ 1024 * 2 ^ 64)
    (hok : (pcsCheckWitnessG G input w bits).ok = 1) :
    runQueries G (checkWitnessM .v6Batch s bits g) =
      (pcsCheckWitnessGWithLog G input w bits).2.map Prod.fst := by
  obtain ⟨hlt, -, -⟩ := pcsCheckWitnessG_sound G hok
  have hltf : (glLtPBytes w == 0) = false := by simp [hlt]
  unfold checkWitnessM pcsCheckWitnessGWithLog
  simp only [hrel.notExhausted, Bool.false_eq_true, ↓reduceIte, hltf]
  by_cases hb0 : bits = 0
  · subst hb0
    simp only [↓reduceIte, runQueries_pure, beq_self_eq_true]
    split <;> rfl
  · have hbf : (bits == 0) = false := beq_false_of_ne hb0
    simp only [hb0, hbf, Bool.false_eq_true, ↓reduceIte, runQueries_bind, runQueries_pure,
      List.append_nil, map_fst_logMap]
    have hY : u64BytesOnto w .nil = ofUInt8List (obs3Bytes (.base g :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
      rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_w8 hv, w8_of_valid hv,
        obs3Bytes_base, List.append_nil]
      congr 2
    have hrel1 := challengerRel_absorb hrel (obs3Bytes (.base g :
      Observation Goldilocks GoldilocksExt3 Digest)) (by
        rw [observeBytes_size, obs3Bytes_size]
        simpa [obs3Width] using hsz)
    rw [← hY, show s.observeBytes (obs3Bytes (.base g)) = s.observe3 (.base g) from
      (challengerOf_observe G s (.base g)).symm] at hrel1
    exact runQueries_sampleBitsM_eq_chSampleBitsGWithLog G hrel1 bits

/-- `sampleExtNGWithLog` records the exact query list of
`FixedCheckM.sampleExtManyM .v6Batch k s`. -/
theorem runQueries_sampleExtManyM_eq_sampleExtNGWithLog (G : ByteOracleFn) :
    ∀ (k : Nat) {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState},
      ChallengerRel st s → (sampleExtNG G st k).ok = 1 →
      runQueries G (sampleExtManyM .v6Batch k s) =
        (sampleExtNGWithLog G st k).2.map Prod.fst
  | 0, _, _, _, _ => rfl
  | k + 1, st, s, hrel, hok => by
    unfold sampleExtManyM sampleExtNGWithLog
    unfold sampleExtNG at hok
    dsimp only at hok ⊢
    rw [runQueries_bind, run_sampleExtM, map_fst_logBind,
      (chSampleExtGWithLog_tracks st).val_eq G]
    have o1 : (chSampleExtG G st).ok = 1 :=
      (chSampleExtG_ok01 G st).resolve_left fun h => by simp [h] at hok
    have o1f : ((chSampleExtG G st).ok == 0) = false := by simp [o1]
    simp only [o1f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨e, s', he, -, -, hrel'⟩ := chSampleExtG_spec G hrel o1
    rw [runQueries_sampleExtM_eq_chSampleExtGWithLog G hrel o1, he]
    dsimp only
    rw [runQueries_bind, runQueries_pure, List.append_nil, map_fst_logMap]
    exact congrArg _ (runQueries_sampleExtManyM_eq_sampleExtNGWithLog G k hrel' hok)

/-- `sampleQueryIndicesGWithLog` records the exact query list of
`FixedCheckM.sampleIndicesM .v6Batch L n s` for `L ≤ 32`. -/
theorem runQueries_sampleIndicesM_eq_sampleQueryIndicesGWithLog (G : ByteOracleFn) (L : Nat)
    (hL : L ≤ 32) :
    ∀ (n : Nat) {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState},
      ChallengerRel st s →
      runQueries G (sampleIndicesM .v6Batch L n s) =
        (sampleQueryIndicesGWithLog G st n L).2.map Prod.fst
  | 0, _, _, _ => rfl
  | n + 1, st, s, hrel => by
    unfold sampleIndicesM sampleQueryIndicesGWithLog
    rw [runQueries_bind, run_sampleBitsM, runQueries_sampleBitsM_eq_chSampleBitsGWithLog G hrel L,
      map_fst_logBind, (chSampleBitsGWithLog_tracks st L).val_eq G, map_fst_logMap,
      runQueries_bind, runQueries_pure, List.append_nil]
    obtain ⟨-, -, -, hrel'⟩ := chSampleBitsG_eq G hrel hL
    exact congrArg _ (runQueries_sampleIndicesM_eq_sampleQueryIndicesGWithLog G L hL n hrel')

/-- List-recursive sequential `OracleComp` implementing `EntryBuffers.commitPhaseLG`, matching the
round order of `pcsBetasGWithLog`. -/
def commitPhaseLM (sep : DomainSep) (bits : Nat) :
    List Digest → List Goldilocks → Cryptix.CertiFRI.P3.ChallengerState →
      OracleComp ByteAns (List GoldilocksExt3 × Bool × Cryptix.CertiFRI.P3.ChallengerState)
  | c :: cs, w :: ws, s =>
    (checkWitnessM sep (s.observe3 (.digest c)) bits w).bind fun pow =>
      (sampleExtM sep pow.2).bind fun beta =>
        (commitPhaseLM sep bits cs ws beta.2).bind fun rest =>
          .pure (beta.1 :: rest.1, pow.1 && rest.2.1, rest.2.2)
  | _, _, s => .pure ([], true, s)

private theorem run_commitPhaseLM (G : ByteOracleFn) (bits : Nat) :
    ∀ (cs : List Digest) (ws : List Goldilocks) (s : Cryptix.CertiFRI.P3.ChallengerState),
      (commitPhaseLM .v6Batch bits cs ws s).run G =
        WireBridgeG.EntryBuffers.commitPhaseLG G bits cs ws s
  | c :: cs, w :: ws, s => by
    unfold commitPhaseLM WireBridgeG.EntryBuffers.commitPhaseLG
    rw [run_bind, run_checkWitnessM]
    dsimp only
    rw [run_bind, run_sampleExtM, run_bind, run_commitPhaseLM G bits cs ws _, run_pure]
    rfl
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

private theorem runQueries_commitPhaseLM_snoc (G : ByteOracleFn) (bits : Nat) (c : Digest)
    (w : Goldilocks) :
    ∀ (cs : List Digest) (ws : List Goldilocks) (s : Cryptix.CertiFRI.P3.ChallengerState),
      cs.length = ws.length →
      let prev := WireBridgeG.EntryBuffers.commitPhaseLG G bits cs ws s
      let pow := (challengerOf .v6Batch G).checkWitness
        (prev.2.2.observe3 (.digest c)) bits w
      runQueries G (commitPhaseLM .v6Batch bits (cs ++ [c]) (ws ++ [w]) s) =
        runQueries G (commitPhaseLM .v6Batch bits cs ws s) ++
          runQueries G (checkWitnessM .v6Batch (prev.2.2.observe3 (.digest c)) bits w) ++
          runQueries G (sampleExtM .v6Batch pow.2)
  | [], [], s, _ => by
    simp [commitPhaseLM, WireBridgeG.EntryBuffers.commitPhaseLG, run_checkWitnessM]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c' :: cs, w' :: ws, s, h => by
    simp only [List.cons_append, commitPhaseLM, WireBridgeG.EntryBuffers.commitPhaseLG,
      runQueries_bind, run_checkWitnessM, run_sampleExtM, runQueries_pure, List.append_nil]
    rw [runQueries_commitPhaseLM_snoc G bits c w cs ws _ (by simpa using h)]
    simp only [List.append_assoc]
    rfl

private theorem runQueries_commitPhaseM_eq_commitPhaseLM (G : ByteOracleFn) (bits : Nat)
    (commits : Array Digest) (wits : Array Goldilocks) :
    ∀ (n : Nat) (s : Cryptix.CertiFRI.P3.ChallengerState), n ≤ commits.size → n ≤ wits.size →
      runQueries G (commitPhaseM .v6Batch bits commits wits n s) =
        runQueries G (commitPhaseLM .v6Batch bits (commits.toList.take n) (wits.toList.take n) s)
  | 0, _, _, _ => by simp [commitPhaseM, commitPhaseLM]
  | n + 1, s, hc, hw => by
    have hc' : commits.toList[n]? = some commits[n] := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
    have hw' : wits.toList[n]? = some wits[n] := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
    have hgc : commits.getD n default = commits[n] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
    have hgw : wits.getD n 0 = wits[n] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
    rw [List.take_add_one, List.take_add_one, hc', hw']
    simp only [Option.toList_some]
    rw [runQueries_commitPhaseLM_snoc G bits _ _ _ _ s (by simp; omega)]
    unfold commitPhaseM
    simp only [runQueries_bind, run_commitPhaseM, run_checkWitnessM, runQueries_pure,
      List.append_nil, List.append_assoc, hgc, hgw,
      WireBridgeG.EntryBuffers.commitPhaseG_eq G bits commits wits n s (by omega) (by omega),
      runQueries_commitPhaseM_eq_commitPhaseLM G bits commits wits n s (by omega) (by omega)]

private theorem runQueries_commitPhaseLM_eq_pcsBetasGWithLog (G : ByteOracleFn) (bits : Nat)
    (hbits : bits ≤ 32) :
    ∀ (comms : MerkleCapList) (ws : U64List) (cs : List Digest) (gs : List Goldilocks)
      (input o : ByteList) (s : Cryptix.CertiFRI.P3.ChallengerState),
      ChallengerRel { input := input, output := o } s →
      LRel CapRel (merkleCapListToList comms) cs →
      LRel U64Rel (u64ListToList ws) gs →
      AllValid (u64ListToList ws) →
      byteListLen input + 40 ≤ 1024 * 2 ^ 64 →
      (pcsBetasG G input comms ws bits).ok = 1 →
      runQueries G (commitPhaseLM .v6Batch bits cs gs s) =
        (pcsBetasGWithLog G input comms ws bits).2.map Prod.fst
  | .nil, .nil, [], [], _, _, _, _, _, _, _, _, _ => rfl
  | .nil, .cons _ _, _, _, _, _, _, _, _, _, _, _, hok => by simp [pcsBetasG] at hok
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, _, hok => by simp [pcsBetasG] at hok
  | .nil, .nil, _ :: _, _, _, _, _, _, hc, _, _, _, _ => by simp [merkleCapListToList, LRel] at hc
  | .nil, .nil, [], _ :: _, _, _, _, _, _, hw, _, _, _ => by simp [u64ListToList, LRel] at hw
  | .cons _ _, .cons _ _, [], _, _, _, _, _, hc, _, _, _, _ => by
    simp [merkleCapListToList, LRel] at hc
  | .cons _ _, .cons _ _, _ :: _, [], _, _, _, _, _, hw, _, _, _ => by
    simp [u64ListToList, LRel] at hw
  | .cons c crest, .cons w wrest, d :: ds, g :: gs, input, o, s, hrel, hc, hw, hv, hsz, hok => by
    obtain ⟨hcd, hc⟩ := hc
    obtain ⟨hwg, hw⟩ := hw
    have hvw : ValidU64Bytes w := hv w (by simp [u64ListToList])
    have hvr : AllValid (u64ListToList wrest) := fun y hy => hv y (by simp [u64ListToList, hy])
    have hcap : capOnto c .nil = ofUInt8List (obs3Bytes (.digest d :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
      rw [hcd, show (ByteList.nil) = ofUInt8List [] from rfl,
        show capOnto (.cons (digestBytesOf d) .nil) (ofUInt8List []) =
          digestBytesOnto (digestBytesOf d) (ofUInt8List []) from rfl,
        onto_digest, obs3Bytes_digest, List.append_nil]
    have hsize := rel_size hrel
    dsimp only at hsize
    have hrel1 := challengerRel_absorb hrel (obs3Bytes (.digest d :
      Observation Goldilocks GoldilocksExt3 Digest)) (by
        rw [observeBytes_size, obs3Bytes_size]; simp only [obs3Width] at *; omega)
    rw [← hcap, show s.observeBytes (obs3Bytes (.digest d)) = s.observe3 (.digest d) from
      (challengerOf_observe G s (.digest d)).symm] at hrel1
    have hsz1 : (s.observe3 (.digest d)).input.size + 8 ≤ 1024 * 2 ^ 64 := by
      rw [show s.observe3 (.digest d) = s.observeBytes (obs3Bytes (.digest d)) from
        challengerOf_observe G s (.digest d), observeBytes_size, obs3Bytes_size]
      simp only [obs3Width]; omega
    unfold commitPhaseLM pcsBetasGWithLog
    unfold pcsBetasG at hok
    dsimp only at hok ⊢
    unfold snocCap at hok ⊢
    set inp1 := byteListAppend input (capOnto c .nil)
    rw [runQueries_bind, run_checkWitnessM, map_fst_logBind,
      (pcsCheckWitnessGWithLog_tracks inp1 w bits).val_eq G]
    have hpw1 : (pcsCheckWitnessG G inp1 w bits).ok = 1 :=
      (pcsCheckWitnessG_ok01 G inp1 w bits).resolve_left fun h => by simp [h] at hok
    have hpwf : ((pcsCheckWitnessG G inp1 w bits).ok == 0) = false := by simp [hpw1]
    simp only [hpwf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    rw [runQueries_checkWitnessM_eq_pcsCheckWitnessGWithLog G hrel1 bits hwg hvw hsz1 hpw1]
    congr 1
    obtain ⟨-, hrelP, hout, -⟩ := pcsCheckWitnessG_bridge G hrel1 hbits hwg hvw hsz1 hpw1
    set pw := pcsCheckWitnessG G inp1 w bits
    rw [runQueries_bind, run_sampleExtM, map_fst_logBind,
      (chSampleExtGWithLog_tracks pw.state).val_eq G]
    have o1 : (chSampleExtG G pw.state).ok = 1 :=
      (chSampleExtG_ok01 G pw.state).resolve_left fun h => by simp [h] at hok
    have o1f : ((chSampleExtG G pw.state).ok == 0) = false := by simp [o1]
    simp only [o1f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨e, s', he, -, -, hrel2⟩ := chSampleExtG_spec G hrelP o1
    have hl2 := chSampleExtG_len G pw.state hout o1
    rw [runQueries_sampleExtM_eq_chSampleExtGWithLog G hrelP o1, he]
    congr 1
    rw [runQueries_bind, runQueries_pure, List.append_nil, map_fst_logMap]
    exact runQueries_commitPhaseLM_eq_pcsBetasGWithLog G bits hbits crest wrest ds gs
      (chSampleExtG G pw.state).state.input (chSampleExtG G pw.state).state.output s'
      hrel2 hc hw hvr (by rw [hl2]; norm_num) hok

/-- `pcsBetasGWithLog` records the exact query list of
`FixedCheckM.commitPhaseM .v6Batch bits commits wits rounds s`. -/
theorem runQueries_commitPhaseM_eq_pcsBetasGWithLog (G : ByteOracleFn) {bits rounds : Nat}
    (hbits : bits ≤ 32) {comms : MerkleCapList} {ws : U64List} {commits : Array Digest}
    {wits : Array Goldilocks} {input o : ByteList} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := o } s)
    (hc : LRel CapRel (merkleCapListToList comms) commits.toList)
    (hw : LRel U64Rel (u64ListToList ws) wits.toList)
    (hv : AllValid (u64ListToList ws))
    (hsz : byteListLen input + 40 ≤ 1024 * 2 ^ 64)
    (hR : rounds = merkleCapListLen comms)
    (hok : (pcsBetasG G input comms ws bits).ok = 1) :
    runQueries G (commitPhaseM .v6Batch bits commits wits rounds s) =
      (pcsBetasGWithLog G input comms ws bits).2.map Prod.fst := by
  have hcsz : commits.size = merkleCapListLen comms := by
    rw [← Array.length_toList, ← hc.length_eq, len_merkleCapListToList]
  have hwsz : wits.size = merkleCapListLen comms := by
    rw [← Array.length_toList, ← hw.length_eq, ← u64ListLen_eq,
      (WireBridgeG.EntryBuffers.pcsBetasG_sound G _ _ _ _ hok).1]
  rw [runQueries_commitPhaseM_eq_commitPhaseLM G bits commits wits rounds s (by omega) (by omega),
    List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
  exact runQueries_commitPhaseLM_eq_pcsBetasGWithLog G bits hbits comms ws commits.toList
    wits.toList input o s hrel hc hw hv hsz hok

private theorem preambleInput_rel_aux (G : ByteOracleFn) {k : Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {m : SysKey}
    {pre : BatchPreamble Goldilocks Digest} {hs : ShardHeaderList} {ms : BatchMessageList}
    (hkey : ∀ L, v6SeedTagOnto (u64ListOnto m.transcriptLimbs (ofUInt8List L)) =
      ofUInt8List ((v6BatchInit k).input.data.toList ++ (obs3ListBytes (shapeMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hfix : ∀ L, capOnto (optCommitCap m.prepCommit) (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (fixedMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hh : LRel HeaderRel (shardHeaderListToList hs) pre.headers.toList)
    (hm : LRel MessageRel (batchMessageListToList ms) pre.messages.toList)
    (hb : PreambleB hs ms)
    (hsz0 : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pre)).input.size ≤ 1024 * 2 ^ 64) :
    preambleInput m.transcriptLimbs (optCommitCap m.prepCommit) hs ms =
      ofUInt8List ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pre)).input.data.toList ∧
    ChallengerRel
      { input := ofUInt8List ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
          (batchFirstMessage sys pre)).input.data.toList
        output := .nil }
      ((challengerOf .v6Batch G).observeAll (v6BatchInit k) (batchFirstMessage sys pre)) := by
  generalize hS0 :
      (challengerOf .v6Batch G).observeAll (v6BatchInit k) (batchFirstMessage sys pre) = s0
    at hsz0 ⊢
  obtain ⟨_, _, hiex⟩ := v6BatchInit_spec k
  have hbf : (batchFirstMessage sys pre : List (Observation Goldilocks GoldilocksExt3 Digest)) ≠
      [] := by
    rw [batchFirstMessage_eq]; simp [shapeMessage]
  have hs0 : s0 = (v6BatchInit k).observeBytes (obs3ListBytes (batchFirstMessage sys pre)) := by
    rw [← hS0, WireBridgeG.observeAll_ne_nilOf G _ _ hbf]
  refine ⟨?_, challengerRel_init rfl (by rw [hs0]; rfl) (by rw [hs0]; exact hiex) hsz0⟩
  unfold preambleInput
  rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_preamble hh hm hb, hfix, hkey]
  apply congrArg ofUInt8List
  rw [hs0]
  simp only [Cryptix.CertiFRI.P3.ChallengerState.observeBytes, ByteArray.data_append, Array.toList_append,
    batchFirstMessage_eq, obs3ListBytes_append, List.append_nil, List.append_assoc]

private theorem runQueries_lookupTail_aux (G : ByteOracleFn) {z0 : ExtGl}
    {st : CompressWrapPure.ChallengerState} {S : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st S) (hP : st.output = .nil ∨ byteListLen st.input = 32)
    (hok : (WireBridgeG.lookupTailG G z0 st).ok = 1) :
    let sl := chSampleExtG G st
    let inp6 := byteListAppend sl.state.input
      (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
    sl.ok = 1 ∧ (chSampleExtG G { input := inp6, output := .nil }).ok = 1 ∧
      runQueries G (lookupChallengesM .v6Batch S) =
        (chSampleExtGWithLog G st).2.map Prod.fst ++
          (chSampleExtGWithLog G { input := inp6, output := .nil }).2.map Prod.fst := by
  unfold WireBridgeG.lookupTailG at hok
  dsimp only at hok
  have o1 : (chSampleExtG G st).ok = 1 :=
    (chSampleExtG_ok01 G st).resolve_left fun h => by simp [h] at hok
  have o1f : ((chSampleExtG G st).ok == 0) = false := by simp [o1]
  simp only [o1f, Bool.false_eq_true, ↓reduceIte] at hok
  set sl := chSampleExtG G st
  set inp6 := byteListAppend sl.state.input
    (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
  have o2 : (chSampleExtG G { input := inp6, output := .nil }).ok = 1 :=
    (chSampleExtG_ok01 G _).resolve_left fun h => by simp [h] at hok
  obtain ⟨e1, t1, hbeta, -, hw1, hr1⟩ := chSampleExtG_spec G hrel o1
  have hl1 := chSampleExtG_len G st hP o1
  have hr1' := challengerRel_absorb hr1 (obs3Bytes (.ext e1 :
    Observation Goldilocks GoldilocksExt3 Digest)) (by
      rw [observeBytes_size, rel_size hr1, hl1, obs3Bytes_size]; simp [obs3Width])
  have hb1 : inp6 = byteListAppend sl.state.input
      (ofUInt8List (obs3Bytes (.ext e1 :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList) := by
    simp only [inp6, sl]
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, hw1, List.append_nil]
  rw [← hb1, show t1.observeBytes (obs3Bytes (.ext e1)) = t1.observe3 (.ext e1) from
    (challengerOf_observe G t1 (.ext e1)).symm] at hr1'
  refine ⟨o1, o2, ?_⟩
  unfold lookupChallengesM
  rw [runQueries_bind, run_sampleExtM, hbeta, runQueries_sampleExtM_eq_chSampleExtGWithLog G hrel o1]
  dsimp only
  rw [runQueries_bind, runQueries_pure, List.append_nil,
    runQueries_sampleExtM_eq_chSampleExtGWithLog G hr1' o2]

/-- `pinnedFiatShamirGWithLog` records the exact query list of the pinned batch transcript
(`sampleExtM` for `z₀` followed by `lookupChallengesM` for `β, γ`). -/
theorem runQueries_pinnedFiatShamir_eq_pinnedFiatShamirGWithLog (G : ByteOracleFn) {k : Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {m : SysKey}
    {pre : BatchPreamble Goldilocks Digest} {pinned : Array (Array (Array GoldilocksExt3))}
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
    (hsz0 : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pre)).input.size ≤ 1024 * 2 ^ 64)
    (hsz1 : ((challengerOf .v6Batch G).observeAll
      ((challengerOf .v6Batch G).sampleExt
        ((challengerOf .v6Batch G).observeAll (v6BatchInit k) (batchFirstMessage sys pre))).2
      (pinnedMessage pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (pinnedFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).ok = 1) :
    let s0 := (batchFirstMessage sys pre).foldl Cryptix.CertiFRI.P3.ChallengerState.observe3 (v6BatchInit k)
    let s1 := (pinnedMessage pinned).foldl Cryptix.CertiFRI.P3.ChallengerState.observe3
      ((challengerOf .v6Batch G).sampleExt s0).2
    runQueries G (sampleExtM .v6Batch s0) ++ runQueries G (lookupChallengesM .v6Batch s1) =
      (pinnedFiatShamirGWithLog G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins).2.map
        Prod.fst := by
  obtain ⟨hinp, hrel0⟩ := preambleInput_rel_aux G hkey hfix hh hm hb hsz0
  have hpins : roundOnto pins .nil = ofUInt8List (obs3ListBytes (pinnedMessage pinned :
      List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList := by
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_round _ _ _ hp, pinnedMessage_bytes,
      List.append_nil]
  rw [WireBridgeG.pinnedFiatShamirG_eq, hinp, hpins] at hok
  set st0 : CompressWrapPure.ChallengerState :=
    { input := ofUInt8List ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pre)).input.data.toList
      output := .nil }
  have o0 : (chSampleExtG G st0).ok = 1 :=
    (chSampleExtG_ok01 G st0).resolve_left fun h => by simp [h] at hok
  have o0f : ((chSampleExtG G st0).ok == 0) = false := by simp [o0]
  simp only [o0f, Bool.false_eq_true, ↓reduceIte] at hok
  obtain ⟨e0, t0, hz, -, -, hr0⟩ := chSampleExtG_spec G hrel0 o0
  have hl0 := chSampleExtG_len G st0 (Or.inl rfl) o0
  rw [hz] at hsz1
  obtain ⟨hrst, hpst⟩ := WireBridgeG.pinState_relOf G hr0 hl0 (pinnedMessage pinned) hsz1
  obtain ⟨o1, -, hql⟩ := runQueries_lookupTail_aux G hrst hpst hok
  have hpreEq : v6SeedTagOnto (u64ListOnto m.transcriptLimbs (capOnto (optCommitCap m.prepCommit)
      (countOnto (shardHeaderListLen hs) (headersOnto hs (messagesOnto ms .nil))))) =
      ofUInt8List ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pre)).input.data.toList := hinp
  dsimp only
  rw [foldl_observe3_eq_observeAll G, hz]
  dsimp only
  rw [foldl_observe3_eq_observeAll G]
  unfold pinnedFiatShamirGWithLog
  dsimp only
  rw [hpreEq, map_fst_logBind, (chSampleExtGWithLog_tracks st0).val_eq G]
  simp only [o0f, Bool.false_eq_true, ↓reduceIte]
  rw [hpins]
  change _ = _ ++ (logBind (chSampleExtGWithLog G
      (pinState (chSampleExtG G st0).state
        (ofUInt8List (obs3ListBytes (pinnedMessage pinned :
          List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList))) _).2.map Prod.fst
  rw [map_fst_logBind, (chSampleExtGWithLog_tracks _).val_eq G]
  have o1f : ((chSampleExtG G (pinState (chSampleExtG G st0).state
      (ofUInt8List (obs3ListBytes (pinnedMessage pinned :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList))).ok == 0) = false := by
    simp [o1]
  simp only [o1f, Bool.false_eq_true, ↓reduceIte, map_fst_logMap]
  rw [runQueries_sampleExtM_eq_chSampleExtGWithLog G hrel0 o0, hql]

/-- Byte-level wrapper for `runQueries_pinnedFiatShamir_eq_pinnedFiatShamirGWithLog`, matching
`WireBridgeG.pinnedFiatShamirG_of_bytes`. -/
theorem runQueries_pinnedFiatShamir_eq_pinnedFiatShamirGWithLog_of_bytes (G : ByteOracleFn)
    (b p : ByteArray) {k : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {pb : PinnedBatch}
    (hk : decodeKey b = some k) (hs : k.toPinnedSystem = some sys)
    (h : (readSystem (ofBytes b.data.toList)).ok = 1)
    (hp : (readBatchProof 1 (ofBytes p.data.toList)).ok = 1)
    (hrel : PinnedBatchRel (readBatchProof 1 (ofBytes p.data.toList)).val pb)
    (hsz0 : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pb.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hsz1 : ((challengerOf .v6Batch G).observeAll
      ((challengerOf .v6Batch G).sampleExt
        ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
          (batchFirstMessage sys pb.batch.preamble))).2
      (pinnedMessage pb.pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (pinnedFiatShamirG G (readSystem (ofBytes b.data.toList)).val.transcriptLimbs
      (optCommitCap (readSystem (ofBytes b.data.toList)).val.prepCommit)
      (readBatchProof 1 (ofBytes p.data.toList)).val.headers
      (readBatchProof 1 (ofBytes p.data.toList)).val.messages
      (readBatchProof 1 (ofBytes p.data.toList)).val.pinned).ok = 1) :
    let s0 := (batchFirstMessage sys pb.batch.preamble).foldl
      Cryptix.CertiFRI.P3.ChallengerState.observe3 (v6BatchInit k)
    let s1 := (pinnedMessage pb.pinned).foldl Cryptix.CertiFRI.P3.ChallengerState.observe3
      ((challengerOf .v6Batch G).sampleExt s0).2
    runQueries G (sampleExtM .v6Batch s0) ++ runQueries G (lookupChallengesM .v6Batch s1) =
      (pinnedFiatShamirGWithLog G (readSystem (ofBytes b.data.toList)).val.transcriptLimbs
        (optCommitCap (readSystem (ofBytes b.data.toList)).val.prepCommit)
        (readBatchProof 1 (ofBytes p.data.toList)).val.headers
        (readBatchProof 1 (ofBytes p.data.toList)).val.messages
        (readBatchProof 1 (ofBytes p.data.toList)).val.pinned).2.map Prod.fst := by
  have hk' : Decoder.run Wire.key b = some k := by
    unfold decodeKey at hk
    split at hk
    · rename_i k' hk'
      split at hk
      · cases hk; exact hk'
      · cases hk
    · cases hk
  obtain ⟨-, -, hcm, -⟩ := readSystem_decodeKey b hk h
  obtain ⟨⟨hhr, hmr, -⟩, hpr⟩ := hrel
  exact runQueries_pinnedFiatShamir_eq_pinnedFiatShamirGWithLog G
    (readSystem_transcript b hk' h (pinnedSystem_spec hs).1)
    (onto_fixed hcm hs) hhr hmr (readBatchProof_preambleB 1 _ hp) hpr hsz0 hsz1 hok

/-- `batchFiatShamirGWithLog` records the exact query list of `lookupChallengesM` for an unpinned
batch transcript. -/
theorem runQueries_batchFiatShamir_eq_batchFiatShamirGWithLog (G : ByteOracleFn) {k : Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {m : SysKey}
    {pre : BatchPreamble Goldilocks Digest} {hs : ShardHeaderList} {ms : BatchMessageList}
    (hkey : ∀ L, v6SeedTagOnto (u64ListOnto m.transcriptLimbs (ofUInt8List L)) =
      ofUInt8List ((v6BatchInit k).input.data.toList ++ (obs3ListBytes (shapeMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hfix : ∀ L, capOnto (optCommitCap m.prepCommit) (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (fixedMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hh : LRel HeaderRel (shardHeaderListToList hs) pre.headers.toList)
    (hm : LRel MessageRel (batchMessageListToList ms) pre.messages.toList)
    (hb : PreambleB hs ms)
    (hsz0 : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pre)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (batchFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms).ok = 1) :
    let s0 := (batchFirstMessage sys pre).foldl Cryptix.CertiFRI.P3.ChallengerState.observe3 (v6BatchInit k)
    runQueries G (lookupChallengesM .v6Batch s0) =
      (batchFiatShamirGWithLog G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms).2.map
        Prod.fst := by
  obtain ⟨hinp, hrel0⟩ := preambleInput_rel_aux G hkey hfix hh hm hb hsz0
  have heq := WireBridgeG.batchFiatShamirG_eq G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms
  dsimp only at heq
  rw [heq, hinp] at hok
  obtain ⟨o1, -, hql⟩ := runQueries_lookupTail_aux G hrel0 (Or.inl rfl) hok
  have hpreEq : v6SeedTagOnto (u64ListOnto m.transcriptLimbs (capOnto (optCommitCap m.prepCommit)
      (countOnto (shardHeaderListLen hs) (headersOnto hs (messagesOnto ms .nil))))) =
      ofUInt8List ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pre)).input.data.toList := hinp
  dsimp only
  rw [foldl_observe3_eq_observeAll G]
  unfold batchFiatShamirGWithLog
  dsimp only
  rw [hpreEq, map_fst_logBind, (chSampleExtGWithLog_tracks _).val_eq G]
  have o1f : ((chSampleExtG G {
      input := ofUInt8List ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage sys pre)).input.data.toList
      output := .nil }).ok == 0) = false := by
    simp [o1]
  simp only [o1f, Bool.false_eq_true, ↓reduceIte, map_fst_logMap]
  exact hql

/-- Under stage-1 pinning (`m.params.pinning = 1`), `batchChallengesGWithLog` has the exact same
trace and result as `pinnedFiatShamirGWithLog` when `batchChallengesG` accepts. -/
theorem batchChallengesGWithLog_eq_pinnedFiatShamirGWithLog (G : ByteOracleFn) {m : SysKey}
    {hs : ShardHeaderList} {ms : BatchMessageList} {pins : OpenedRound}
    (hpin : m.params.pinning = 1) (hok : (batchChallengesG G m hs ms pins).ok = 1) :
    batchChallengesGWithLog G m hs ms pins =
      pinnedFiatShamirGWithLog G m.transcriptLimbs (optCommitCap m.prepCommit) hs ms pins := by
  obtain ⟨hpins1, -⟩ := WireBridgeG.batchChallengesG_pinned G hpin hok
  unfold batchChallengesGWithLog
  simp [hpin, hpins1]

/-- `batchChallengesGWithLog` records the exact query list of the pinned batch transcript. -/
theorem runQueries_pinnedBatch_eq_batchChallengesGWithLog (G : ByteOracleFn) {k : Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {m : SysKey}
    {pre : BatchPreamble Goldilocks Digest} {pinned : Array (Array (Array GoldilocksExt3))}
    {hs : ShardHeaderList} {ms : BatchMessageList} {pins : OpenedRound}
    (hpin : m.params.pinning = 1)
    (hkey : ∀ L, v6SeedTagOnto (u64ListOnto m.transcriptLimbs (ofUInt8List L)) =
      ofUInt8List ((v6BatchInit k).input.data.toList ++ (obs3ListBytes (shapeMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hfix : ∀ L, capOnto (optCommitCap m.prepCommit) (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (fixedMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hh : LRel HeaderRel (shardHeaderListToList hs) pre.headers.toList)
    (hm : LRel MessageRel (batchMessageListToList ms) pre.messages.toList)
    (hb : PreambleB hs ms) (hp : RoundRel pins pinned)
    (hsz0 : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pre)).input.size ≤ 1024 * 2 ^ 64)
    (hsz1 : ((challengerOf .v6Batch G).observeAll
      ((challengerOf .v6Batch G).sampleExt
        ((challengerOf .v6Batch G).observeAll (v6BatchInit k) (batchFirstMessage sys pre))).2
      (pinnedMessage pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (batchChallengesG G m hs ms pins).ok = 1) :
    let s0 := (batchFirstMessage sys pre).foldl Cryptix.CertiFRI.P3.ChallengerState.observe3 (v6BatchInit k)
    let s1 := (pinnedMessage pinned).foldl Cryptix.CertiFRI.P3.ChallengerState.observe3
      ((challengerOf .v6Batch G).sampleExt s0).2
    runQueries G (sampleExtM .v6Batch s0) ++ runQueries G (lookupChallengesM .v6Batch s1) =
      (batchChallengesGWithLog G m hs ms pins).2.map Prod.fst := by
  rw [batchChallengesGWithLog_eq_pinnedFiatShamirGWithLog G hpin hok]
  obtain ⟨-, hbeq⟩ := WireBridgeG.batchChallengesG_pinned G hpin hok
  rw [hbeq] at hok
  exact runQueries_pinnedFiatShamir_eq_pinnedFiatShamirGWithLog G hkey hfix hh hm hb hp hsz0 hsz1
    hok

/-- `shardFiatShamirGWithLog` records the exact query list of
`FixedCheckM.mainChallengesM .v6Batch (s.observe3 (observeNat shard)) proof`. -/
theorem runQueries_mainChallengesM_eq_shardFiatShamirGWithLog (G : ByteOracleFn)
    {input : ByteList} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := .nil } s)
    {shard : Nat} (hsh : shard < 2 ^ 32) {proof : Cryptix.CertiFRI.P3.Wire.ShardProof}
    {s2 q : DigestBytesList} {accs : ExtGlList}
    (hs2 : CapRel s2 proof.stage2Commit) (hq : CapRel q proof.quotientCommit)
    (hacc : ExtListRel accs proof.intermediateAccumulators)
    (hsz : ((challengerOf .v6Batch G).observeAll
      ((challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage proof)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (shardFiatShamirG G input shard s2 q accs).ok = 1) :
    runQueries G (mainChallengesM .v6Batch (s.observe3 (observeNat shard)) proof) =
      (shardFiatShamirGWithLog G input shard s2 q accs).2.map Prod.fst := by
  have hobs : (challengerOf .v6Batch G).observeAll
      ((challengerOf .v6Batch G).observe s (observeNat shard)) (secondMessage proof) =
      s.observeBytes (obs3ListBytes (observeNat shard :: secondMessage proof)) := by
    show (challengerOf .v6Batch G).observeAll s (observeNat shard :: secondMessage proof) = _
    exact WireBridgeG.observeAll_v6Of G s _ _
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
  unfold shardFiatShamirG at hok
  unfold mainChallengesM shardFiatShamirGWithLog
  dsimp only at hok ⊢
  unfold snocCap at hok ⊢
  rw [hinp3] at hok ⊢
  set stA : CompressWrapPure.ChallengerState :=
    { input := byteListAppend input (ofUInt8List (obs3ListBytes (observeNat shard ::
        secondMessage proof : List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList)
      output := .nil }
  have o0 : (chSampleExtG G stA).ok = 1 :=
    (chSampleExtG_ok01 G stA).resolve_left fun h => by simp [h] at hok
  have o0f : ((chSampleExtG G stA).ok == 0) = false := by simp [o0]
  simp only [o0f, Bool.false_eq_true, ↓reduceIte] at hok
  obtain ⟨e0, t0, ha, -, -, hr0⟩ := chSampleExtG_spec G hrelA o0
  have hl0 := chSampleExtG_len G stA (Or.inl rfl) o0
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
  rw [show t0.observeBytes (obs3Bytes (.digest proof.quotientCommit)) =
      t0.observe3 (.digest proof.quotientCommit) from
      (challengerOf_observe G t0 (.digest proof.quotientCommit)).symm] at hr0'
  let stZ : CompressWrapPure.ChallengerState :=
    { input := byteListAppend (chSampleExtG G stA).state.input
        (ofUInt8List (obs3Bytes (.digest proof.quotientCommit :
          Observation Goldilocks GoldilocksExt3 Digest)).data.toList)
      output := .nil }
  have o1 : (chSampleExtG G stZ).ok = 1 :=
    (chSampleExtG_ok01 G stZ).resolve_left fun h => by simp [stZ, h] at hok
  rw [foldl_observe3_eq_observeAll G, observe3_eq_observe G, runQueries_bind, run_sampleExtM, ha,
    runQueries_sampleExtM_eq_chSampleExtGWithLog G hrelA o0, map_fst_logBind,
    (chSampleExtGWithLog_tracks stA).val_eq G]
  simp only [o0f, Bool.false_eq_true, ↓reduceIte, map_fst_logMap]
  rw [runQueries_bind, runQueries_pure, List.append_nil,
    runQueries_sampleExtM_eq_chSampleExtGWithLog G hr0' o1]

/-- Exact query-list equality and challenge agreement for the multi-arity PCS transcript tail
(`transcriptTailTensorMultiM`) against the five transcript-sampling stages of `pcsFriVerifyGWithLog`. -/
theorem pcsTranscriptMultiG_bridge (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.EntryBuffers.pcsAcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (harB : ∀ la ∈ arities, la < 2 ^ 32)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : ((challengerOf .v6Batch G).observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * arities.length + 80
          ≤ 1024 * 2 ^ 64) :
    let s1 := ((claimValues claims).toList.map Observation.ext).foldl
      Cryptix.CertiFRI.P3.ChallengerState.observe3 s
    let ch := transcriptTailTensorMulti (challengerOf .v6Batch G) s1 params (claimShape claims)
      arities proof
    let tCol := (sampleExtNGWithLog G { input := byteListAppend a.postZetaInput a.obs, output := .nil }
      (CompressWrapPure.tensorNumChallenges a.maxW)).2.map Prod.fst
    let tOpen := (sampleExtNGWithLog G (WireBridgeG.EntryBuffers.pcsColResG G a).state
      (CompressWrapPure.tensorNumChallenges a.maxOpen)).2.map Prod.fst
    let tBeta := (pcsBetasGWithLog G (WireBridgeG.EntryBuffers.pcsOpenResG G a).state.input
      a.opening.commitPhaseCommits a.opening.commitPowWitnesses a.commitPowBits).2.map Prod.fst
    let tQpw := (pcsCheckWitnessGWithLog G (WireBridgeG.EntryBuffers.pcsInp2G G a)
      a.opening.queryPowWitness a.queryPowBits).2.map Prod.fst
    let tIdx := (sampleQueryIndicesGWithLog G (WireBridgeG.EntryBuffers.pcsQpwResG G a).state
      a.numQueries a.logGmax).2.map Prod.fst
    runQueries G (transcriptTailTensorMultiM .v6Batch s1 params (claimShape claims) arities proof) =
        tCol ++ tOpen ++ tBeta ++ tQpw ++ tIdx ∧
      ch.powOk = true ∧
      LRel ExtRel (extGlListToList (WireBridgeG.EntryBuffers.pcsColResG G a).vals)
        ch.schedule.colChallenges.toList ∧
      LRel ExtRel (extGlListToList (WireBridgeG.EntryBuffers.pcsOpenResG G a).vals)
        ch.schedule.openChallenges.toList ∧
      LRel ExtRel (extGlListToList (WireBridgeG.EntryBuffers.pcsBetaResG G a).vals)
        ch.betas.toList ∧
      LRel (fun bits i => bitsToNum bits = i)
        (bitListListToList (WireBridgeG.EntryBuffers.pcsIndicesG G a)) ch.indices.toList ∧
      ValidQueryIndices a.logGmax (WireBridgeG.EntryBuffers.pcsIndicesG G a) := by
  obtain ⟨hc1, ho1, hb1, hq1, hg33, hfpl, hcs⟩ := WireBridgeG.EntryBuffers.pcsAcceptsG_spec G hacc
  obtain ⟨hFc, hFw, -, -, hFfp, hFq⟩ := hF
  have hR : arities.length = merkleCapListLen a.opening.commitPhaseCommits := by
    rw [← har, extractStepArities_length, hcs]
  have hvne : (claimValues claims).toList.map Observation.ext ≠
      ([] : List (Observation Goldilocks GoldilocksExt3 Digest)) := by
    intro h; apply hne; simpa using congrArg List.length h
  set C := challengerOf .v6Batch G
  set s1 := C.observeAll s ((claimValues claims).toList.map Observation.ext) with hs1
  have hs1' : s1 = s.observeBytes (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) := challengerOf_observeAll_ne_nil G s _ hvne
  have hrel1 : ChallengerRel { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 := by
    have := challengerRel_absorb hrel (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) (by rw [← hs1']; omega)
    rwa [← hs1', ← hobs] at this
  have hsz1 := rel_size hrel1
  dsimp only at hsz1
  obtain ⟨hcolV, hrelC, hcolL⟩ := WireBridgeG.EntryBuffers.sampleExtNG_bridge G
    (CompressWrapPure.tensorNumChallenges a.maxW)
    { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 hrel1 (Or.inl rfl) hc1
  have hqCol := runQueries_sampleExtManyM_eq_sampleExtNGWithLog G
    (CompressWrapPure.tensorNumChallenges a.maxW) hrel1 hc1
  rw [show sampleExtMany C (CompressWrapPure.tensorNumChallenges a.maxW) s1 =
    sampleExtMany C (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1 by rw [hkc]]
    at hcolV hrelC
  set s1c := (sampleExtMany C (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1).2
  have hcolO : (WireBridgeG.EntryBuffers.pcsColResG G a).state.output = .nil ∨
      byteListLen (WireBridgeG.EntryBuffers.pcsColResG G a).state.input = 32 := by
    rcases hcolL with ⟨-, h⟩ | h
    · left; exact (congrArg CompressWrapPure.ChallengerState.output h).trans rfl
    · right; exact h
  have hcolLen : byteListLen (WireBridgeG.EntryBuffers.pcsColResG G a).state.input ≤
      s1.input.size + 32 := by
    rcases hcolL with ⟨-, h⟩ | h
    · have : (WireBridgeG.EntryBuffers.pcsColResG G a).state.input =
          byteListAppend a.postZetaInput a.obs :=
        congrArg CompressWrapPure.ChallengerState.input h
      rw [this, ← hsz1]; omega
    · have : byteListLen (WireBridgeG.EntryBuffers.pcsColResG G a).state.input = 32 := h; omega
  obtain ⟨hopV, hrelO, hopL⟩ := WireBridgeG.EntryBuffers.sampleExtNG_bridge G
    (CompressWrapPure.tensorNumChallenges a.maxOpen)
    (WireBridgeG.EntryBuffers.pcsColResG G a).state s1c hrelC hcolO ho1
  have hqOpen := runQueries_sampleExtManyM_eq_sampleExtNGWithLog G
    (CompressWrapPure.tensorNumChallenges a.maxOpen) hrelC ho1
  rw [show sampleExtMany C (CompressWrapPure.tensorNumChallenges a.maxOpen) s1c =
    sampleExtMany C
      (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) s1c
    by rw [hko]] at hopV hrelO
  set s2 := (sampleExtMany C
    (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) s1c).2
  have hopLen : byteListLen (WireBridgeG.EntryBuffers.pcsOpenResG G a).state.input ≤
      s1.input.size + 32 := by
    rcases hopL with ⟨-, h⟩ | h
    · have : (WireBridgeG.EntryBuffers.pcsOpenResG G a).state.input =
          (WireBridgeG.EntryBuffers.pcsColResG G a).state.input :=
        congrArg CompressWrapPure.ChallengerState.input h
      rw [this]; exact hcolLen
    · have : byteListLen (WireBridgeG.EntryBuffers.pcsOpenResG G a).state.input = 32 := h; omega
  obtain ⟨hbT, hbV, ⟨o2, hrelB⟩, hbL⟩ := WireBridgeG.EntryBuffers.pcsBetasG_bridge G a.commitPowBits
    hcb32 a.opening.commitPhaseCommits a.opening.commitPowWitnesses proof.commitPhaseCommits.toList
    proof.commitPowWitnesses.toList (WireBridgeG.EntryBuffers.pcsOpenResG G a).state.input
    (WireBridgeG.EntryBuffers.pcsOpenResG G a).state.output s2 hrelO hFc hFw hvw (by omega) hb1
  have hqBeta := runQueries_commitPhaseM_eq_pcsBetasGWithLog G
    (input := (WireBridgeG.EntryBuffers.pcsOpenResG G a).state.input)
    hcb32 hrelO hFc hFw hvw (by omega) hR hb1
  have hcsz : proof.commitPhaseCommits.size = merkleCapListLen a.opening.commitPhaseCommits := by
    rw [← Array.length_toList, ← hFc.length_eq, len_merkleCapListToList]
  have hwsz : proof.commitPowWitnesses.size = merkleCapListLen a.opening.commitPhaseCommits := by
    rw [← Array.length_toList, ← hFw.length_eq, ← u64ListLen_eq,
      (WireBridgeG.EntryBuffers.pcsBetasG_sound G _ _ _ _ hb1).1]
  have hcp := WireBridgeG.EntryBuffers.commitPhaseG_eq G a.commitPowBits proof.commitPhaseCommits
    proof.commitPowWitnesses arities.length s2 (by omega) (by omega)
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at hcp
  set cpL := WireBridgeG.EntryBuffers.commitPhaseLG G a.commitPowBits
    proof.commitPhaseCommits.toList proof.commitPowWitnesses.toList s2
  have hfpne : proof.finalPoly.size ≠ 0 := by
    have := hFfp.length_eq
    rw [len_extGlListToList, hfpl, Array.length_toList] at this
    have := pow2NatExact_pos a.logFinalPolyLen
    omega
  set s3 := C.observeAll cpL.2.2 (finalMessageMulti arities proof.finalPoly) with hs3
  have hs3' : s3 = cpL.2.2.observeBytes (obs3ListBytes (finalMessageMulti arities
      proof.finalPoly)) :=
    challengerOf_observeAll_ne_nil G _ _ (finalMessageMulti_ne_nil arities hfpne)
  have hfmLen := finalMessageMulti_size harB proof.finalPoly
  have hBsz := rel_size hrelB
  dsimp only at hBsz
  have hBmax : max (byteListLen (WireBridgeG.EntryBuffers.pcsOpenResG G a).state.input) 32 ≤
      s1.input.size + 32 := by omega
  have hrel3 : ChallengerRel { input := WireBridgeG.EntryBuffers.pcsInp2G G a, output := .nil }
      s3 := by
    have := challengerRel_absorb hrelB (obs3ListBytes (finalMessageMulti arities
      proof.finalPoly)) (by rw [observeBytes_size, hfmLen, hBsz]; omega)
    rw [← hs3'] at this
    have hinp : WireBridgeG.EntryBuffers.pcsInp2G G a =
        byteListAppend (WireBridgeG.EntryBuffers.pcsBetaResG G a).state.input
          (ofUInt8List (obs3ListBytes (finalMessageMulti arities
            proof.finalPoly : List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList) := by
      unfold WireBridgeG.EntryBuffers.pcsInp2G
      rw [obsLogArities_arities _ har harB, show (ByteList.nil) = ofUInt8List [] from rfl,
        onto_extRow _ _ _ hFfp, byteListAppend_assoc, ← ofUInt8List_append,
        finalMessageMulti_bytes harB, List.append_nil]
    rwa [hinp]
  have hsz3 : s3.input.size + 8 ≤ 1024 * 2 ^ 64 := by
    rw [hs3', observeBytes_size, hfmLen, hBsz]; omega
  obtain ⟨hpowT, hrelQ, -, -⟩ := pcsCheckWitnessG_bridge G hrel3 hqb32 hFq hvq hsz3 hq1
  have hqQpw := runQueries_checkWitnessM_eq_pcsCheckWitnessGWithLog G hrel3 a.queryPowBits hFq hvq
    hsz3 hq1
  obtain ⟨hidx, hvalid⟩ := WireBridgeG.EntryBuffers.sampleQueryIndicesG_bridge G a.logGmax
    (by omega) a.numQueries (WireBridgeG.EntryBuffers.pcsQpwResG G a).state
    (C.checkWitness s3 a.queryPowBits proof.queryPowWitness).2 hrelQ
  have hqIdx := runQueries_sampleIndicesM_eq_sampleQueryIndicesGWithLog G a.logGmax (by omega)
    a.numQueries hrelQ
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hvalid⟩
  · have hqCol' : runQueries G (sampleExtManyM .v6Batch
        (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1) =
        (sampleExtNGWithLog G { input := byteListAppend a.postZetaInput a.obs, output := .nil }
          (CompressWrapPure.tensorNumChallenges a.maxW)).2.map Prod.fst := by
      rw [← hkc]; exact hqCol
    have hqOpen' : runQueries G (sampleExtManyM .v6Batch
        (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) s1c) =
        (sampleExtNGWithLog G (WireBridgeG.EntryBuffers.pcsColResG G a).state
          (CompressWrapPure.tensorNumChallenges a.maxOpen)).2.map Prod.fst := by
      rw [← hko]; exact hqOpen
    unfold transcriptTailTensorMultiM tensorScheduleSampleM tailAfterScheduleM
    simp only [runQueries_bind, runQueries_pure, run_bind, run_pure, List.append_nil,
      run_sampleExtManyM, run_commitPhaseM, run_checkWitnessM, List.append_assoc,
      hcb, hqb, hnq, hn]
    change runQueries G (sampleExtManyM .v6Batch
          (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1) ++
        (runQueries G (sampleExtManyM .v6Batch
            (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
            s1c) ++
          (runQueries G (commitPhaseM .v6Batch a.commitPowBits proof.commitPhaseCommits
              proof.commitPowWitnesses arities.length s2) ++
            (runQueries G (checkWitnessM .v6Batch
              ((finalMessageMulti arities proof.finalPoly).foldl
                Cryptix.CertiFRI.P3.ChallengerState.observe3
                (commitPhase C a.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
                  arities.length s2).2.2)
              a.queryPowBits proof.queryPowWitness) ++
              runQueries G (sampleIndicesM .v6Batch a.logGmax a.numQueries
                (C.checkWitness ((finalMessageMulti arities proof.finalPoly).foldl
                  Cryptix.CertiFRI.P3.ChallengerState.observe3
                  (commitPhase C a.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
                    arities.length s2).2.2)
                  a.queryPowBits proof.queryPowWitness).2)))) = _
    rw [hcp]
    dsimp only
    rw [foldl_observe3_eq_observeAll G,
      show (challengerOf .v6Batch G).observeAll cpL.2.2
        (finalMessageMulti arities proof.finalPoly) = s3 from rfl,
      hqCol', hqOpen', hqBeta, hqQpw, hqIdx]
    rfl
  · change ((commitPhase C params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
      arities.length s2).2.1 &&
      (C.checkWitness (C.observeAll
        (commitPhase C params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
          arities.length s2).2.2
        (finalMessageMulti arities proof.finalPoly))
        params.queryPowBits proof.queryPowWitness).1) = true
    rw [hcb, hqb, hcp]
    dsimp only
    rw [hbT, ← hs3, hpowT]; rfl
  · exact hcolV
  · exact hopV
  · change LRel ExtRel (extGlListToList (WireBridgeG.EntryBuffers.pcsBetaResG G a).vals)
      (commitPhase C params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
        arities.length s2).1.toList
    rw [hcb, hcp, List.toList_toArray]; exact hbV
  · change LRel (fun bits i => bitsToNum bits = i)
      (bitListListToList (WireBridgeG.EntryBuffers.pcsIndicesG G a))
      (C.sampleIndices (logMaxHeight params.logBlowup (claimShape claims))
        params.numQueries (C.checkWitness (C.observeAll
          (commitPhase C params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
            arities.length s2).2.2
          (finalMessageMulti arities proof.finalPoly))
          params.queryPowBits proof.queryPowWitness).2)
    rw [hn, hnq, hcb, hqb, hcp]
    dsimp only
    rw [← hs3]; exact hidx

/-- Exact query-list equality for the binary PCS transcript tail (`transcriptTailTensorM`) against
the five transcript-sampling stages of `pcsFriVerifyGWithLog`. -/
theorem runQueries_transcriptTailTensorM_eq (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.EntryBuffers.pcsAcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hR : numRounds params (claimShape claims) = merkleCapListLen a.opening.commitPhaseCommits)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hla : ∀ st ∈ commitStepListToList a.opening.commitPhaseOpenings, st.logArity = 1)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : ((challengerOf .v6Batch G).observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) + 80
          ≤ 1024 * 2 ^ 64) :
    let s1 := ((claimValues claims).toList.map Observation.ext).foldl
      Cryptix.CertiFRI.P3.ChallengerState.observe3 s
    let tCol := (sampleExtNGWithLog G { input := byteListAppend a.postZetaInput a.obs, output := .nil }
      (CompressWrapPure.tensorNumChallenges a.maxW)).2.map Prod.fst
    let tOpen := (sampleExtNGWithLog G (WireBridgeG.EntryBuffers.pcsColResG G a).state
      (CompressWrapPure.tensorNumChallenges a.maxOpen)).2.map Prod.fst
    let tBeta := (pcsBetasGWithLog G (WireBridgeG.EntryBuffers.pcsOpenResG G a).state.input
      a.opening.commitPhaseCommits a.opening.commitPowWitnesses a.commitPowBits).2.map Prod.fst
    let tQpw := (pcsCheckWitnessGWithLog G (WireBridgeG.EntryBuffers.pcsInp2G G a)
      a.opening.queryPowWitness a.queryPowBits).2.map Prod.fst
    let tIdx := (sampleQueryIndicesGWithLog G (WireBridgeG.EntryBuffers.pcsQpwResG G a).state
      a.numQueries a.logGmax).2.map Prod.fst
    runQueries G (transcriptTailTensorM .v6Batch s1 params (claimShape claims) proof) =
      tCol ++ tOpen ++ tBeta ++ tQpw ++ tIdx := by
  obtain ⟨-, -, -, -, -, -, hcs⟩ := WireBridgeG.EntryBuffers.pcsAcceptsG_spec G hacc
  let arities := List.replicate (numRounds params (claimShape claims)) 1
  have har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities := by
    rw [extractStepArities_toList]
    apply List.ext_getElem
    · simp [arities, len_commitStepListToList, hcs, hR]
    · intro i h1 h2
      simp only [List.getElem_map, arities, List.getElem_replicate]
      exact hla _ (List.getElem_mem _)
  have harB : ∀ la ∈ arities, la < 2 ^ 32 := by
    intro la hla
    have : la = 1 := (List.mem_replicate.mp hla).2
    subst this; decide
  have hm := (pcsTranscriptMultiG_bridge G hacc hrel hF hobs hne hkc hko har harB hn hcb hqb hnq
    hcb32 hqb32 hvw hvq (by simpa [arities] using hsz)).1
  simpa [transcriptTailTensorM, transcriptTailTensorMultiM, arities, finalMessageMulti_replicate_one]
    using hm

/-! ## Section 3: MMCS Query Coverage (`restorePathsM`, `verifyOpeningsM`, `commitChecksM`) -/

private abbrev merkleAns (sep : DomainSep) {T : Type} (enc : Array T → Array Goldilocks)
    (G : ByteOracleFn) :
    ∀ x : FSQuery PUnit.{1} (fun _ => PUnit.{1}) (HashQuery T Digest),
      MerkleAnswer PUnit.{1} (fun _ => PUnit.{1}) T Digest x :=
  fun x => merkleAnswer sep enc x (G (merkleQuery sep enc x))

private theorem runQueries_hashRowsM_eq (sep : DomainSep) {T : Type}
    (enc : Array T → Array Goldilocks) (G : ByteOracleFn) (xs : Array T) :
    (runQueries (merkleAns sep enc G)
      (MerkleRO.hashRowsM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) xs)).map
      (merkleQuery sep enc) = [(HashCall.leaf (enc xs)).input sep] := rfl

private theorem runQueries_compressM_eq (sep : DomainSep) {T : Type}
    (enc : Array T → Array Goldilocks) (G : ByteOracleFn) (a b : Digest) :
    (runQueries (merkleAns sep enc G)
      (MerkleRO.compressM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) a b)).map
      (merkleQuery sep enc) = [(HashCall.node a b).input sep] := rfl

private theorem groupRows_length_le_any {T : Type} {h : Nat} :
    ∀ (ds : List Dimensions) (rs : List (Array T)),
      (Merkle.groupRows ds rs h).length ≤ (rs.map Array.size).sum
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | d :: ds, r :: rs => by
    have ih := groupRows_length_le_any (h := h) ds rs
    simp only [Merkle.groupRows, List.map_cons, List.sum_cons]
    split
    · simp only [List.length_append, Array.length_toList]; omega
    · omega

/-- `leafHashAtGWithLog` logs the exact base-row `HashCall.leaf` query for `Merkle.groupRows`. -/
theorem leafHashAtGWithLog_mem_base (G : ByteOracleFn) {q : U64ListList} {lhs : NatList}
    {rows : Array (Array Goldilocks)} {ds : List Dimensions}
    (hq : RowsRel q rows) (hl : HeightsRel lhs ds)
    (hbound : 8 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) (h : Nat) :
    let key := (HashCall.leaf (Merkle.groupRows ds rows.toList h).toArray).input .v6Batch
    (key, G key) ∈ (leafHashAtGWithLog G q lhs h).2 := by
  have hrel := selectRows_groupRows (h := h) q rows.toList lhs ds hq hl
  have hlen := groupRows_length_le_any (h := h) ds rows.toList
  exact v6MerkleLeafHashCheckedGWithLog_mem_base G hrel (by omega)

/-- `leafHashAtGWithLog` logs the exact flattened cubic-extension `HashCall.leaf` query for
`Merkle.groupRows`. -/
theorem leafHashAtGWithLog_mem_ext3 (G : ByteOracleFn) {q : U64ListList} {lhs : NatList}
    {rows : Array (Array GoldilocksExt3)} {ds : List Dimensions}
    (hq : RowsRel q (flatRows rows.toList).toArray) (hl : HeightsRel lhs ds)
    (hbound : 24 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) (h : Nat) :
    let key := (HashCall.leaf (flatten3 (Merkle.groupRows ds rows.toList h).toArray)).input
      .v6Batch
    (key, G key) ∈ (leafHashAtGWithLog G q lhs h).2 := by
  have hlF : HeightsRel lhs (flatDims ds) := by
    simp only [HeightsRel, flatDims, List.map_map]; exact hl
  have hrel := selectRows_groupRows (h := h) q (flatRows rows.toList).toArray.toList lhs
    (flatDims ds) hq hlF
  rw [List.toList_toArray, groupRows_flat] at hrel
  have hlen := groupRows_length_le_any (h := h) ds rows.toList
  exact v6MerkleLeafHashCheckedGWithLog_mem_ext3 G hrel (by omega)

private theorem leafHashAtGWithLog_covers_groupDigestM (G : ByteOracleFn) {q : U64ListList}
    {lhs : NatList} {rows : Array (Array Goldilocks)} {ds : List Dimensions}
    (hq : RowsRel q rows) (hl : HeightsRel lhs ds)
    (hbound : 8 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) (h : Nat) :
    (runQueries (merkleAns .v6Batch id G)
      (MerkleRO.groupDigestM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds rows.toList h)).map
      (merkleQuery .v6Batch id) ⊆ (leafHashAtGWithLog G q lhs h).2.map Prod.fst := by
  intro x hx
  unfold MerkleRO.groupDigestM at hx
  rw [runQueries_hashRowsM_eq, List.mem_singleton] at hx
  subst hx
  exact mem_map_fst_of_mem (leafHashAtGWithLog_mem_base G hq hl hbound h)

/-- `compressOrderedGWithLog` covers the single `nodeInput` query of `MerkleRO.parentM`. -/
theorem compressOrderedGWithLog_covers_parentM (G : ByteOracleFn) {b : Nat} {bits : BitList}
    (hb : b = 0 ∨ b = 1) (D : Digest) (sib : DigestBytes) :
    (runQueries (merkleAns .v6Batch id G)
      (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) (bitsToNum (.cons b bits)) D
        (digestBytesToP3 sib))).map (merkleQuery .v6Batch id) ⊆
      (compressOrderedGWithLog G b (digestBytesOf D) sib).2.map Prod.fst := by
  intro x hx
  unfold MerkleRO.parentM at hx
  unfold compressOrderedGWithLog
  rcases hb with rfl | rfl
  · have h2 : bitsToNum (.cons 0 bits) % 2 = 0 := by simp [bitsToNum]; omega
    simp only [h2, ↓reduceIte, runQueries_compressM_eq, List.mem_singleton] at hx
    subst hx
    simp only [beq_self_eq_true, ↓reduceIte]
    have hm := v6MerkleCompressGWithLog_mem_node G (digestBytesOf D) sib
    rw [digestBytesToP3_digestBytesOf] at hm
    exact mem_map_fst_of_mem hm
  · have h2 : ¬ bitsToNum (.cons 1 bits) % 2 = 0 := by simp [bitsToNum]; omega
    simp only [h2, ↓reduceIte, runQueries_compressM_eq, List.mem_singleton] at hx
    subst hx
    simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have hm := v6MerkleCompressGWithLog_mem_node G sib (digestBytesOf D)
    rw [digestBytesToP3_digestBytesOf] at hm
    exact mem_map_fst_of_mem hm

private theorem v6MerkleCompressGWithLog_covers_parentM_even (G : ByteOracleFn) {i : Nat}
    (hi : i % 2 = 0) (D₁ D₂ : Digest) :
    (runQueries (merkleAns .v6Batch id G)
      (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) i D₁ D₂)).map
      (merkleQuery .v6Batch id) ⊆
      (v6MerkleCompressGWithLog G (digestBytesOf D₁) (digestBytesOf D₂)).2.map Prod.fst := by
  intro x hx
  unfold MerkleRO.parentM at hx
  simp only [hi, ↓reduceIte, runQueries_compressM_eq, List.mem_singleton] at hx
  subst hx
  exact mem_map_fst_of_mem (v6MerkleCompressGWithLog_mem_digestBytesOf G D₁ D₂)

private theorem v6MerkleCompressGWithLog_covers_parentM_odd (G : ByteOracleFn) {i : Nat}
    (hi : i % 2 = 1) (D₁ D₂ : Digest) :
    (runQueries (merkleAns .v6Batch id G)
      (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) i D₂ D₁)).map
      (merkleQuery .v6Batch id) ⊆
      (v6MerkleCompressGWithLog G (digestBytesOf D₁) (digestBytesOf D₂)).2.map Prod.fst := by
  intro x hx
  have hne : ¬ i % 2 = 0 := by omega
  unfold MerkleRO.parentM at hx
  simp only [hne, ↓reduceIte, runQueries_compressM_eq, List.mem_singleton] at hx
  subst hx
  exact mem_map_fst_of_mem (v6MerkleCompressGWithLog_mem_digestBytesOf G D₁ D₂)

/-- `injectMaybeGWithLog` covers every `leafInput` and `nodeInput` query of `MerkleRO.injectM`. -/
theorem injectMaybeGWithLog_covers_injectM (G : ByteOracleFn) {q : U64ListList} {lhs : NatList}
    {rows : Array (Array Goldilocks)} {ds : List Dimensions}
    (hq : RowsRel q rows) (hl : HeightsRel lhs ds)
    (hbound : 8 * (rows.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) (k : Nat) (X : Digest) :
    (runQueries (merkleAns .v6Batch id G)
      (MerkleRO.injectM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds rows.toList k X)).map
      (merkleQuery .v6Batch id) ⊆
      (injectMaybeGWithLog G q lhs k (digestBytesOf X)).2.map Prod.fst := by
  have hiff := hasHeight_eq_one_iff k lhs ds hl
  obtain ⟨-, hdig⟩ := WireBridgeG.leafHashAtG_eq G hq hl hbound k
  unfold MerkleRO.injectM injectMaybeGWithLog
  rcases hasHeight_zero_or_one lhs k with h0 | h1
  · have hf : Merkle.hasHeight ds k = false := by
      cases hc : Merkle.hasHeight ds k
      · rfl
      · have := hiff.mpr hc; omega
    simp only [hf, Bool.false_eq_true, ↓reduceIte, runQueries_pure, List.map_nil, List.nil_subset]
  · simp only [hiff.mp h1, h1, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, runQueries_bind, run_groupDigestM, List.map_append, map_fst_logBind,
      (leafHashAtGWithLog_tracks q lhs k).val_eq G, map_fst_logMap, hdig]
    refine List.append_subset.mpr ⟨?_, ?_⟩
    · exact List.Subset.trans (leafHashAtGWithLog_covers_groupDigestM G hq hl hbound k)
        (List.subset_append_left _ _)
    · intro x hx
      rw [runQueries_compressM_eq, List.mem_singleton] at hx
      subst hx
      exact List.mem_append_right _ (mem_map_fst_of_mem
        (v6MerkleCompressGWithLog_mem_digestBytesOf G X _))

private theorem frontierLeavesGWithLog_sub_of_mem (G : ByteOracleFn) (lhs : NatList)
    (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3) {idxBits : BitList} {qRows : U64ListList},
      QueryPairMem idxBits qRows indices rows →
      (leafHashAtGWithLog G qRows lhs logMax).2 ⊆
        (frontierLeavesGWithLog G indices rows lhs logMax).2
  | .nil, _, _, _, hm => by cases hm
  | .cons _ _, .nil, _, _, hm => by cases hm
  | .cons _ irest, .cons r rrest, _, _, hm => by
    unfold frontierLeavesGWithLog
    dsimp only
    rcases hm with ⟨rfl, rfl⟩ | hmr
    · exact subset_logBind_left _ _
    · refine List.Subset.trans (frontierLeavesGWithLog_sub_of_mem G lhs logMax irest rrest hmr)
        (List.Subset.trans ?_ (subset_logBind_right _ _))
      exact subset_logMap _ _

private theorem runQueries_mapM_oc_subset {X : Type*} {Y : X → Type*} {α β : Type*}
    (f : ∀ x, Y x) (g : α → OracleComp Y β) {qs : List X} :
    ∀ (xs : List α), (∀ a ∈ xs, runQueries f (g a) ⊆ qs) →
      runQueries f (Cryptix.CertiFRI.Exec.Stark.mapM_oc g xs) ⊆ qs
  | [], _ => List.nil_subset _
  | a :: as, h => by
    simp only [Cryptix.CertiFRI.Exec.Stark.mapM_oc, runQueries_bind, runQueries_pure, List.append_nil]
    exact List.append_subset.mpr ⟨h a List.mem_cons_self,
      runQueries_mapM_oc_subset f g as fun b hb => h b (List.mem_cons_of_mem a hb)⟩

private theorem runQueries_injectM_congr {T D : Type}
    (f : ∀ x : FSQuery PUnit.{1} (fun _ => PUnit.{1}) (HashQuery T D),
      MerkleAnswer PUnit.{1} (fun _ => PUnit.{1}) T D x)
    {ds : List Dimensions} {r₁ r₂ : List (Array T)} {h : Nat} (d : D)
    (heq : Merkle.groupRows ds r₁ h = Merkle.groupRows ds r₂ h) :
    runQueries f (MerkleRO.injectM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds r₁ h d) =
      runQueries f (MerkleRO.injectM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds r₂ h d) := by
  simp only [MerkleRO.injectM, MerkleRO.groupDigestM, heq]

private theorem runQueries_climbM_snoc {T D : Type}
    (f : ∀ x : FSQuery PUnit.{1} (fun _ => PUnit.{1}) (HashQuery T D),
      MerkleAnswer PUnit.{1} (fun _ => PUnit.{1}) T D x)
    (ds : List Dimensions) (rows : List (Array T)) (s : D) :
    ∀ (p : List D) (h idx : Nat) (d : D),
      runQueries f
        (MerkleRO.climbM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds rows h idx d (p ++ [s])) =
      runQueries f (MerkleRO.climbM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds rows h idx d p) ++
        runQueries f (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1})
          (idx >>> p.length) (Merkle.climb (hasherOf f) ds rows h idx d p) s) ++
        runQueries f (MerkleRO.injectM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds rows
          (h - p.length - 1)
          (Merkle.parent (hasherOf f) (idx >>> p.length)
            (Merkle.climb (hasherOf f) ds rows h idx d p) s))
  | [], h, idx, d => by
    simp [MerkleRO.climbM, Merkle.climb, run_parentM]
  | a :: p, h, idx, d => by
    simp only [List.cons_append, MerkleRO.climbM, Merkle.climb, runQueries_bind, run_parentM,
      run_injectM, runQueries_climbM_snoc f ds rows s p (h - 1) (idx / 2), List.length_cons,
      List.append_assoc]
    have hsh : (idx / 2) >>> p.length = idx >>> (p.length + 1) := by
      rw [Nat.add_comm p.length 1, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow idx 1, Nat.pow_one]
    have hsub : h - 1 - p.length - 1 = h - (p.length + 1) - 1 := by omega
    rw [hsh, hsub]

/-- Queries issued by `MerkleRO.climbM` on `rows` along `path` are all present in `tr`. -/
private def ClimbLoggedG (G : ByteOracleFn) (tr : OracleTrace) (ds : List Dimensions)
    (rows : List (Array Goldilocks)) (top idx : Nat) (path : List Digest) : Prop :=
  (runQueries (merkleAns .v6Batch id G)
    (MerkleRO.climbM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds rows top idx
      (Merkle.groupDigest (WireBridgeG.v6HasherOf G) ds rows top) path)).map
    (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst

/-- Extends `WireBridgeG.BelowOkG` with `ClimbLoggedG` against a fixed ambient trace `tr`. -/
private def BelowLoggedG (G : ByteOracleFn) (tr : OracleTrace) (ds : List Dimensions)
    (idxs : Array Nat) (opened : Array (Array (Array Goldilocks))) (top g : Nat)
    (n : PNode) (e : Nat × List Digest) : Prop :=
  e.2.length = top - g ∧ e.1 >>> (top - g) = n.index ∧
    ∃ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size), idxs[t] = e.1 ∧
      Merkle.climb (WireBridgeG.v6HasherOf G) ds opened[t].toList top e.1
        (Merkle.groupDigest (WireBridgeG.v6HasherOf G) ds opened[t].toList top)
        e.2.reverse = n.digest ∧
      (∀ h', h' < g → Merkle.groupRows ds opened[t].toList h' = Merkle.groupRows ds n.rows h') ∧
      ClimbLoggedG G tr ds opened[t].toList top e.1 e.2.reverse

private theorem belowLoggedG_parent (G : ByteOracleFn) {tr : OracleTrace} {ds : List Dimensions}
    {idxs : Array Nat} {opened : Array (Array (Array Goldilocks))} {top h : Nat} {n P : PNode}
    {e : Nat × List Digest} {s : Digest} (htop : h + 1 ≤ top)
    (he : BelowLoggedG G tr ds idxs opened top (h + 1) n e) (hidx : P.index = n.index / 2)
    (hparCov : (runQueries (merkleAns .v6Batch id G)
      (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) n.index n.digest s)).map
      (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst)
    (hinjCov : (runQueries (merkleAns .v6Batch id G)
      (MerkleRO.injectM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds P.rows h
        (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest s))).map
      (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst)
    (hdig : P.digest =
      Merkle.inject (WireBridgeG.v6HasherOf G) ds P.rows h
        (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest s))
    (hrows : ∀ h', h' ≤ h → Merkle.groupRows ds n.rows h' = Merkle.groupRows ds P.rows h') :
    BelowLoggedG G tr ds idxs opened top h P (e.1, s :: e.2) := by
  obtain ⟨hlen, hi, t, ht, ho, hit, hcl, hgr, hlog⟩ := he
  refine ⟨by simp only [List.length_cons]; omega, ?_, t, ht, ho, hit, ?_, ?_, ?_⟩
  · show e.1 >>> (top - h) = P.index
    rw [show top - h = (top - (h + 1)) + 1 by omega, Nat.shiftRight_add, hi,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, hidx]
  · show Merkle.climb (WireBridgeG.v6HasherOf G) ds opened[t].toList top e.1
      (Merkle.groupDigest (WireBridgeG.v6HasherOf G) ds opened[t].toList top) (s :: e.2).reverse =
      P.digest
    rw [List.reverse_cons, climb_append, List.length_reverse, hcl, hlen,
      show top - (top - (h + 1)) = h + 1 by omega, hi]
    simp only [Merkle.climb, Nat.add_sub_cancel]
    rw [hdig, inject_congr _ ((hgr h (Nat.lt_succ_self h)).trans (hrows h (Nat.le_refl h)))]
  · intro h' hh'
    exact (hgr h' (by omega)).trans (hrows h' (by omega))
  · unfold ClimbLoggedG
    dsimp only
    rw [List.reverse_cons, runQueries_climbM_snoc, List.length_reverse, hlen, hi,
      show hasherOf (merkleAns .v6Batch id G) = WireBridgeG.v6HasherOf G from rfl, hcl,
      show top - (top - (h + 1)) - 1 = h by omega,
      runQueries_injectM_congr (merkleAns .v6Batch id G) _
        ((hgr h (Nat.lt_succ_self h)).trans (hrows h (Nat.le_refl h))),
      List.map_append, List.map_append]
    exact List.append_subset.mpr ⟨List.append_subset.mpr ⟨hlog, hparCov⟩, hinjCov⟩

private theorem nodeParentM_covers (G : ByteOracleFn) {tr : OracleTrace} {ds : List Dimensions}
    {h : Nat} {n : PNode} {s : Digest} {belowSib : List (Nat × List Digest)}
    (hpar : (runQueries (merkleAns .v6Batch id G)
      (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) n.index n.digest s)).map
      (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst)
    (hinj : (runQueries (merkleAns .v6Batch id G)
      (MerkleRO.injectM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds n.rows h
        (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest s))).map
      (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst) :
    (runQueries (merkleAns .v6Batch id G)
      (Cryptix.CertiFRI.Exec.Stark.nodeParentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds h n s
        belowSib)).map (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
  simp only [Cryptix.CertiFRI.Exec.Stark.nodeParentM, runQueries_bind, runQueries_pure, List.append_nil,
    run_parentM, List.map_append]
  exact List.append_subset.mpr ⟨hpar, hinj⟩

private theorem ascendM_single_eq (ds : List Dimensions) (h : Nat) (n : PNode) (s : Digest)
    (sup : List Digest) :
    Cryptix.CertiFRI.Exec.Stark.ascendM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds h [n] (s :: sup) =
      (Cryptix.CertiFRI.Exec.Stark.nodeParentM ds h n s []).bind fun p => .pure (some ([p], sup)) := rfl

/-- One-level simulation and query coverage of `Exec.Stark.ascendM` (plus `BelowLoggedG` for all
accumulated paths) by `frontierLevelFuelGWithLog`. -/
private theorem ascendG_covers (G : ByteOracleFn) (tr : OracleTrace) (lhs : NatList)
    (ds : List Dimensions) (opened : Array (Array (Array Goldilocks))) (idxs : Array Nat)
    (top h : Nat) (hl : HeightsRel lhs ds)
    (hW : ∀ r ∈ opened.toList, Merkle.widthsMatch ds r.toList = true)
    (hB : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (htop : h + 1 ≤ top) :
    ∀ (fuel : Nat) (M : FrontierList) (N : List PNode) (proof : DigestBytesList)
      (sup : List Digest),
      FrontierAllWF (h + 1) M → FrontierStrictlySorted M →
      LRel (PNodeRel opened) (frontierToList M) N →
      (∀ n ∈ N, ∀ e ∈ n.below, BelowLoggedG G tr ds idxs opened top (h + 1) n e) →
      LRel DigestRel (digestBytesListToList proof) sup →
      (frontierLevelFuelG G fuel M proof lhs h).ok = 1 →
      (frontierLevelFuelGWithLog G fuel M proof lhs h).2 ⊆ tr →
      ∃ N' sup', Pruned.ascend (WireBridgeG.v6HasherOf G) ds h N sup = some (N', sup') ∧
        LRel (PNodeRel opened)
          (frontierToList (frontierLevelFuelG G fuel M proof lhs h).nodes) N' ∧
        LRel DigestRel (digestBytesListToList (frontierLevelFuelG G fuel M proof lhs h).proof)
          sup' ∧
        (∀ n ∈ N', ∀ e ∈ n.below, BelowLoggedG G tr ds idxs opened top h n e) ∧
        (∀ n ∈ N, ∀ e ∈ n.below, ∃ n' ∈ N', ∃ e' ∈ n'.below, e'.1 = e.1) ∧
        (runQueries (merkleAns .v6Batch id G)
          (Cryptix.CertiFRI.Exec.Stark.ascendM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds h N sup)).map
          (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst
  | 0, _, _, _, _, _, _, _, _, _, hok, _ => by simp [frontierLevelFuelG] at hok
  | _ + 1, .nil, N, proof, sup, _, _, hR, _, hP, _, _ => by
    cases N with
    | cons _ _ => exact hR.elim
    | nil =>
      refine ⟨[], sup, by simp [Pruned.ascend], by simp [frontierLevelFuelG,
        frontierToList, LRel], by simpa [frontierLevelFuelG] using hP,
        by simp, by simp, by simp [Cryptix.CertiFRI.Exec.Stark.ascendM]⟩
  | fuel + 1, .cons a rest, N, proof, sup, ⟨hwa, hwr⟩, hsort, hR, hbel, hP, hok, hsub => by
    cases N with
    | nil => exact hR.elim
    | cons n ns =>
    obtain ⟨hna, hRs⟩ := hR
    rcases haBits : a.bits with _ | ⟨abit, aPB⟩
    · have := hwa.2.1; rw [haBits] at this; simp [bitListLen] at this
    have hab01 : abit = 0 ∨ abit = 1 := by
      have := hwa.1; rw [haBits] at this; exact this.1
    have haIdx : a.idx = bitsToNum (.cons abit aPB) := by rw [← haBits]; exact hwa.2.2
    have haDiv : bitsToNum aPB = n.index / 2 := by
      rw [← hna.1, haIdx]; simp only [bitsToNum]; rcases hab01 with rfl | rfl <;> omega
    have hnIdx : bitsToNum (.cons abit aPB) = n.index := by rw [← haIdx, hna.1]
    obtain ⟨haIdxEq, haDigEq, ra, hra, hnra, hrra⟩ := hna
    cases rest with
    | nil =>
      cases ns with
      | cons _ _ => exact hRs.elim
      | nil =>
      cases proof with
      | nil =>
        unfold frontierLevelFuelG at hok; dsimp only at hok; rw [haBits] at hok; simp at hok
      | cons sib prest =>
        cases sup with
        | nil => exact hP.elim
        | cons s sup' =>
        obtain ⟨hsib, hPs⟩ := hP
        unfold frontierLevelFuelG
        unfold frontierLevelFuelGWithLog at hsub
        dsimp only at hsub ⊢
        rw [haBits] at hsub ⊢
        dsimp only at hsub ⊢
        have hsubC := List.Subset.trans (subset_logBind_left _ _) hsub
        have hsubR := List.Subset.trans (subset_logBind_right _ _) hsub
        rw [(compressOrderedGWithLog_tracks abit a.digest sib).val_eq G] at hsubR
        have hsubI := List.Subset.trans (subset_logMap _ _) hsubR
        have hC : compressOrderedG G abit a.digest sib =
            digestBytesOf (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest s) := by
          rw [haDigEq, hsib, WireBridgeG.compressOrderedG_eq G hab01, digestBytesToP3_digestBytesOf,
            hnIdx]
        have hparCov : (runQueries (merkleAns .v6Batch id G)
            (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) n.index n.digest s)).map
            (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
          have hc := compressOrderedGWithLog_covers_parentM G (bits := aPB) hab01 n.digest sib
          rw [hnIdx, hsib, digestBytesToP3_digestBytesOf, ← haDigEq, ← hsib] at hc
          exact List.Subset.trans hc (map_fst_subset_of_subset hsubC)
        have hinjCov : (runQueries (merkleAns .v6Batch id G)
            (MerkleRO.injectM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds n.rows h
              (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest s))).map
            (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
          rw [hnra]
          have hi := injectMaybeGWithLog_covers_injectM G hrra hl (hB ra hra) h
            (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest s)
          rw [← hC] at hi
          exact List.Subset.trans hi (map_fst_subset_of_subset hsubI)
        obtain ⟨-, hpr⟩ := WireBridgeG.pNodeRelG_parent G hl hB
          ⟨haIdxEq, haDigEq, ra, hra, hnra, hrra⟩ h _ (bitsToNum aPB) aPB haDiv _ hC
        refine ⟨[n.parent (WireBridgeG.v6HasherOf G) ds h s []], sup',
          WireBridgeG.ascendG_single G ds h n s sup', ⟨hpr, trivial⟩, hPs, ?_, ?_, ?_⟩
        · intro p hp e he
          simp only [List.mem_singleton] at hp; subst hp
          simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map] at he
          obtain ⟨e0, he0, rfl⟩ := he
          exact belowLoggedG_parent G htop (hbel n List.mem_cons_self e0 he0) rfl hparCov hinjCov
            rfl (fun _ _ => rfl)
        · intro m hm e he
          simp only [List.mem_singleton] at hm; subst hm
          refine ⟨_, List.mem_singleton_self _, (e.1, s :: e.2), ?_, rfl⟩
          simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map]
          exact ⟨e, he, rfl⟩
        · rw [ascendM_single_eq, runQueries_bind, runQueries_pure, List.append_nil]
          exact nodeParentM_covers G hparCov hinjCov
    | cons b brest =>
      cases ns with
      | nil => exact hRs.elim
      | cons n2 ns' =>
      obtain ⟨hnb, hRs'⟩ := hRs
      rcases hwr with ⟨hwb, hwbr⟩
      rcases hbBits : b.bits with _ | ⟨bbit, bPB⟩
      · have := hwb.2.1; rw [hbBits] at this; simp [bitListLen] at this
      have hbb01 : bbit = 0 ∨ bbit = 1 := by
        have := hwb.1; rw [hbBits] at this; exact this.1
      have hbIdx : b.idx = bitsToNum (.cons bbit bPB) := by rw [← hbBits]; exact hwb.2.2
      have hbDiv : bitsToNum bPB = n2.index / 2 := by
        rw [← hnb.1, hbIdx]; simp only [bitsToNum]; rcases hbb01 with rfl | rfl <;> omega
      have hablt : n.index < n2.index := by rw [← haIdxEq, ← hnb.1]; exact hsort.1
      unfold frontierLevelFuelG at hok ⊢
      unfold frontierLevelFuelGWithLog at hsub
      dsimp only at hok hsub ⊢
      rw [haBits, hbBits] at hok hsub ⊢
      dsimp only at hok hsub ⊢
      by_cases hpar : bitsToNum aPB = bitsToNum bPB
      · have hparB : (bitsToNum aPB == bitsToNum bPB) = true := beq_iff_eq.mpr hpar
        simp only [hparB, ↓reduceIte] at hok hsub ⊢
        have hpar' : n.index / 2 = n2.index / 2 := by rw [← haDiv, ← hbDiv, hpar]
        have hev : n.index % 2 = 0 := by omega
        have hod : n2.index % 2 = 1 := by omega
        have hsubC := List.Subset.trans (subset_logBind_left _ _) hsub
        have hsubR1 := List.Subset.trans (subset_logBind_right _ _) hsub
        rw [(v6MerkleCompressGWithLog_tracks a.digest b.digest).val_eq G] at hsubR1
        have hsubI := List.Subset.trans (subset_logBind_left _ _) hsubR1
        have hsubR2 := List.Subset.trans (subset_logBind_right _ _) hsubR1
        have hsubT := List.Subset.trans (subset_logMap _ _) hsubR2
        generalize htailEq : frontierLevelFuelG G fuel brest proof lhs h = tail at hok ⊢
        have hfl : assertSameClaims (selectRowsLe a.rows lhs h) (selectRowsLe b.rows lhs h) = 1 ∧
            tail.ok = 1 := by
          by_cases h1 : assertSameClaims (selectRowsLe a.rows lhs h)
              (selectRowsLe b.rows lhs h) = 1
          · by_cases h3 : tail.ok = 1
            · exact ⟨h1, h3⟩
            · simp [beq_false_of_ne h3] at hok
          · simp [beq_false_of_ne h1] at hok
        have hsel := (assertSameClaims_eq_one_iff _ _).mp hfl.1
        obtain ⟨ihN, ihS, ihAsc, ihR, ihP, ihB, ihC, ihCov⟩ := ascendG_covers G tr lhs ds opened idxs
          top h hl hW hB htop fuel brest ns' proof sup hwbr
          (frontierStrictlySorted_tail (frontierStrictlySorted_tail hsort)) hRs'
          (fun m hm e he => hbel m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) e he) hP
          (htailEq ▸ hfl.2) hsubT
        rw [htailEq] at ihR ihP
        have hC : v6MerkleCompressG G a.digest b.digest =
            digestBytesOf (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest n2.digest) := by
          rw [haDigEq, hnb.2.1, v6MerkleCompressG_digestBytesOf, parent_even hev]
        have hparCov1 : (runQueries (merkleAns .v6Batch id G)
            (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1})
              n.index n.digest n2.digest)).map (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
          have hc := v6MerkleCompressGWithLog_covers_parentM_even G hev n.digest n2.digest
          rw [← haDigEq, ← hnb.2.1] at hc
          exact List.Subset.trans hc (map_fst_subset_of_subset hsubC)
        have hparCov2 : (runQueries (merkleAns .v6Batch id G)
            (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1})
              n2.index n2.digest n.digest)).map (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
          have hc := v6MerkleCompressGWithLog_covers_parentM_odd G hod n.digest n2.digest
          rw [← haDigEq, ← hnb.2.1] at hc
          exact List.Subset.trans hc (map_fst_subset_of_subset hsubC)
        have hinjCov : (runQueries (merkleAns .v6Batch id G)
            (MerkleRO.injectM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds n.rows h
              (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest n2.digest))).map
            (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
          rw [hnra]
          have hi := injectMaybeGWithLog_covers_injectM G hrra hl (hB ra hra) h
            (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest n2.digest)
          rw [← hC] at hi
          exact List.Subset.trans hi (map_fst_subset_of_subset hsubI)
        obtain ⟨-, hpr⟩ := WireBridgeG.pNodeRelG_parent G hl hB
          ⟨haIdxEq, haDigEq, ra, hra, hnra, hrra⟩ h _ (bitsToNum aPB) aPB haDiv _ hC
        obtain ⟨-, -, rb, hrb, hnrb, hrrb⟩ := hnb
        have hgr : ∀ h', h' ≤ h → Merkle.groupRows ds n2.rows h' = Merkle.groupRows ds n.rows h' := by
          intro h' hh'
          have hsr := selectRows_eq_of_selectRowsLe (ds.map (·.width)) a.rows b.rows lhs
            (rowsShape_of hrra (hW ra hra)) (rowsShape_of hrrb (hW rb hrb)) hsel h' hh'
          rw [hnra, hnrb]
          exact (groupRows_eq_of_selectRows hl hrra hrrb hsr).symm
        have hparEq : Merkle.parent (WireBridgeG.v6HasherOf G) n2.index n2.digest n.digest =
            Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest n2.digest := by
          rw [parent_even hev, parent_odd hod]
        refine ⟨_, ihS, WireBridgeG.ascendG_pair G ds h n n2 ns' sup hpar' ihAsc, ⟨hpr, ihR⟩, ihP,
          ?_, ?_, ?_⟩
        · intro p hp e he
          rcases List.mem_cons.mp hp with rfl | hp
          · simp only [Pruned.Node.parent, Pruned.addSibling, List.mem_append, List.mem_map] at he
            rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
            · exact belowLoggedG_parent G htop (hbel n List.mem_cons_self e0 he0) rfl hparCov1
                hinjCov rfl (fun _ _ => rfl)
            · exact belowLoggedG_parent G htop
                (hbel n2 (List.mem_cons_of_mem _ List.mem_cons_self) e0 he0) hpar' hparCov2
                (by simp only [Pruned.Node.parent, hparEq]; exact hinjCov)
                (by show Merkle.inject _ ds n.rows h _ = Merkle.inject _ ds n.rows h _; rw [hparEq])
                hgr
          · exact ihB p hp e he
        · intro m hm e he
          rcases List.mem_cons.mp hm with rfl | hm
          · refine ⟨_, List.mem_cons_self, (e.1, n2.digest :: e.2), ?_, rfl⟩
            simp only [Pruned.Node.parent, Pruned.addSibling, List.mem_append, List.mem_map]
            exact Or.inl ⟨e, he, rfl⟩
          · rcases List.mem_cons.mp hm with rfl | hm
            · refine ⟨_, List.mem_cons_self, (e.1, n.digest :: e.2), ?_, rfl⟩
              simp only [Pruned.Node.parent, Pruned.addSibling, List.mem_append, List.mem_map]
              exact Or.inr ⟨e, he, rfl⟩
            · obtain ⟨n', hn', e', he', hee⟩ := ihC m hm e he
              exact ⟨n', List.mem_cons_of_mem _ hn', e', he', hee⟩
        · conv_lhs => arg 2; arg 2; unfold Cryptix.CertiFRI.Exec.Stark.ascendM
          simp only [hpar', ↓reduceIte, runQueries_bind, Cryptix.CertiFRI.Exec.Stark.run_ascendM,
            show hasherOf (merkleAns .v6Batch id G) = WireBridgeG.v6HasherOf G from rfl, ihAsc,
            runQueries_pure, List.append_nil, List.map_append]
          exact List.append_subset.mpr ⟨ihCov, nodeParentM_covers G hparCov1 hinjCov⟩
      · have hparF : (bitsToNum aPB == bitsToNum bPB) = false := beq_false_of_ne hpar
        simp only [hparF, Bool.false_eq_true, ↓reduceIte] at hok hsub ⊢
        have hpar' : ¬ n.index / 2 = n2.index / 2 := by rw [← haDiv, ← hbDiv]; exact hpar
        cases proof with
        | nil => simp at hok
        | cons sib prest =>
          cases sup with
          | nil => exact hP.elim
          | cons s sup' =>
          obtain ⟨hsib, hPs⟩ := hP
          dsimp only at hok hsub ⊢
          have hsubC := List.Subset.trans (subset_logBind_left _ _) hsub
          have hsubR1 := List.Subset.trans (subset_logBind_right _ _) hsub
          rw [(compressOrderedGWithLog_tracks abit a.digest sib).val_eq G] at hsubR1
          have hsubI := List.Subset.trans (subset_logBind_left _ _) hsubR1
          have hsubR2 := List.Subset.trans (subset_logBind_right _ _) hsubR1
          have hsubT := List.Subset.trans (subset_logMap _ _) hsubR2
          generalize htailEq : frontierLevelFuelG G fuel (.cons b brest) prest lhs h = tail
            at hok ⊢
          have hfl : tail.ok = 1 := by
            by_cases h2 : tail.ok = 1
            · exact h2
            · simp [beq_false_of_ne h2] at hok
          obtain ⟨ihN, ihS, ihAsc, ihR, ihP, ihB, ihC, ihCov⟩ := ascendG_covers G tr lhs ds opened
            idxs top h hl hW hB htop fuel (.cons b brest) (n2 :: ns') prest sup' ⟨hwb, hwbr⟩
            hsort.2 ⟨hnb, hRs'⟩ (fun m hm e he => hbel m (List.mem_cons_of_mem _ hm) e he) hPs
            (htailEq ▸ hfl) hsubT
          rw [htailEq] at ihR ihP
          have hC : compressOrderedG G abit a.digest sib =
              digestBytesOf (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest s) := by
            rw [haDigEq, hsib, WireBridgeG.compressOrderedG_eq G hab01,
              digestBytesToP3_digestBytesOf, hnIdx]
          have hparCov : (runQueries (merkleAns .v6Batch id G)
              (MerkleRO.parentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) n.index n.digest s)).map
              (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
            have hc := compressOrderedGWithLog_covers_parentM G (bits := aPB) hab01 n.digest sib
            rw [hnIdx, hsib, digestBytesToP3_digestBytesOf, ← haDigEq, ← hsib] at hc
            exact List.Subset.trans hc (map_fst_subset_of_subset hsubC)
          have hinjCov : (runQueries (merkleAns .v6Batch id G)
              (MerkleRO.injectM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds n.rows h
                (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest s))).map
              (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
            rw [hnra]
            have hi := injectMaybeGWithLog_covers_injectM G hrra hl (hB ra hra) h
              (Merkle.parent (WireBridgeG.v6HasherOf G) n.index n.digest s)
            rw [← hC] at hi
            exact List.Subset.trans hi (map_fst_subset_of_subset hsubI)
          obtain ⟨-, hpr⟩ := WireBridgeG.pNodeRelG_parent G hl hB
            ⟨haIdxEq, haDigEq, ra, hra, hnra, hrra⟩ h _ (bitsToNum aPB) aPB haDiv _ hC
          refine ⟨_, ihS, WireBridgeG.ascendG_unpaired G ds h n n2 ns' s sup' hpar' ihAsc,
            ⟨hpr, ihR⟩, ihP, ?_, ?_, ?_⟩
          · intro p hp e he
            rcases List.mem_cons.mp hp with rfl | hp
            · simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map] at he
              obtain ⟨e0, he0, rfl⟩ := he
              exact belowLoggedG_parent G htop (hbel n List.mem_cons_self e0 he0) rfl hparCov
                hinjCov rfl (fun _ _ => rfl)
            · exact ihB p hp e he
          · intro m hm e he
            rcases List.mem_cons.mp hm with rfl | hm
            · refine ⟨_, List.mem_cons_self, (e.1, s :: e.2), ?_, rfl⟩
              simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map]
              exact ⟨e, he, rfl⟩
            · obtain ⟨n', hn', e', he', hee⟩ := ihC m hm e he
              exact ⟨n', List.mem_cons_of_mem _ hn', e', he', hee⟩
          · conv_lhs => arg 2; arg 2; unfold Cryptix.CertiFRI.Exec.Stark.ascendM
            simp only [hpar', ↓reduceIte, runQueries_bind, Cryptix.CertiFRI.Exec.Stark.run_ascendM,
              show hasherOf (merkleAns .v6Batch id G) = WireBridgeG.v6HasherOf G from rfl, ihAsc,
              runQueries_pure, List.append_nil, List.map_append]
            exact List.append_subset.mpr ⟨ihCov, nodeParentM_covers G hparCov hinjCov⟩

/-- Multi-level simulation and query coverage of `Exec.Stark.walkM` by `frontierFoldGWithLog`. -/
private theorem walkG_covers (G : ByteOracleFn) (tr : OracleTrace) (lhs : NatList)
    (ds : List Dimensions) (opened : Array (Array (Array Goldilocks))) (idxs : Array Nat)
    (top : Nat) (hl : HeightsRel lhs ds)
    (hW : ∀ r ∈ opened.toList, Merkle.widthsMatch ds r.toList = true)
    (hB : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) :
    ∀ (g : Nat) (M : FrontierList) (N : List PNode) (proof : DigestBytesList)
      (sup : List Digest), g ≤ top →
      FrontierAllWF g M → FrontierStrictlySorted M →
      LRel (PNodeRel opened) (frontierToList M) N →
      (∀ n ∈ N, ∀ e ∈ n.below, BelowLoggedG G tr ds idxs opened top g n e) →
      LRel DigestRel (digestBytesListToList proof) sup →
      (frontierFoldG G M proof lhs g).ok = 1 →
      (frontierFoldGWithLog G M proof lhs g).2 ⊆ tr →
      ∃ N' sup', Pruned.walk (WireBridgeG.v6HasherOf G) ds g N sup = some (N', sup') ∧
        LRel (PNodeRel opened)
          (frontierToList (frontierFoldG G M proof lhs g).nodes) N' ∧
        LRel DigestRel (digestBytesListToList (frontierFoldG G M proof lhs g).proof) sup' ∧
        (∀ n ∈ N', ∀ e ∈ n.below, BelowLoggedG G tr ds idxs opened top 0 n e) ∧
        (∀ n ∈ N, ∀ e ∈ n.below, ∃ n' ∈ N', ∃ e' ∈ n'.below, e'.1 = e.1) ∧
        (runQueries (merkleAns .v6Batch id G)
          (Cryptix.CertiFRI.Exec.Stark.walkM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds g N sup)).map
          (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst
  | 0, M, N, proof, sup, _, _, _, hR, hbel, hP, _, _ =>
    ⟨N, sup, rfl, by simpa [frontierFoldG] using hR, by simpa [frontierFoldG] using hP, hbel,
      fun n hn e he => ⟨n, hn, e, he, rfl⟩, by simp [Cryptix.CertiFRI.Exec.Stark.walkM]⟩
  | g + 1, M, N, proof, sup, htop, hwf, hsort, hR, hbel, hP, hok, hsub => by
    unfold frontierFoldG at hok ⊢
    unfold frontierFoldGWithLog at hsub
    dsimp only at hok hsub ⊢
    have hsubStep := List.Subset.trans (subset_logBind_left _ _) hsub
    have hsubTail := List.Subset.trans (subset_logBind_right _ _) hsub
    rw [(frontierLevelFuelGWithLog_tracks (frontierLen M + 1) M proof lhs g).val_eq G] at hsubTail
    set st := frontierLevelFuelG G (frontierLen M + 1) M proof lhs g
    have hst1 : st.ok = 1 :=
      (WireBridgeG.frontierLevelFuelG_ok_zero_or_one G lhs g (frontierLen M + 1) M proof).resolve_left
        fun h0 => by simp [st, h0] at hok
    have hstf : (st.ok == 0) = false := by simp [hst1]
    simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hok hsubTail ⊢
    have hlev := WireBridgeG.frontierLevelFuelG_sound G lhs g (frontierLen M + 1) M proof hwf
      hsort hst1
    obtain ⟨N1, S1, hasc, hR1, hP1, hB1, hC1, hCov1⟩ := ascendG_covers G tr lhs ds opened idxs top g
      hl hW hB htop (frontierLen M + 1) M N proof sup hwf hsort hR hbel hP hst1 hsubStep
    obtain ⟨N2, S2, hwalk, hR2, hP2, hB2, hC2, hCov2⟩ := walkG_covers G tr lhs ds opened idxs top
      hl hW hB g st.nodes N1 st.proof S1 (by omega) hlev.1 hlev.2.1 hR1 hB1 hP1 hok hsubTail
    refine ⟨N2, S2, by simp [Pruned.walk, hasc, hwalk], hR2, hP2, hB2, ?_, ?_⟩
    · intro n hn e he
      obtain ⟨n1, hn1, e1, he1, h1⟩ := hC1 n hn e he
      obtain ⟨n2, hn2, e2, he2, h2⟩ := hC2 n1 hn1 e1 he1
      exact ⟨n2, hn2, e2, he2, h2.trans h1⟩
    · unfold Cryptix.CertiFRI.Exec.Stark.walkM
      rw [runQueries_bind, Cryptix.CertiFRI.Exec.Stark.run_ascendM,
        show hasherOf (merkleAns .v6Batch id G) = WireBridgeG.v6HasherOf G from rfl, hasc,
        List.map_append]
      refine List.append_subset.mpr ⟨hCov1, ?_⟩
      dsimp only
      split
      · exact hCov2
      · simp

private theorem mmcsVerifyMultiGWithLog_decomp (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat} (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    let leaves := frontierLeavesG G indices rows lhs logMax
    let sorted := frontierSortFuel (frontierLen leaves.nodes + 2) leaves.nodes
    let tr := (mmcsVerifyMultiGWithLog G cap rows lhs indices proof logMax).2
    (frontierLeavesGWithLog G indices rows lhs logMax).2 ⊆ tr ∧
      (frontierFoldGWithLog G sorted.nodes proof lhs logMax).2 ⊆ tr := by
  obtain ⟨hlen, hl1, hs1, -, -, -, -, -⟩ := WireBridgeG.mmcsVerifyMultiG_unfold G hok
  dsimp only
  unfold mmcsVerifyMultiGWithLog
  have hlenF : (u64List3Len rows != bitListListLen indices) = false := by simp [hlen]
  simp only [hlenF, Bool.false_eq_true, ↓reduceIte]
  refine ⟨subset_logBind_left _ _, List.Subset.trans ?_ (subset_logBind_right _ _)⟩
  rw [(frontierLeavesGWithLog_tracks indices rows lhs logMax).val_eq G]
  simp only [show ((frontierLeavesG G indices rows lhs logMax).ok == 0) = false by simp [hl1],
    show ((frontierSortFuel (frontierLen (frontierLeavesG G indices rows lhs logMax).nodes + 2)
      (frontierLeavesG G indices rows lhs logMax).nodes).ok == 0) = false by simp [hs1],
    Bool.false_eq_true, ↓reduceIte]
  exact subset_logMap _ _

/-- **Base-field MMCS query coverage:** whenever `mmcsVerifyMultiG` accepts, its logging trace
`mmcsVerifyMultiGWithLog` covers every `leafInput` and `nodeInput` query executed by
`FixedCheckM.prunedVerifyM .v6Batch id` (both `restorePathsM` and `verifyOpeningsM`). -/
theorem mmcsVerifyMultiGWithLog_covers_prunedMmcs (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat} {root : Digest} {dims : Array Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array Goldilocks))} {pp : PrunedPaths Digest}
    (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = logMax)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices) idxs.toList)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices logMax indices) (hpp : PathsRel proof pp)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    runQueries G (prunedVerifyM .v6Batch id root dims idxs opened pp) ⊆
      (mmcsVerifyMultiGWithLog G cap rows lhs indices proof logMax).2.map Prod.fst := by
  set tr := (mmcsVerifyMultiGWithLog G cap rows lhs indices proof logMax).2
  obtain ⟨hlen, hl1, hs1, hf1, hfp, mroot, hfn, -⟩ := WireBridgeG.mmcsVerifyMultiG_unfold G hok
  obtain ⟨hsubLeaves, hsubFold⟩ := mmcsVerifyMultiGWithLog_decomp G hok
  set ds := dims.toList with hds
  set I := bitListListToList indices with hI
  set Q := u64List3ToList rows with hQ
  have hlenI : I.length = idxs.size := by simpa using hidx.length_eq
  have hlenQ : Q.length = opened.size := by simpa using hrows.length_eq
  have hIQ : I.length = Q.length := by
    rw [hI, hQ, length_bitListListToList, length_u64List3ToList]; omega
  have hsz : opened.size = idxs.size := by omega
  have hleaves := WireBridgeG.frontierLeavesG_sound G lhs logMax indices rows hvIdx hl1
  have hsorted := frontierSortFuel_sound logMax _ _ hleaves.1 (by omega) hs1
  set S := (frontierSortFuel (frontierLen (frontierLeavesG G indices rows lhs logMax).nodes + 2)
    (frontierLeavesG G indices rows lhs logMax).nodes).nodes
  have hqnode : ∀ (t : Nat) (h1 : t < I.length) (h2 : t < Q.length),
      FrontierMem
        (FrontierNode.mk (bitsToNum I[t]) I[t] Q[t] (leafHashAtG G Q[t] lhs logMax).digest) S :=
    fun t h1 h2 => (hsorted.2.2 _).mpr (hleaves.2 _ _ (queryPairMem_getElem indices rows t h1 h2)).2
  have hIt : ∀ (t : Nat) (h1 : t < I.length) (h3 : t < idxs.size), bitsToNum I[t] = idxs[t] :=
    fun t h1 h3 => by
      rw [← Array.getElem_toList]; exact LRel.getElem hidx t h1 (by simpa using h3)
  have hQt : ∀ (t : Nat) (h2 : t < Q.length) (h4 : t < opened.size), RowsRel Q[t] opened[t] :=
    fun t h2 h4 => by
      rw [← Array.getElem_toList]; exact LRel.getElem hrows t h2 (by simpa using h4)
  have hleafCov : ∀ (t : Nat) (ho : t < opened.size),
      (runQueries (merkleAns .v6Batch id G)
        (MerkleRO.groupDigestM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds opened[t].toList
          logMax)).map (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
    intro t ho
    have h1 : t < I.length := by omega
    have h2 : t < Q.length := by omega
    exact List.Subset.trans (leafHashAtGWithLog_covers_groupDigestM G (hQt t h2 ho) hl
        (hbound _ (Array.getElem_mem_toList ho)) logMax)
      (map_fst_subset_of_subset
        (List.Subset.trans (frontierLeavesGWithLog_sub_of_mem G lhs logMax indices rows
          (queryPairMem_getElem indices rows t h1 h2)) hsubLeaves))
  have hdup : ∀ (t t' : Nat) (ht : t < idxs.size) (ht' : t' < idxs.size),
      idxs[t] = idxs[t'] → opened[t]'(by omega) = opened[t']'(by omega) ∧
        Q[t]'(by omega) = Q[t']'(by omega) := by
    intro t t' ht ht' he
    have heq := frontierStrictlySorted_unique hsorted.2.1 _ _ (hqnode t (by omega) (by omega))
      (hqnode t' (by omega) (by omega))
      (by simp only; rw [hIt t (by omega) ht, hIt t' (by omega) ht', he])
    have hQe : Q[t]'(by omega) = Q[t']'(by omega) := by
      simp only [FrontierNode.mk.injEq] at heq; exact heq.2.2.1
    refine ⟨RowsRel.unique (hQt t (by omega) (by omega)) ?_, hQe⟩
    rw [hQe]; exact hQt t' (by omega) (by omega)
  set queries := idxs.toList.zip (opened.toList.map (·.toList)) with hqueries
  have hmemq : ∀ x, x ∈ queries ↔ ∃ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size),
      x = (idxs[t], opened[t].toList) := by
    intro x
    rw [hqueries, List.mem_iff_getElem]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [List.length_zip, List.length_map, Array.length_toList] at ht
      exact ⟨t, by omega, by omega, by simp⟩
    · rintro ⟨t, ht, ho, rfl⟩
      exact ⟨t, by simp; omega, by simp⟩
  set sortedQ := queries.mergeSort (fun a b => decide (a.1 ≤ b.1))
  have hpw : sortedQ.Pairwise (fun a b => a.1 ≤ b.1) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat × List (Array Goldilocks) =>
      decide (a.1 ≤ b.1)) (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
      (fun a b => by simp; omega) queries
    exact this.imp (fun h => by simpa using h)
  obtain ⟨hE1, hE2, hE3⟩ := PrunedLeaves.eraseRepsBy_fst sortedQ hpw
  set E := sortedQ.eraseRepsBy (fun a b => a.1 == b.1)
  have hEq : ∀ y ∈ E, ∃ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size),
      y = (idxs[t], opened[t].toList) := fun y hy =>
    (hmemq y).mp (List.mem_mergeSort.mp (hE2 y hy))
  have hEex : ∀ (t : Nat) (ht : t < idxs.size), ∃ y ∈ E, y.1 = idxs[t] := by
    intro t ht
    obtain ⟨y, hy, hyx⟩ := hE3 (idxs[t], opened[t].toList)
      (List.mem_mergeSort.mpr ((hmemq _).mpr ⟨t, ht, by omega, rfl⟩))
    exact ⟨y, hy, hyx⟩
  let mk : Nat × List (Array Goldilocks) → PNode := fun q =>
    { index := q.1, rows := q.2, digest := Merkle.groupDigest (WireBridgeG.v6HasherOf G) ds q.2 logMax,
      below := [(q.1, [])] }
  have hRq : ∀ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size) (m : FrontierNode),
      m.idx = idxs[t] → m.rows = Q[t]'(by omega) →
      m.digest = (leafHashAtG G (Q[t]'(by omega)) lhs logMax).digest →
      PNodeRel opened m (mk (idxs[t], opened[t].toList)) := by
    intro t ht ho m hmi hmr hmd
    have hrt := hQt t (by omega) ho
    obtain ⟨-, hdig⟩ := WireBridgeG.leafHashAtG_eq G hrt hl
      (hbound _ (Array.getElem_mem_toList ho)) logMax
    refine ⟨hmi, ?_, opened[t], Array.getElem_mem_toList ho, rfl, hmr ▸ hrt⟩
    rw [hmd, hdig]
  have hR0 : LRel (PNodeRel opened) (frontierToList S) (E.map mk) := by
    refine LRel.map_right mk (fun _ _ h => h) ?_
    refine lrel_of_sorted (fun m q => PNodeRel opened m (mk q)) (·.idx) Prod.fst
      (fun _ _ h => h.1) _ _ (frontierToList_sorted hsorted.2.1) hE1 ?_ ?_
    · intro a ha
      obtain ⟨bits, r, hm, rfl⟩ := WireBridgeG.frontierLeavesG_mem G lhs logMax indices rows a
        ((hsorted.2.2 a).mp (mem_frontierToList.mp ha))
      obtain ⟨t, h1, _, e1, e2⟩ := queryPairMem_index hm
      have h1' : t < I.length := by rwa [← hI] at h1
      obtain ⟨y, hy, hy1⟩ := hEex t (by omega)
      obtain ⟨t', ht', ho', rfl⟩ := hEq y hy
      obtain ⟨_, hQe⟩ := hdup t' t ht' (by omega) hy1
      refine ⟨_, hy, hRq t' ht' ho' _ ?_ ?_ ?_⟩
      · show bitsToNum bits = idxs[t']
        rw [← e1, hIt t h1' (by omega)]; exact hy1.symm
      · show r = Q[t']; rw [← e2, hQe]
      · show (leafHashAtG G r lhs logMax).digest = (leafHashAtG G Q[t'] lhs logMax).digest
        rw [← e2, hQe]
    · intro y hy
      obtain ⟨t, ht, ho, rfl⟩ := hEq y hy
      exact ⟨_, mem_frontierToList.mpr (hqnode t (by omega) (by omega)),
        hRq t ht ho _ (hIt t (by omega) ht) rfl rfl⟩
  have hB0 : ∀ n ∈ E.map mk, ∀ e ∈ n.below, BelowLoggedG G tr ds idxs opened logMax logMax n e := by
    intro n hn e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
    obtain ⟨t, ht, ho, rfl⟩ := hEq y hy
    simp only [mk, List.mem_singleton] at he; subst he
    exact ⟨by simp, by simp only [Nat.sub_self, Nat.shiftRight_zero]; rfl, t, ht, ho, rfl,
      by simp only [List.reverse_nil, Merkle.climb]; rfl, fun _ _ => rfl,
      by simp [ClimbLoggedG, MerkleRO.climbM]⟩
  have hC0 : ∀ (t : Nat) (ht : t < idxs.size), ∃ n ∈ E.map mk, ∃ e ∈ n.below, e.1 = idxs[t] := by
    intro t ht
    obtain ⟨y, hy, hy1⟩ := hEex t ht
    exact ⟨mk y, List.mem_map_of_mem hy, (y.1, []), List.mem_singleton_self _, hy1⟩
  obtain ⟨N', sup', hwalk, hRN, hPN, hBN, hCN, hwalkCov⟩ := walkG_covers G tr lhs ds opened idxs
    logMax hl hwidths hbound logMax S (E.map mk) proof pp.siblingHashes.toList (Nat.le_refl _)
    hsorted.1 hsorted.2.1 hR0 hB0 hpp hf1 hsubFold
  rw [hfp] at hPN
  rw [hfn] at hRN
  have hsup : sup' = [] := by cases sup' with | nil => rfl | cons _ _ => exact hPN.elim
  obtain ⟨nr, rfl⟩ : ∃ nr, N' = [nr] := by
    rcases N' with _ | ⟨nr, _ | ⟨_, _⟩⟩
    · exact hRN.elim
    · exact ⟨nr, rfl⟩
    · exact hRN.2.elim
  subst hsup
  have hcov : ∀ (t : Nat) (ht : t < idxs.size), ∃ e ∈ nr.below, e.1 = idxs[t] := by
    intro t ht
    obtain ⟨n, hn, e, he, he1⟩ := hC0 t ht
    obtain ⟨n', hn', e', he', he'1⟩ := hCN n hn e he
    simp only [List.mem_singleton] at hn'; subst hn'
    exact ⟨e', he', he'1.trans he1⟩
  obtain ⟨ps, hps, hpsRel⟩ := mapM_lookup nr.below idxs.toList (fun i hi => by
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
    simp only [Array.length_toList] at ht
    simpa using hcov t ht)
  have hleavesCov : (runQueries (merkleAns .v6Batch id G)
      (Cryptix.CertiFRI.Exec.Stark.leavesM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds logMax queries)).map
      (merkleQuery .v6Batch id) ⊆ tr.map Prod.fst := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    unfold Cryptix.CertiFRI.Exec.Stark.leavesM at hq
    have hq' := runQueries_mapM_oc_subset (merkleAns .v6Batch id G) _
      (qs := (E.flatMap fun p : Nat × List (Array Goldilocks) =>
        runQueries (merkleAns .v6Batch id G)
          ((MerkleRO.groupDigestM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds p.2 logMax).bind
            fun d => .pure ({ index := p.1, rows := p.2, digest := d, below := [(p.1, [])] } : PNode))))
      E (fun a ha z hz => List.mem_flatMap.mpr ⟨a, ha, hz⟩) hq
    obtain ⟨y, hy, hqy⟩ := List.mem_flatMap.mp hq'
    obtain ⟨t, _, ho, rfl⟩ := hEq y hy
    simp only [runQueries_bind, runQueries_pure, List.append_nil] at hqy
    exact hleafCov t ho (List.mem_map_of_mem hqy)
  have hd : (dims.isEmpty || opened.size != idxs.size) = false := by
    simp [Array.isEmpty, hne, hsz]
  have hrp : restorePaths (WireBridgeG.v6HasherOf G) dims idxs opened pp = some ps.toArray := by
    unfold restorePaths
    simp only [hd, Bool.false_eq_true, ↓reduceIte, ← hds, htop]
    rw [show Pruned.leaves (WireBridgeG.v6HasherOf G) ds logMax
        (idxs.toList.zip (opened.toList.map (·.toList))) = E.map mk from rfl, hwalk]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Array.mapM_eq_mapM_toList, hps]
    rfl
  unfold prunedVerifyM
  rw [runQueries_bind, run_mapQueries, Cryptix.CertiFRI.Exec.Stark.run_restorePathsM,
    show hasherOf (merkleAns .v6Batch id G) = WireBridgeG.v6HasherOf G from rfl, hrp]
  refine List.append_subset.mpr ⟨?_, ?_⟩
  · rw [runQueries_mapQueries]
    unfold Cryptix.CertiFRI.Exec.Stark.restorePathsM
    simp only [hd, Bool.false_eq_true, ↓reduceIte, ← hds, htop, runQueries_bind,
      Cryptix.CertiFRI.Exec.Stark.run_leavesM,
      show hasherOf (merkleAns .v6Batch id G) = WireBridgeG.v6HasherOf G from rfl, List.map_append]
    refine List.append_subset.mpr ⟨hleavesCov, ?_⟩
    rw [show Pruned.leaves (WireBridgeG.v6HasherOf G) ds logMax
        (idxs.toList.zip (opened.toList.map (·.toList))) = E.map mk from rfl]
    split
    · rw [runQueries_bind, Cryptix.CertiFRI.Exec.Stark.run_walkM, List.map_append]
      refine List.append_subset.mpr ⟨hwalkCov, ?_⟩
      cases Pruned.walk (hasherOf (merkleAns .v6Batch id G)) ds logMax (E.map mk)
          pp.siblingHashes.toList with
      | none => simp
      | some res =>
        rcases res with ⟨ns, rem⟩
        cases rem <;> simp
    · simp
  · dsimp only
    rw [runQueries_mapQueries]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    unfold verifyOpeningsM at hq
    split at hq
    · obtain ⟨c, hc, hqc⟩ := runQueries_allM_subset (merkleAns .v6Batch id G) _ q hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at ht
      have hpslen : ps.length = idxs.size := by simpa using hpsRel.length_eq.symm
      unfold verifyQueryM at hqc
      rw [Array.getElem?_eq_getElem ht, Array.getElem?_eq_getElem (by omega : t < opened.size),
        List.getElem?_toArray, List.getElem?_eq_getElem (by omega : t < ps.length)] at hqc
      obtain ⟨p, hpm, hpe⟩ := LRel.getElem hpsRel t (by simpa using ht) (by omega)
      simp only [Array.getElem_toList] at hpm hpe
      rw [hpe] at hqc
      obtain ⟨-, -, t', ht', ho', hit', -, -, hclog⟩ := hBN nr List.mem_cons_self _ hpm
      obtain ⟨hop, -⟩ := hdup t' t ht' ht hit'
      unfold verifyOpeningM at hqc
      simp only [← hds, htop] at hqc
      by_cases hcond : (dims.size != 0 && Merkle.widthsMatch ds opened[t].toList &&
          p.reverse.length == logMax && decide (idxs[t] < 2 ^ logMax)) = true
      · simp only [hcond, ↓reduceIte, runQueries_bind, runQueries_pure, List.append_nil,
          run_groupDigestM, List.mem_append] at hqc
        rcases hqc with hql | hqcl
        · exact hleafCov t (by omega) (List.mem_map_of_mem hql)
        · rw [← hop] at hqcl
          exact hclog (List.mem_map_of_mem hqcl)
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, runQueries_pure,
          List.not_mem_nil] at hqc
    · cases hq

private theorem eraseRepsBy_map_aux {α β : Type*} (f : α → β) (r : α → α → Bool)
    (s : β → β → Bool) (h : ∀ a b, s (f a) (f b) = r a b) :
    ∀ l : List α, (l.map f).eraseRepsBy s = (l.eraseRepsBy r).map f := by
  have hloop : ∀ (a : α) (l acc : List α),
      List.eraseRepsBy.loop s (f a) (l.map f) (acc.map f) =
        (List.eraseRepsBy.loop r a l acc).map f := by
    intro a l
    induction l generalizing a with
    | nil => intro acc; simp [List.eraseRepsBy.loop, List.map_reverse]
    | cons b bs ih =>
      intro acc
      simp only [List.map_cons]
      unfold List.eraseRepsBy.loop
      rw [h a b]
      cases r a b
      · simpa only [List.map_cons] using ih b (a :: acc)
      · exact ih a acc
  intro l
  cases l with
  | nil => rfl
  | cons a as =>
    simp only [List.map_cons, List.eraseRepsBy]
    simpa only [List.map_nil] using hloop a as []

private def mapPNodeFlat (n : Pruned.Node GoldilocksExt3 Digest) : PNode :=
  { n with rows := flatRows n.rows }

private theorem groupRows_flat_toArray (ds : List Dimensions) (rows : List (Array GoldilocksExt3))
    (h : Nat) :
    flatten3 (Merkle.groupRows ds rows h).toArray =
      (Merkle.groupRows (flatDims ds) (flatRows rows) h).toArray := by
  apply Array.toList_inj.mp
  rw [flatten3_toList, List.toList_toArray, groupRows_flat]
  rfl

private theorem ext3RowTransport (sep : DomainSep) (G : ByteOracleFn) (ds : List Dimensions) :
    Cryptix.CertiFRI.Exec.Stark.RowTransport flatten3 (ext3HasherOf sep G) (baseHasherOf sep G)
      ds (flatDims ds) where
  groupDigest rows h := by
    exact CompressWrapCoreSpecG.groupDigest_flatOf sep G ds rows h
  hasHeight h := hasHeight_flat ds h
  compress := rfl

private theorem runQueries_nodeParentM_ext3 (sep : DomainSep) (G : ByteOracleFn)
    (ds : List Dimensions) (h : Nat) (node : Pruned.Node GoldilocksExt3 Digest) (sib : Digest)
    (belowSib : List (Nat × List Digest)) :
    (runQueries (merkleAns sep flatten3 G)
      (Cryptix.CertiFRI.Exec.Stark.nodeParentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds h node sib
        belowSib)).map (merkleQuery sep flatten3) =
    (runQueries (merkleAns sep id G)
      (Cryptix.CertiFRI.Exec.Stark.nodeParentM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) (flatDims ds) h
        (mapPNodeFlat node) sib belowSib)).map (merkleQuery sep id) := by
  unfold Cryptix.CertiFRI.Exec.Stark.nodeParentM
  simp only [runQueries_bind, runQueries_pure, List.append_nil, run_parentM, List.map_append,
    mapPNodeFlat]
  congr 1
  · unfold MerkleRO.parentM
    by_cases hpar : node.index % 2 = 0 <;> simp only [hpar, ↓reduceIte, runQueries_compressM_eq]
  · unfold MerkleRO.injectM
    rw [hasHeight_flat]
    by_cases hh : Merkle.hasHeight ds h = true
    · simp only [hh, ↓reduceIte, runQueries_bind, run_groupDigestM, List.map_append]
      have hgd : Merkle.groupDigest (hasherOf (merkleAns sep id G)) (flatDims ds)
            (flatRows node.rows) h =
          Merkle.groupDigest (hasherOf (merkleAns sep flatten3 G)) ds node.rows h :=
        (CompressWrapCoreSpecG.groupDigest_flatOf sep G ds node.rows h).symm
      have hp : Merkle.parent (hasherOf (merkleAns sep id G)) node.index node.digest sib =
          Merkle.parent (hasherOf (merkleAns sep flatten3 G)) node.index node.digest sib := rfl
      rw [hp, hgd]
      congr 1
      unfold MerkleRO.groupDigestM
      simp only [runQueries_hashRowsM_eq, id_eq, groupRows_flat_toArray]
    · simp only [Bool.eq_false_iff.mpr hh, Bool.false_eq_true, ↓reduceIte, runQueries_pure,
        List.map_nil]

private theorem run_ascendM_ext3 (sep : DomainSep) (G : ByteOracleFn) (ds : List Dimensions) :
    ∀ (h : Nat) (nodes : List (Pruned.Node GoldilocksExt3 Digest)) (sup : List Digest),
      Pruned.ascend (baseHasherOf sep G) (flatDims ds) h (nodes.map mapPNodeFlat) sup =
        (Pruned.ascend (ext3HasherOf sep G) ds h nodes sup).map
          fun ps => (ps.1.map mapPNodeFlat, ps.2) := by
  intro h nodes
  induction hn : nodes.length using Nat.strong_induction_on generalizing nodes with
  | ind m ih =>
    intro sup
    have hnp : ∀ (n : Pruned.Node GoldilocksExt3 Digest) (s : Digest) (bs : List (Nat × List Digest)),
        (mapPNodeFlat n).parent (baseHasherOf sep G) (flatDims ds) h s bs =
          mapPNodeFlat (n.parent (ext3HasherOf sep G) ds h s bs) := fun n s bs => by
      simp only [Pruned.Node.parent, mapPNodeFlat, Merkle.inject, Merkle.parent, hasHeight_flat,
        CompressWrapCoreSpecG.groupDigest_flatOf]
      rfl
    cases nodes with
    | nil => simp [Pruned.ascend]
    | cons node rest =>
      cases rest with
      | nil =>
        cases sup with
        | nil => simp [Pruned.ascend]
        | cons s ss => simp [Pruned.ascend, hnp]
      | cons next tail =>
        by_cases heq : node.index / 2 = next.index / 2
        · have heqM : (mapPNodeFlat node).index / 2 = (mapPNodeFlat next).index / 2 := heq
          rw [List.map_cons, List.map_cons]
          conv_lhs => unfold Pruned.ascend
          conv_rhs => unfold Pruned.ascend
          simp only [heq, heqM, ↓reduceIte]
          rw [ih tail.length (by simp at hn; omega) tail rfl sup]
          cases Pruned.ascend (ext3HasherOf sep G) ds h tail sup with
          | none => rfl
          | some ps =>
            simp only [Option.map_some, Bind.bind, Option.bind_some, Pure.pure, List.map_cons]
            exact congrArg some (congrArg (·, ps.2) (congrArg (· :: _)
              (hnp node next.digest (Pruned.addSibling node.digest next.below))))
        · have heqM : ¬ (mapPNodeFlat node).index / 2 = (mapPNodeFlat next).index / 2 := heq
          cases sup with
          | nil =>
            rw [List.map_cons, List.map_cons]
            conv_lhs => unfold Pruned.ascend
            conv_rhs => unfold Pruned.ascend
            simp only [heq, heqM, ↓reduceIte, Option.map_none]
          | cons s ss =>
            rw [List.map_cons, List.map_cons]
            conv_lhs => unfold Pruned.ascend
            conv_rhs => unfold Pruned.ascend
            simp only [heq, heqM, ↓reduceIte]
            have hrec := ih (next :: tail).length (by simp at hn ⊢; omega) (next :: tail) rfl ss
            simp only [List.map_cons] at hrec
            change (do
                let ps ← Pruned.ascend (baseHasherOf sep G) (flatDims ds) h
                  (mapPNodeFlat next :: tail.map mapPNodeFlat) ss
                Pure.pure ((mapPNodeFlat node).parent (baseHasherOf sep G) (flatDims ds) h s [] ::
                  ps.1, ps.2)) = _
            rw [hrec]
            cases Pruned.ascend (ext3HasherOf sep G) ds h (next :: tail) ss with
            | none => rfl
            | some ps =>
              simp only [Option.map_some, Bind.bind, Option.bind_some, Pure.pure, List.map_cons,
                hnp]

private theorem runQueries_ascendM_ext3 (sep : DomainSep) (G : ByteOracleFn)
    (ds : List Dimensions) (h : Nat) :
    ∀ (nodes : List (Pruned.Node GoldilocksExt3 Digest)) (sup : List Digest),
      (runQueries (merkleAns sep flatten3 G)
        (Cryptix.CertiFRI.Exec.Stark.ascendM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds h nodes sup)).map
        (merkleQuery sep flatten3) =
      (runQueries (merkleAns sep id G)
        (Cryptix.CertiFRI.Exec.Stark.ascendM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) (flatDims ds) h
          (nodes.map mapPNodeFlat) sup)).map (merkleQuery sep id) := by
  intro nodes
  induction hn : nodes.length using Nat.strong_induction_on generalizing nodes with
  | ind m ih =>
    intro sup
    cases nodes with
    | nil => simp [Cryptix.CertiFRI.Exec.Stark.ascendM]
    | cons node rest =>
      cases rest with
      | nil =>
        cases sup with
        | nil => simp [Cryptix.CertiFRI.Exec.Stark.ascendM]
        | cons s ss =>
          simp only [List.map_cons, List.map_nil, Cryptix.CertiFRI.Exec.Stark.ascendM, runQueries_bind,
            runQueries_pure, List.append_nil]
          exact runQueries_nodeParentM_ext3 sep G ds h node s []
      | cons next tail =>
        by_cases heq : node.index / 2 = next.index / 2
        · have heqM : (mapPNodeFlat node).index / 2 = (mapPNodeFlat next).index / 2 := heq
          rw [List.map_cons, List.map_cons]
          conv_lhs => unfold Cryptix.CertiFRI.Exec.Stark.ascendM
          conv_rhs => unfold Cryptix.CertiFRI.Exec.Stark.ascendM
          simp only [heq, heqM, ↓reduceIte, runQueries_bind,
            Cryptix.CertiFRI.Exec.Stark.run_ascendM, List.map_append]
          have hrec := ih tail.length (by simp at hn; omega) tail rfl sup
          have hrun := run_ascendM_ext3 sep G ds h tail sup
          rw [show hasherOf (merkleAns sep flatten3 G) = ext3HasherOf sep G from rfl,
            show hasherOf (merkleAns sep id G) = baseHasherOf sep G from rfl, hrun, hrec]
          congr 1
          cases Pruned.ascend (ext3HasherOf sep G) ds h tail sup with
          | none => rfl
          | some ps =>
            simp only [Option.map_some, runQueries_bind, runQueries_pure, List.append_nil]
            exact runQueries_nodeParentM_ext3 sep G ds h node next.digest _
        · have heqM : ¬ (mapPNodeFlat node).index / 2 = (mapPNodeFlat next).index / 2 := heq
          cases sup with
          | nil =>
            rw [List.map_cons, List.map_cons]
            conv_lhs => unfold Cryptix.CertiFRI.Exec.Stark.ascendM
            conv_rhs => unfold Cryptix.CertiFRI.Exec.Stark.ascendM
            simp only [heq, heqM, ↓reduceIte]
            rfl
          | cons s ss =>
            rw [List.map_cons, List.map_cons]
            conv_lhs => unfold Cryptix.CertiFRI.Exec.Stark.ascendM
            conv_rhs => unfold Cryptix.CertiFRI.Exec.Stark.ascendM
            simp only [heq, heqM, ↓reduceIte, runQueries_bind,
              Cryptix.CertiFRI.Exec.Stark.run_ascendM, List.map_append]
            have hrec := ih (next :: tail).length (by simp at hn ⊢; omega) (next :: tail) rfl ss
            have hrun := run_ascendM_ext3 sep G ds h (next :: tail) ss
            simp only [List.map_cons] at hrec hrun
            rw [show hasherOf (merkleAns sep flatten3 G) = ext3HasherOf sep G from rfl,
              show hasherOf (merkleAns sep id G) = baseHasherOf sep G from rfl, hrun, hrec]
            congr 1
            cases Pruned.ascend (ext3HasherOf sep G) ds h (next :: tail) ss with
            | none => rfl
            | some ps =>
              simp only [Option.map_some, runQueries_bind, runQueries_pure, List.append_nil]
              exact runQueries_nodeParentM_ext3 sep G ds h node s []

private theorem runQueries_walkM_ext3 (sep : DomainSep) (G : ByteOracleFn) (ds : List Dimensions) :
    ∀ (h : Nat) (nodes : List (Pruned.Node GoldilocksExt3 Digest)) (sup : List Digest),
      (runQueries (merkleAns sep flatten3 G)
        (Cryptix.CertiFRI.Exec.Stark.walkM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds h nodes sup)).map
        (merkleQuery sep flatten3) =
      (runQueries (merkleAns sep id G)
        (Cryptix.CertiFRI.Exec.Stark.walkM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) (flatDims ds) h
          (nodes.map mapPNodeFlat) sup)).map (merkleQuery sep id)
  | 0, _, _ => rfl
  | h + 1, nodes, sup => by
    unfold Cryptix.CertiFRI.Exec.Stark.walkM
    simp only [runQueries_bind, Cryptix.CertiFRI.Exec.Stark.run_ascendM, List.map_append,
      runQueries_ascendM_ext3 sep G ds h nodes sup]
    rw [show hasherOf (merkleAns sep flatten3 G) = ext3HasherOf sep G from rfl,
      show hasherOf (merkleAns sep id G) = baseHasherOf sep G from rfl,
      run_ascendM_ext3 sep G ds h nodes sup]
    congr 1
    cases Pruned.ascend (ext3HasherOf sep G) ds h nodes sup with
    | none => rfl
    | some ps =>
      simp only [Option.map_some, List.length_map]
      split
      · exact runQueries_walkM_ext3 sep G ds h ps.1 ps.2
      · rfl

private theorem runQueries_climbM_ext3 (sep : DomainSep) (G : ByteOracleFn) (ds : List Dimensions)
    (rows : List (Array GoldilocksExt3)) :
    ∀ (path : List Digest) (h idx : Nat) (d : Digest),
      (runQueries (merkleAns sep flatten3 G)
        (MerkleRO.climbM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) ds rows h idx d path)).map
        (merkleQuery sep flatten3) =
      (runQueries (merkleAns sep id G)
        (MerkleRO.climbM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) (flatDims ds) (flatRows rows)
          h idx d path)).map (merkleQuery sep id)
  | [], _, _, _ => rfl
  | sib :: path, h, idx, d => by
    unfold MerkleRO.climbM
    simp only [runQueries_bind, run_parentM, run_injectM, List.map_append]
    have hp : Merkle.parent (hasherOf (merkleAns sep id G)) idx d sib =
        Merkle.parent (hasherOf (merkleAns sep flatten3 G)) idx d sib := rfl
    have hi : Merkle.inject (hasherOf (merkleAns sep id G)) (flatDims ds) (flatRows rows) (h - 1)
          (Merkle.parent (hasherOf (merkleAns sep flatten3 G)) idx d sib) =
        Merkle.inject (hasherOf (merkleAns sep flatten3 G)) ds rows (h - 1)
          (Merkle.parent (hasherOf (merkleAns sep flatten3 G)) idx d sib) := by
      rw [show hasherOf (merkleAns sep id G) = baseHasherOf sep G from rfl,
        show hasherOf (merkleAns sep flatten3 G) = ext3HasherOf sep G from rfl]
      simp only [Merkle.inject, hasHeight_flat]
      split
      · rw [CompressWrapCoreSpecG.groupDigest_flatOf]; rfl
      · rfl
    rw [hp, hi, runQueries_climbM_ext3 sep G ds rows path (h - 1) (idx / 2),
      ← List.append_assoc, ← List.append_assoc]
    refine congrArg (· ++ _) (congrArg₂ (· ++ ·) ?_ ?_)
    · unfold MerkleRO.parentM
      by_cases hpar : idx % 2 = 0 <;> simp only [hpar, ↓reduceIte, runQueries_compressM_eq]
    · unfold MerkleRO.injectM
      rw [hasHeight_flat]
      by_cases hh : Merkle.hasHeight ds (h - 1) = true
      · simp only [hh, ↓reduceIte, runQueries_bind, run_groupDigestM, List.map_append]
        have hgd : Merkle.groupDigest (hasherOf (merkleAns sep id G)) (flatDims ds) (flatRows rows)
              (h - 1) =
            Merkle.groupDigest (hasherOf (merkleAns sep flatten3 G)) ds rows (h - 1) :=
          (CompressWrapCoreSpecG.groupDigest_flatOf sep G ds rows (h - 1)).symm
        rw [hgd]
        congr 1
        unfold MerkleRO.groupDigestM
        simp only [runQueries_hashRowsM_eq, id_eq, groupRows_flat_toArray]
      · simp only [Bool.eq_false_iff.mpr hh, Bool.false_eq_true, ↓reduceIte, runQueries_pure,
          List.map_nil]

private theorem runQueries_allM_ext3 (sep : DomainSep) (G : ByteOracleFn) (root : Digest)
    (dims : Array Dimensions) (idxs : Array Nat)
    (opened : Array (Array (Array GoldilocksExt3))) (paths : Array (List Digest)) :
    ∀ ts : List Nat,
      (runQueries (merkleAns sep flatten3 G)
        (MerkleRO.allM (ts.map (verifyQueryM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1})
          root dims idxs opened paths)))).map (merkleQuery sep flatten3) =
      (runQueries (merkleAns sep id G)
        (MerkleRO.allM (ts.map (verifyQueryM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1})
          root (flatDims dims.toList).toArray idxs
          (opened.map fun r => (flatRows r.toList).toArray) paths)))).map
        (merkleQuery sep id)
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, MerkleRO.allM, runQueries_bind, List.map_append]
    have hq : (runQueries (merkleAns sep flatten3 G)
          (verifyQueryM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) root dims idxs opened paths t)).map
          (merkleQuery sep flatten3) =
        (runQueries (merkleAns sep id G)
          (verifyQueryM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) root (flatDims dims.toList).toArray
            idxs (opened.map fun r => (flatRows r.toList).toArray) paths t)).map
          (merkleQuery sep id) ∧
        (verifyQueryM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) root dims idxs opened paths t).run
          (merkleAns sep flatten3 G) =
        (verifyQueryM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) root (flatDims dims.toList).toArray
          idxs (opened.map fun r => (flatRows r.toList).toArray) paths t).run
          (merkleAns sep id G) := by
      unfold verifyQueryM
      rw [Array.getElem?_map]
      cases idxs[t]? with
      | none => exact ⟨rfl, rfl⟩
      | some idx =>
        cases opened[t]? with
        | none => exact ⟨rfl, rfl⟩
        | some r =>
          cases paths[t]? with
          | none => exact ⟨rfl, rfl⟩
          | some p =>
            dsimp only [Option.map_some]
            have hrun : (verifyOpeningM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1})
                root dims idx r p).run (merkleAns sep flatten3 G) =
              (verifyOpeningM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1})
                root (flatDims dims.toList).toArray idx (flatRows r.toList).toArray p).run
                (merkleAns sep id G) := by
              rw [run_verifyOpeningM, run_verifyOpeningM]
              exact CompressWrapCoreSpecG.verifyOpening_flatOf sep G root dims idx r p
            refine ⟨?_, hrun⟩
            unfold verifyOpeningM
            have hs : (flatDims dims.toList).toArray.size = dims.size := by simp [flatDims]
            simp only [hs, maxLogHeight_flat, widthsMatch_flat]
            by_cases hcond : ((dims.size != 0 && Merkle.widthsMatch dims.toList r.toList &&
                p.length == Merkle.maxLogHeight dims.toList &&
                decide (idx < 2 ^ Merkle.maxLogHeight dims.toList)) = true)
            · simp only [hcond, ↓reduceIte, runQueries_bind, runQueries_pure, List.append_nil,
                run_groupDigestM, List.map_append]
              rw [show Merkle.groupDigest (hasherOf (merkleAns sep id G)) (flatDims dims.toList)
                    (flatRows r.toList) (Merkle.maxLogHeight dims.toList) =
                  Merkle.groupDigest (hasherOf (merkleAns sep flatten3 G)) dims.toList r.toList
                    (Merkle.maxLogHeight dims.toList) from
                  (CompressWrapCoreSpecG.groupDigest_flatOf sep G dims.toList r.toList _).symm,
                runQueries_climbM_ext3 sep G dims.toList r.toList]
              congr 1
              unfold MerkleRO.groupDigestM
              simp only [runQueries_hashRowsM_eq, id_eq, groupRows_flat_toArray]
            · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
                runQueries_pure, List.map_nil]
    rw [hq.1, hq.2]
    congr 1
    cases (verifyQueryM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1}) root
        (flatDims dims.toList).toArray idxs (opened.map fun r => (flatRows r.toList).toArray)
        paths t).run (merkleAns sep id G)
    · rfl
    · exact runQueries_allM_ext3 sep G root dims idxs opened paths ts

/-- `prunedVerifyM sep flatten3` issues the exact same byte-oracle queries as
`prunedVerifyM sep id` on `flatDims` and `flatRows`. -/
theorem runQueries_prunedVerifyM_ext3 (sep : DomainSep) (G : ByteOracleFn) (root : Digest)
    (dims : Array Dimensions) (idxs : Array Nat)
    (opened : Array (Array (Array GoldilocksExt3))) (pp : PrunedPaths Digest) :
    runQueries G (prunedVerifyM sep flatten3 root dims idxs opened pp) =
      runQueries G (prunedVerifyM sep id root (flatDims dims.toList).toArray idxs
        (opened.map fun r => (flatRows r.toList).toArray) pp) := by
  have hopened : (opened.map fun r => (flatRows r.toList).toArray) =
      opened.map fun r => r.map flatten3 := by
    apply Array.toList_inj.mp
    simp only [Array.toList_map]
    refine List.map_congr_left fun r _ => ?_
    apply Array.toList_inj.mp
    simp [flatRows]
  have hht := ext3RowTransport sep G dims.toList
  rw [show flatDims dims.toList = (flatDims dims.toList).toArray.toList from rfl] at hht
  have hrp : restorePaths (ext3HasherOf sep G) dims idxs opened pp =
      restorePaths (baseHasherOf sep G) (flatDims dims.toList).toArray idxs
        (opened.map fun r => (flatRows r.toList).toArray) pp := by
    rw [hopened]
    exact Cryptix.CertiFRI.Exec.Stark.restorePaths_transport hht
      (by simp [Array.isEmpty, flatDims]) (by simp [maxLogHeight_flat]) idxs opened pp
  unfold prunedVerifyM
  rw [runQueries_bind, runQueries_bind, run_mapQueries, run_mapQueries,
    Cryptix.CertiFRI.Exec.Stark.run_restorePathsM, Cryptix.CertiFRI.Exec.Stark.run_restorePathsM,
    show hasherOf (merkleAns sep flatten3 G) = ext3HasherOf sep G from rfl,
    show hasherOf (merkleAns sep id G) = baseHasherOf sep G from rfl, hrp]
  congr 1
  · rw [runQueries_mapQueries, runQueries_mapQueries]
    unfold Cryptix.CertiFRI.Exec.Stark.restorePathsM
    have hfe : (flatDims dims.toList).toArray.isEmpty = dims.isEmpty := by
      simp [Array.isEmpty, flatDims]
    simp only [hfe, Array.size_map, maxLogHeight_flat]
    by_cases hcond : (dims.isEmpty || opened.size != idxs.size) = true
    · simp only [hcond, ↓reduceIte, runQueries_pure, List.map_nil]
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
      have hzip : idxs.toList.zip
          ((opened.map fun r => (flatRows r.toList).toArray).toList.map (·.toList)) =
          (idxs.toList.zip (opened.toList.map (·.toList))).map
            fun p => (p.1, p.2.map flatten3) := by
        rw [Array.toList_map, List.map_map]
        generalize opened.toList = rs
        generalize idxs.toList = is
        induction is generalizing rs with
        | nil => simp
        | cons i is ih =>
          cases rs with
          | nil => simp
          | cons r rs =>
            rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.zip_cons_cons,
              List.map_cons, ih]
            rfl
      have hmap : ∀ (xs : List (Nat × List (Array GoldilocksExt3))) (top : Nat),
          (runQueries (merkleAns sep flatten3 G)
            (Cryptix.CertiFRI.Exec.Stark.mapM_oc (fun p =>
              (MerkleRO.groupDigestM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1})
                dims.toList p.2 top).bind fun d =>
                .pure ({ index := p.1, rows := p.2, digest := d, below := [(p.1, [])] } :
                  Pruned.Node GoldilocksExt3 Digest)) xs)).map
            (merkleQuery sep flatten3) =
          (runQueries (merkleAns sep id G)
            (Cryptix.CertiFRI.Exec.Stark.mapM_oc (fun p =>
              (MerkleRO.groupDigestM (Msg := PUnit.{1}) (Chal := fun _ => PUnit.{1})
                (flatDims dims.toList) p.2 top).bind fun d =>
                .pure ({ index := p.1, rows := p.2, digest := d, below := [(p.1, [])] } :
                  PNode))
              (xs.map fun p => (p.1, p.2.map flatten3)))).map (merkleQuery sep id) := by
        intro xs top
        induction xs with
        | nil => rfl
        | cons a as ih =>
          simp only [List.map_cons, Cryptix.CertiFRI.Exec.Stark.mapM_oc, runQueries_bind, runQueries_pure,
            List.append_nil, List.map_append]
          rw [ih]
          congr 1
          unfold MerkleRO.groupDigestM
          rw [runQueries_hashRowsM_eq, runQueries_hashRowsM_eq, id_eq, groupRows_flat_toArray]
          rfl
      have huniq : ((idxs.toList.zip (opened.toList.map (·.toList))).map
            (fun p => (p.1, p.2.map flatten3)) |>.mergeSort (fun a b => decide (a.1 ≤ b.1))).eraseRepsBy
            (fun a b => a.1 == b.1) =
          (((idxs.toList.zip (opened.toList.map (·.toList))).mergeSort
            (fun a b => decide (a.1 ≤ b.1))).eraseRepsBy (fun a b => a.1 == b.1)).map
            fun p => (p.1, p.2.map flatten3) := by
        rw [← List.map_mergeSort (f := fun p : Nat × List (Array GoldilocksExt3) =>
              (p.1, p.2.map flatten3)) (fun _ _ _ _ => rfl),
          eraseRepsBy_map_aux _ _ _ (fun _ _ => rfl)]
      have hlvs : Pruned.leaves (baseHasherOf sep G) (flatDims dims.toList)
            (Merkle.maxLogHeight dims.toList)
            (idxs.toList.zip ((opened.map fun r => (flatRows r.toList).toArray).toList.map
              (·.toList))) =
          (Pruned.leaves (ext3HasherOf sep G) dims.toList (Merkle.maxLogHeight dims.toList)
            (idxs.toList.zip (opened.toList.map (·.toList)))).map mapPNodeFlat := by
        unfold Pruned.leaves
        dsimp only
        rw [hzip, huniq, List.map_map, List.map_map]
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_def, mapPNodeFlat, flatRows,
          CompressWrapCoreSpecG.groupDigest_flatOf]
      simp only [runQueries_bind, Cryptix.CertiFRI.Exec.Stark.run_leavesM, List.map_append]
      rw [show hasherOf (merkleAns sep flatten3 G) = ext3HasherOf sep G from rfl,
        show hasherOf (merkleAns sep id G) = baseHasherOf sep G from rfl, hlvs, List.length_map]
      congr 1
      · unfold Cryptix.CertiFRI.Exec.Stark.leavesM
        dsimp only
        rw [hzip, huniq]
        exact hmap _ _
      · by_cases hlen : (Pruned.leaves (ext3HasherOf sep G) dims.toList
            (Merkle.maxLogHeight dims.toList)
            (idxs.toList.zip (opened.toList.map (·.toList)))).length ≤ idxs.size
        · simp only [hlen, ↓reduceIte, runQueries_bind, Cryptix.CertiFRI.Exec.Stark.run_walkM,
            List.map_append, runQueries_walkM_ext3]
          congr 1
          cases Pruned.walk (hasherOf (merkleAns sep flatten3 G)) dims.toList
              (Merkle.maxLogHeight dims.toList) _ pp.siblingHashes.toList with
          | none =>
            cases Pruned.walk (hasherOf (merkleAns sep id G)) (flatDims dims.toList)
                (Merkle.maxLogHeight dims.toList) _ pp.siblingHashes.toList with
            | none => rfl
            | some ps => rcases ps with ⟨_, _ | _⟩ <;> rfl
          | some ps =>
            rcases ps with ⟨_, _ | _⟩ <;>
            cases Pruned.walk (hasherOf (merkleAns sep id G)) (flatDims dims.toList)
                (Merkle.maxLogHeight dims.toList) _ pp.siblingHashes.toList with
            | none => rfl
            | some ps' => rcases ps' with ⟨_, _ | _⟩ <;> rfl
        · simp only [hlen, ↓reduceIte, runQueries_pure, List.map_nil]
  · cases restorePaths (baseHasherOf sep G) (flatDims dims.toList).toArray idxs
        (opened.map fun r => (flatRows r.toList).toArray) pp with
    | none => rfl
    | some paths =>
      dsimp only
      rw [runQueries_mapQueries, runQueries_mapQueries]
      unfold verifyOpeningsM
      simp only [Array.size_map]
      by_cases hsz : (opened.size == idxs.size && paths.size == idxs.size) = true
      · simp only [hsz, ↓reduceIte]
        exact runQueries_allM_ext3 sep G root dims idxs opened paths (List.range idxs.size)
      · simp only [Bool.eq_false_iff.mpr hsz, Bool.false_eq_true, ↓reduceIte, runQueries_pure,
          List.map_nil]

/-- **Cubic-extension MMCS query coverage:** whenever `mmcsVerifyMultiG` accepts the flattened rows,
its logging trace `mmcsVerifyMultiGWithLog` covers every `leafInput` and `nodeInput` query executed
by `FixedCheckM.prunedVerifyM .v6Batch flatten3`. -/
theorem mmcsVerifyMultiGWithLog_covers_prunedMmcs_ext3 (G : ByteOracleFn) {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {indices : BitListList} {proof : DigestBytesList}
    {logMax : Nat} {root : Digest} {dims : Array Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array GoldilocksExt3))} {pp : PrunedPaths Digest}
    (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = logMax)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices) idxs.toList)
    (hrows : LRel RowsRel (u64List3ToList rows)
      (opened.map fun r => (flatRows r.toList).toArray).toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 24 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices logMax indices) (hpp : PathsRel proof pp)
    (hok : mmcsVerifyMultiG G cap rows lhs indices proof logMax = 1) :
    runQueries G (prunedVerifyM .v6Batch flatten3 root dims idxs opened pp) ⊆
      (mmcsVerifyMultiGWithLog G cap rows lhs indices proof logMax).2.map Prod.fst := by
  rw [runQueries_prunedVerifyM_ext3]
  have hlF : HeightsRel lhs (flatDims dims.toList).toArray.toList := by
    simp only [HeightsRel, flatDims, List.map_map]; exact hl
  have hneF : (flatDims dims.toList).toArray.size ≠ 0 := by simpa [flatDims] using hne
  have htopF : Merkle.maxLogHeight (flatDims dims.toList).toArray.toList = logMax := by
    rw [List.toList_toArray, maxLogHeight_flat, htop]
  have hwidthsF : ∀ r ∈ (opened.map fun r => (flatRows r.toList).toArray).toList,
      Merkle.widthsMatch (flatDims dims.toList).toArray.toList r.toList = true := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hr)
    simpa [widthsMatch_flat] using hwidths r0 hr0
  have hboundF : ∀ r ∈ (opened.map fun r => (flatRows r.toList).toArray).toList,
      8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64 := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hr)
    have hsum : ((flatRows r0.toList).map Array.size).sum =
        3 * (r0.toList.map Array.size).sum := by
      simp only [flatRows, List.map_map, Function.comp_def, flatten3_size, List.sum_map_mul_left]
    simp only [hsum]
    have := hbound r0 hr0; omega
  exact mmcsVerifyMultiGWithLog_covers_prunedMmcs G hlF hneF htopF hidx hrows hwidthsF
    hboundF hvIdx hpp hok

/-- Single-batch base-field query coverage for shifted query indices (matching `inputChecksM`). -/
theorem batch_prunedMmcs_covers (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {Ind : BitListList} {mproof : DigestBytesList} {L : Nat} {root : Digest}
    {dims : Array Dimensions} {chIdx : Array Nat} {nq k : Nat}
    {opened : Array (Array (Array Goldilocks))} {pp : PrunedPaths Digest}
    (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = L)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices L Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMultiG G cap rows lhs Ind mproof L = 1) :
    runQueries G (prunedVerifyM .v6Batch id root dims
        (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) opened pp) ⊆
      (mmcsVerifyMultiGWithLog G cap rows lhs Ind mproof L).2.map Prod.fst := by
  refine mmcsVerifyMultiGWithLog_covers_prunedMmcs G hl hne htop ?_ hrows hwidths hbound
    hvIdx hpp hok
  have heq : (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k).toList =
      chIdx.toList.map (· >>> k) := by
    subst hnq
    apply List.ext_getElem
    · simp
    · intro t _ _; simp
  rw [heq]
  exact LRel.map_right (· >>> k) (fun _ _ h => h) hI

/-- Single-round cubic-extension query coverage for shifted query indices (matching `commitChecksM`
and `commitChecksMultiM`). -/
theorem commitRound_prunedMmcs_covers (G : ByteOracleFn) {cap : DigestBytesList} {rr : U64List3}
    {lh w : Nat} {Ind : BitListList} {mproof : DigestBytesList} {root : Digest} {chIdx : Array Nat}
    {nq k : Nat} {rows : Array (Array (Array GoldilocksExt3))} {pp : PrunedPaths Digest}
    (hwB : 24 * w ≤ 1024 * 2 ^ 64)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rr)
      (rows.map fun r => (flatRows r.toList).toArray).toList)
    (hwid : ∀ r ∈ rows.toList, Merkle.widthsMatch [⟨w, lh⟩] r.toList = true)
    (hvIdx : ValidQueryIndices lh Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMultiG G cap rr (.cons lh .nil) Ind mproof lh = 1) :
    runQueries G (prunedVerifyM .v6Batch flatten3 root #[⟨w, lh⟩]
        (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) rows pp) ⊆
      (mmcsVerifyMultiGWithLog G cap rr (.cons lh .nil) Ind mproof lh).2.map Prod.fst := by
  refine mmcsVerifyMultiGWithLog_covers_prunedMmcs_ext3 G (by simp [HeightsRel, natListToList])
    (by simp) (by simp [Merkle.maxLogHeight]) ?_ hrows hwid ?_ hvIdx hpp hok
  · have heq : (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k).toList =
        chIdx.toList.map (· >>> k) := by
      subst hnq; apply List.ext_getElem <;> simp
    rw [heq]; exact LRel.map_right (· >>> k) (fun _ _ h => h) hI
  · intro r hr
    have hw := hwid r hr
    rcases hrl : r.toList with _ | ⟨row, _ | ⟨_, _⟩⟩ <;> rw [hrl] at hw
    · simp [Merkle.widthsMatch] at hw
    · simp [Merkle.widthsMatch] at hw ⊢; omega
    · simp [Merkle.widthsMatch] at hw

private theorem lrel_rowsRel_round_multi_aux {i nq : Nat}
    {rowsC : Array (List (Array GoldilocksExt3))} (hrc : rowsC.size = nq) {L : List U64ListList}
    (h : LRel (fun q cr => q = .cons (flatRowMulti (cr.getD i #[])) .nil) L rowsC.toList) :
    LRel RowsRel L (((Array.ofFn (n := nq) fun t =>
        #[(rowsC.getD t.val []).getD i #[]]).map
        fun r => (flatRows r.toList).toArray).toList) := by
  have heq : ((Array.ofFn (n := nq) fun t =>
        #[(rowsC.getD t.val []).getD i #[]]).map
        fun r => (flatRows r.toList).toArray).toList =
      rowsC.toList.map fun cr => #[flatten3 (cr.getD i #[])] := by
    subst hrc
    apply List.ext_getElem <;> simp [flatRows, Array.getD_eq_getD_getElem?]
  rw [heq]
  exact LRel.map_right _ (fun _ _ hq => by rw [hq]; exact rowsRel_flatRowMulti _) h

private theorem widths_round_multi_aux {lh nq i w : Nat}
    {rowsC : Array (List (Array GoldilocksExt3))}
    (hw : ∀ t, t < nq → ((rowsC.getD t []).getD i #[]).size = w) :
    ∀ r ∈ (Array.ofFn (n := nq) fun t => #[(rowsC.getD t.val []).getD i #[]]).toList,
      Merkle.widthsMatch [⟨w, lh⟩] r.toList = true := by
  intro r hr
  simp only [Array.toList_ofFn, List.mem_ofFn] at hr
  obtain ⟨t, rfl⟩ := hr
  simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq, and_true]
  exact hw t.val t.isLt

private theorem verifyCommitMultiGWithLog_rounds_binary (G : ByteOracleFn) {proof : PcsProof}
    {n nq mla : Nat} {chIdx : Array Nat} (hnq : chIdx.size = nq)
    {rowsC : Array (List (GoldilocksExt3 × GoldilocksExt3))} (hrc : rowsC.size = nq) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (i : Nat),
      LRel StepRel (commitStepListToList steps) (proof.commitPhaseOpenings.toList.drop i) →
      LRel CapRel (merkleCapListToList comms) (proof.commitPhaseCommits.toList.drop i) →
      (∀ st ∈ commitStepListToList steps, st.logArity = 1) →
      LRel (fun bits idx => bitsToNum bits = idx >>> i) (bitListListToList indices) chIdx.toList →
      ValidQueryIndices (n - i) indices →
      LRel (RowsFrom i) (u64List3ToList allRows) rowsC.toList →
      verifyCommitMultiG G steps comms allRows indices (n - i) mla = 1 →
      ∀ k, k < commitStepListLen steps →
        ∃ root opening, proof.commitPhaseCommits[i + k]? = some root ∧
          proof.commitPhaseOpenings[i + k]? = some opening ∧
          runQueries G (prunedVerifyM .v6Batch flatten3 root #[⟨2, n - (i + k) - 1⟩]
              (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> (i + k + 1))
              (Array.ofFn (n := nq) fun t =>
                #[#[((rowsC.getD t.val []).getD (i + k) (0, 0)).1,
                  ((rowsC.getD t.val []).getD (i + k) (0, 0)).2]])
              opening.openingProof) ⊆
            (verifyCommitMultiGWithLog G steps comms allRows indices (n - i) mla).2.map Prod.fst
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hk => by simp [commitStepListLen] at hk
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [verifyCommitMultiG] at h
  | .cons st srest, .cons c crest, allRows, indices, i, hst, hcap, hbin, hidx, hval, hrows, h,
      k, hk => by
    generalize hdo : proof.commitPhaseOpenings.toList.drop i = dos at hst
    generalize hdc : proof.commitPhaseCommits.toList.drop i = dcs at hcap
    cases dos with
    | nil => exact hst.elim
    | cons o os =>
    cases dcs with
    | nil => exact hcap.elim
    | cons root roots =>
    obtain ⟨hso, hst⟩ := hst
    obtain ⟨-, hcap⟩ := hcap
    have hla : st.logArity = 1 := hbin st (by simp [commitStepListToList])
    unfold verifyCommitMultiG at h
    unfold verifyCommitMultiGWithLog
    dsimp only at h ⊢
    by_cases h1 : (st.logArity == 0 || decide (st.logArity > mla) ||
        decide (n - i < st.logArity)) = true
    · simp [h1] at h
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h2 : (extGlListListLen st.siblingValues != bitListListLen indices) = true
    · simp [h2] at h
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h3 : ((peelRoundRows allRows).ok == 0) = true
    · simp [h3] at h
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h4 : (mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows
        (.cons (n - i - st.logArity) .nil) (dropIndexBits indices st.logArity) st.openingProof
        (n - i - st.logArity) == 0) = true
    · simp [h4] at h
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [map_fst_logBind, (mmcsVerifyMultiGWithLog_tracks _ _ _ _ _ _).val_eq G]
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    rw [hla] at h4 h ⊢
    obtain ⟨hround, hrem⟩ := peelRoundRows_rel i allRows rowsC.toList hrows (by simpa using h3)
    have hmm : mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows (.cons (n - i - 1) .nil)
        (dropIndexBits indices 1) st.openingProof (n - i - 1) = 1 :=
      (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left (by simpa using h4)
    have hidx' := lrel_dropIndexBits_shift 1 i indices chIdx.toList hval hidx
    have hval' := dropIndexBits_valid 1 indices hval
    cases k with
    | zero =>
      refine ⟨root, o, array_getElem?_of_drop _ i root roots hdc,
        array_getElem?_of_drop _ i o os hdo, ?_⟩
      simp only [Nat.add_zero]
      exact List.Subset.trans (commitRound_prunedMmcs_covers G (root := root) (by decide) hidx' hnq
        (lrel_rowsRel_round hrc hround) widths_round hval' hso.2.2 hmm)
        (List.subset_append_left _ _)
    | succ k =>
      have ih := verifyCommitMultiGWithLog_rounds_binary G hnq hrc srest crest
        (peelRoundRows allRows).remRows (dropIndexBits indices 1) (i + 1)
        (by rw [drop_succ_of _ i o os hdo]; exact hst)
        (by rw [drop_succ_of _ i root roots hdc]; exact hcap)
        (fun st' h' => hbin st' (by simp [commitStepListToList, h'])) hidx'
        (by rw [show n - (i + 1) = n - i - 1 by omega]; exact hval') hrem
        (by rw [show n - (i + 1) = n - i - 1 by omega]; exact h) k
        (by simp [commitStepListLen] at hk; omega)
      rw [show i + (k + 1) = i + 1 + k by omega]
      obtain ⟨r', o', hr', ho', hcov⟩ := ih
      refine ⟨r', o', hr', ho', List.Subset.trans hcov ?_⟩
      rw [show n - (i + 1) = n - i - 1 by omega]
      exact List.subset_append_right _ _

/-- **Binary FRI commit-phase query coverage:** `verifyCommitMultiGWithLog` covers every query of
`FixedCheckM.commitChecksM .v6Batch` across all binary folding rounds. -/
theorem verifyCommitMultiGWithLog_covers_commitChecksM (G : ByteOracleFn) {proof : PcsProof}
    {n nq rounds mla : Nat} {chIdx : Array Nat}
    {rowsC : Array (List (GoldilocksExt3 × GoldilocksExt3))}
    {steps : CommitPhaseMultiStepList} {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList}
    (hnq : chIdx.size = nq) (hrc : rowsC.size = nq) (hR : rounds = commitStepListLen steps)
    (hst : LRel StepRel (commitStepListToList steps) proof.commitPhaseOpenings.toList)
    (hcap : LRel CapRel (merkleCapListToList comms) proof.commitPhaseCommits.toList)
    (hbin : ∀ st ∈ commitStepListToList steps, st.logArity = 1)
    (hidx : LRel (fun bits idx => bitsToNum bits = idx) (bitListListToList indices) chIdx.toList)
    (hval : ValidQueryIndices n indices)
    (hrows : LRel (RowsFrom 0) (u64List3ToList allRows) rowsC.toList)
    (hok : verifyCommitMultiG G steps comms allRows indices n mla = 1) :
    runQueries G (commitChecksM .v6Batch nq n rounds proof.commitPhaseCommits
        proof.commitPhaseOpenings chIdx rowsC) ⊆
      (verifyCommitMultiGWithLog G steps comms allRows indices n mla).2.map Prod.fst := by
  have hrounds := verifyCommitMultiGWithLog_rounds_binary G (proof := proof) (n := n) (nq := nq)
    (mla := mla) hnq hrc steps comms allRows indices 0
    (by rw [List.drop_zero]; exact hst) (by rw [List.drop_zero]; exact hcap) hbin
    (by simpa using hidx) (by simpa using hval) hrows (by simpa using hok)
  unfold commitChecksM
  refine runQueries_allM_map_subset G (List.range rounds) _ fun i hi => ?_
  rw [List.mem_range, hR] at hi
  obtain ⟨root, op, h1, h2, h3⟩ := hrounds i hi
  simp only [Nat.zero_add, Nat.sub_zero] at h1 h2 h3
  rw [h1, h2]
  exact h3

private theorem verifyCommitMultiGWithLog_rounds_multi (G : ByteOracleFn) {proof : PcsProof}
    {n nq mla : Nat} {arities : List Nat} {chIdx : Array Nat} (hn : n ≤ 32) (hnq : chIdx.size = nq)
    {rowsC : Array (List (Array GoldilocksExt3))} (hrc : rowsC.size = nq)
    (hwid : ∀ t, t < nq → ∀ j, j < arities.length →
      ((rowsC.getD t []).getD j #[]).size = 2 ^ arities.getD j 1) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (i : Nat),
      LRel StepRel (commitStepListToList steps) (proof.commitPhaseOpenings.toList.drop i) →
      LRel CapRel (merkleCapListToList comms) (proof.commitPhaseCommits.toList.drop i) →
      natListToList (extractStepArities steps) = arities.drop i →
      LRel (fun bits idx => bitsToNum bits = idx >>> cumLogArity arities i)
        (bitListListToList indices) chIdx.toList →
      ValidQueryIndices (n - cumLogArity arities i) indices →
      LRel (RowsFromMulti i) (u64List3ToList allRows) rowsC.toList →
      verifyCommitMultiG G steps comms allRows indices (n - cumLogArity arities i) mla = 1 →
      ∀ k, k < commitStepListLen steps →
        ∃ root opening, proof.commitPhaseCommits[i + k]? = some root ∧
          proof.commitPhaseOpenings[i + k]? = some opening ∧
          runQueries G (prunedVerifyM .v6Batch flatten3 root
              #[⟨2 ^ arities.getD (i + k) 1, n - cumLogArity arities (i + k + 1)⟩]
              (Array.ofFn (n := nq) fun t =>
                chIdx.getD t.val 0 >>> cumLogArity arities (i + k + 1))
              (Array.ofFn (n := nq) fun t => #[(rowsC.getD t.val []).getD (i + k) #[]])
              opening.openingProof) ⊆
            (verifyCommitMultiGWithLog G steps comms allRows indices
              (n - cumLogArity arities i) mla).2.map Prod.fst
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hk => by simp [commitStepListLen] at hk
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [verifyCommitMultiG] at h
  | .cons st srest, .cons c crest, allRows, indices, i, hst, hcap, har, hidx, hval, hrows, h,
      k, hk => by
    generalize hdo : proof.commitPhaseOpenings.toList.drop i = dos at hst
    generalize hdc : proof.commitPhaseCommits.toList.drop i = dcs at hcap
    cases dos with
    | nil => exact hst.elim
    | cons o os =>
    cases dcs with
    | nil => exact hcap.elim
    | cons root roots =>
    obtain ⟨hso, hst⟩ := hst
    obtain ⟨-, hcap⟩ := hcap
    have hdropA : arities.drop i = st.logArity :: natListToList (extractStepArities srest) :=
      har.symm
    have hi : i < arities.length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (by omega)] at hdropA; cases hdropA
    have haGet : arities[i] = st.logArity := by
      rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hdropA; exact hdropA.1
    have haGetD : arities.getD i 1 = st.logArity := by rw [List.getD_eq_getElem _ _ hi, haGet]
    have har' : natListToList (extractStepArities srest) = arities.drop (i + 1) :=
      (drop_succ_of arities i st.logArity _ hdropA).symm
    have hC : cumLogArity arities (i + 1) = cumLogArity arities i + st.logArity := by
      rw [cumLogArity_succ arities hi, haGet]
    have hnxt : n - cumLogArity arities i - st.logArity = n - cumLogArity arities (i + 1) := by
      rw [hC]; omega
    unfold verifyCommitMultiG at h
    unfold verifyCommitMultiGWithLog
    dsimp only at h ⊢
    by_cases h1 : (st.logArity == 0 || decide (st.logArity > mla) ||
        decide (n - cumLogArity arities i < st.logArity)) = true
    · simp [h1] at h
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have haLe : st.logArity ≤ 32 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h1; omega
    by_cases h2 : (extGlListListLen st.siblingValues != bitListListLen indices) = true
    · simp [h2] at h
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h3 : ((peelRoundRows allRows).ok == 0) = true
    · simp [h3] at h
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h4 : (mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows
        (.cons (n - cumLogArity arities i - st.logArity) .nil)
        (dropIndexBits indices st.logArity) st.openingProof
        (n - cumLogArity arities i - st.logArity) == 0) = true
    · simp [h4] at h
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [map_fst_logBind, (mmcsVerifyMultiGWithLog_tracks _ _ _ _ _ _).val_eq G]
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hround, hrem⟩ := peelRoundRows_rel_multi i allRows rowsC.toList hrows (by simpa using h3)
    have hmm : mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows
        (.cons (n - cumLogArity arities (i + 1)) .nil)
        (dropIndexBits indices st.logArity) st.openingProof
        (n - cumLogArity arities (i + 1)) = 1 := by
      rw [← hnxt]
      exact (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left (by simpa using h4)
    have hidx' : LRel (fun bits idx => bitsToNum bits = idx >>> cumLogArity arities (i + 1))
        (bitListListToList (dropIndexBits indices st.logArity)) chIdx.toList := by
      rw [hC]
      exact lrel_dropIndexBits_shift st.logArity (cumLogArity arities i) indices chIdx.toList
        hval hidx
    have hval' : ValidQueryIndices (n - cumLogArity arities (i + 1))
        (dropIndexBits indices st.logArity) := by
      rw [← hnxt]; exact dropIndexBits_valid st.logArity indices hval
    cases k with
    | zero =>
      refine ⟨root, o, array_getElem?_of_drop _ i root roots hdc,
        array_getElem?_of_drop _ i o os hdo, ?_⟩
      simp only [Nat.add_zero]
      have hwB : 24 * 2 ^ arities.getD i 1 ≤ 1024 * 2 ^ 64 := by
        rw [haGetD]
        have hpow : 2 ^ st.logArity ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) haLe
        omega
      have hcov := commitRound_prunedMmcs_covers G (root := root) hwB hidx' hnq
        (lrel_rowsRel_round_multi_aux hrc hround)
        (widths_round_multi_aux fun t ht => hwid t ht i hi) hval' hso.2.2 hmm
      rw [hnxt]
      exact List.Subset.trans hcov (List.subset_append_left _ _)
    | succ k =>
      have ih := verifyCommitMultiGWithLog_rounds_multi G hn hnq hrc hwid srest crest
        (peelRoundRows allRows).remRows (dropIndexBits indices st.logArity) (i + 1)
        (by rw [drop_succ_of _ i o os hdo]; exact hst)
        (by rw [drop_succ_of _ i root roots hdc]; exact hcap) har' hidx' hval' hrem
        (by rw [← hnxt]; exact h) k (by simp [commitStepListLen] at hk; omega)
      rw [show i + (k + 1) = i + 1 + k by omega]
      obtain ⟨r', o', hr', ho', hcov⟩ := ih
      rw [hnxt]
      exact ⟨r', o', hr', ho', List.Subset.trans hcov (List.subset_append_right _ _)⟩

/-- **Multi-arity FRI commit-phase query coverage:** `verifyCommitMultiGWithLog` covers every query
of `FixedCheckM.commitChecksMultiM .v6Batch` across all rounds of `arities`. -/
theorem verifyCommitMultiGWithLog_covers_commitChecksMultiM (G : ByteOracleFn) {proof : PcsProof}
    {n nq mla : Nat} {arities : List Nat} {chIdx : Array Nat}
    {rowsC : Array (List (Array GoldilocksExt3))}
    {steps : CommitPhaseMultiStepList} {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList}
    (hn : n ≤ 32) (hnq : chIdx.size = nq) (hrc : rowsC.size = nq)
    (hst : LRel StepRel (commitStepListToList steps) proof.commitPhaseOpenings.toList)
    (hcap : LRel CapRel (merkleCapListToList comms) proof.commitPhaseCommits.toList)
    (har : natListToList (extractStepArities steps) = arities)
    (hidx : LRel (fun bits idx => bitsToNum bits = idx) (bitListListToList indices) chIdx.toList)
    (hval : ValidQueryIndices n indices)
    (hrows : LRel (RowsFromMulti 0) (u64List3ToList allRows) rowsC.toList)
    (hwid : ∀ t, t < nq → ∀ i, i < arities.length →
      ((rowsC.getD t []).getD i #[]).size = 2 ^ arities.getD i 1)
    (hok : verifyCommitMultiG G steps comms allRows indices n mla = 1) :
    runQueries G (commitChecksMultiM .v6Batch nq n arities proof.commitPhaseCommits
        proof.commitPhaseOpenings chIdx rowsC) ⊆
      (verifyCommitMultiGWithLog G steps comms allRows indices n mla).2.map Prod.fst := by
  have hlen : commitStepListLen steps = arities.length := by
    rw [← extractStepArities_length, har]
  have hrounds := verifyCommitMultiGWithLog_rounds_multi G (proof := proof) (n := n) (nq := nq)
    (mla := mla) (arities := arities) hn hnq hrc hwid steps comms allRows indices 0
    (by rw [List.drop_zero]; exact hst) (by rw [List.drop_zero]; exact hcap)
    (by rw [List.drop_zero]; exact har) (by simpa using hidx) (by simpa using hval) hrows
    (by simpa using hok)
  unfold commitChecksMultiM
  refine runQueries_allM_map_subset G (List.range arities.length) _ fun i hi => ?_
  rw [List.mem_range, ← hlen] at hi
  obtain ⟨root, op, h1, h2, h3⟩ := hrounds i hi
  simp only [Nat.zero_add, cumLogArity] at h1 h2 h3
  rw [h1, h2]
  exact h3

/-! ## Section 4: PCS, Shard, Batch, Root, and Child-Verifier Query Coverage -/

/-- The `OracleTrace` recorded by `pcsFriVerifyGWithLog G` on `a : PcsArgs`. -/
abbrev pcsTraceG (G : ByteOracleFn) (a : PcsArgs) : OracleTrace :=
  (pcsFriVerifyGWithLog G a.postZetaInput a.stage1 a.stage2 a.qOpened a.prepOpt a.opening
    a.s1c a.s2c a.qc a.prepCommit a.prepIndices a.logDegrees a.zeta a.logBlowup a.logFinalPolyLen
    a.maxLogArity a.numQueries a.commitPowBits a.queryPowBits a.pinning a.z0).2

private theorem verifyCommitMultiG_ok01 (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 0 ∨
        verifyCommitMultiG G steps comms allRows indices logCur maxLogArity = 1
  | .nil, .nil, _, _, _, _ => Or.inr rfl
  | .nil, .cons _ _, _, _, _, _ => Or.inl rfl
  | .cons _ _, .nil, _, _, _, _ => Or.inl rfl
  | .cons _ srest, .cons _ crest, _, _, _, maxLogArity => by
    unfold verifyCommitMultiG
    dsimp only
    split
    · exact Or.inl rfl
    split
    · exact Or.inl rfl
    split
    · exact Or.inl rfl
    split
    · exact Or.inl rfl
    exact verifyCommitMultiG_ok01 G srest crest _ _ _ maxLogArity

private theorem shardFiatShamirG_ok01 (G : ByteOracleFn) (input : ByteList) (shard : Nat)
    (s2 q : DigestBytesList) (accs : ExtGlList) :
    (shardFiatShamirG G input shard s2 q accs).ok = 0 ∨
      (shardFiatShamirG G input shard s2 q accs).ok = 1 := by
  unfold shardFiatShamirG
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  exact Or.inr rfl

private theorem ite_nat_prop_ok01 (c : Prop) [Decidable c] (x : Nat) (hx : x = 0 ∨ x = 1) :
    (if c then 0 else x) = 0 ∨ (if c then 0 else x) = 1 := by
  by_cases hc : c <;> simp [hc, hx]

private theorem ite_shard_ok01 (b : Bool) (r : VerifyShardOut) (hr : r.ok = 0 ∨ r.ok = 1) :
    (if b = true then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else r).ok = 0 ∨
      (if b = true then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else r).ok = 1 := by
  cases b <;> simp [hr]

private theorem pcsFriVerifyG_ok01 (G : ByteOracleFn) (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : StarkWire.FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) :
    pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
        prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits
        queryPowBits pinning z0 = 0 ∨
      pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
        prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits
        queryPowBits pinning z0 = 1 := by
  unfold pcsFriVerifyG
  dsimp only
  iterate 11 apply ite_nat_prop_ok01
  cases opening.inputOpenings with
  | nil => exact Or.inl rfl
  | cons boS1 io1 =>
  cases io1 with
  | nil => exact Or.inl rfl
  | cons boS2 io2 =>
  cases io2 with
  | nil => exact Or.inl rfl
  | cons boQ io3 =>
  dsimp only
  iterate 5 apply ite_nat_prop_ok01
  exact verifyCommitMultiG_ok01 G _ _ _ _ _ _

private theorem verifyShardWithFloorG_ok01 (G : ByteOracleFn) (ef : Nat) (sys : SysKey)
    (header : StarkWire.ShardHeader) (shard : Nat) (proof : StarkWire.ShardProof)
    (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    (verifyShardWithFloorG G ef sys header shard proof input lch fch z0 pins).ok = 0 ∨
      (verifyShardWithFloorG G ef sys header shard proof input lch fch z0 pins).ok = 1 := by
  unfold verifyShardWithFloorG
  dsimp only
  iterate 23 apply ite_shard_ok01
  exact Or.inr rfl

private theorem ite_logPure_step {α : Type} {c : Prop} [Decidable c] {bad : α}
    {k : α × OracleTrace} {tr : OracleTrace} (r : α → Prop)
    (hbad : ¬ r bad)
    (hok : r (if c then logPure bad else k).1)
    (hsub : (if c then logPure bad else k).2 ⊆ tr) :
    ¬ c ∧ r k.1 ∧ k.2 ⊆ tr := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, fst_logPure] at hok
    exact absurd hok hbad
  · simp only [hc, ↓reduceIte] at hok hsub
    exact ⟨hc, hok, hsub⟩

private theorem logBind_ite_step_sub {α β : Type} {f : α} {run : α × OracleTrace} {bad : β}
    {k : α → β × OracleTrace} {p : α → Bool} {tr : OracleTrace} (r : β → Prop)
    (hfst : run.1 = f) (hbad : ¬ r bad)
    (hok : r (logBind run (fun a => if p a then logPure bad else k a)).1)
    (hsub : (logBind run (fun a => if p a then logPure bad else k a)).2 ⊆ tr) :
    p f = false ∧ r (k f).1 ∧ run.2 ⊆ tr ∧ (k f).2 ⊆ tr := by
  obtain ⟨hp, hk, hs1, hs2⟩ := logBind_ite_step (r := r) hfst hbad hok
  exact ⟨hp, hk, List.Subset.trans hs1 hsub, List.Subset.trans hs2 hsub⟩

/-- Decomposition of an accepting `pcsFriVerifyGWithLog` run into all transcript, input-MMCS, and
commit-MMCS sub-traces and acceptance flags. -/
structure PcsFriTraceDecompG (G : ByteOracleFn) (a : PcsArgs) : Prop where
  logGmaxLt : a.logGmax < 33
  colSub : (sampleExtNGWithLog G { input := byteListAppend a.postZetaInput a.obs, output := .nil }
    (CompressWrapPure.tensorNumChallenges a.maxW)).2 ⊆ pcsTraceG G a
  openSub : (sampleExtNGWithLog G (WireBridgeG.Struct.PcsArgs.colResG G a).state
    (CompressWrapPure.tensorNumChallenges a.maxOpen)).2 ⊆ pcsTraceG G a
  betaSub : (pcsBetasGWithLog G (WireBridgeG.Struct.PcsArgs.openResG G a).state.input
    a.opening.commitPhaseCommits a.opening.commitPowWitnesses a.commitPowBits).2 ⊆ pcsTraceG G a
  qpwSub : (pcsCheckWitnessGWithLog G (WireBridgeG.Struct.PcsArgs.inp2G G a)
    a.opening.queryPowWitness a.queryPowBits).2 ⊆ pcsTraceG G a
  idxSub : (sampleQueryIndicesGWithLog G (WireBridgeG.Struct.PcsArgs.qpwResG G a).state
    a.numQueries a.logGmax).2 ⊆ pcsTraceG G a
  openings : ∃ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
    a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
    PrepRows a.prepOpt io3 p ∧
    mmcsVerifyMultiG G a.s1c boS1.openedValues (heightsAll a.logDegrees a.logBlowup)
      (WireBridgeG.Struct.PcsArgs.indicesG G a) boS1.openingProof a.logGmax = 1 ∧
    (mmcsVerifyMultiGWithLog G a.s1c boS1.openedValues (heightsAll a.logDegrees a.logBlowup)
      (WireBridgeG.Struct.PcsArgs.indicesG G a) boS1.openingProof a.logGmax).2 ⊆ pcsTraceG G a ∧
    mmcsVerifyMultiG G a.s2c boS2.openedValues (heightsAll a.logDegrees a.logBlowup)
      (WireBridgeG.Struct.PcsArgs.indicesG G a) boS2.openingProof a.logGmax = 1 ∧
    (mmcsVerifyMultiGWithLog G a.s2c boS2.openedValues (heightsAll a.logDegrees a.logBlowup)
      (WireBridgeG.Struct.PcsArgs.indicesG G a) boS2.openingProof a.logGmax).2 ⊆ pcsTraceG G a ∧
    mmcsVerifyMultiG G a.qc boQ.openedValues (heightsAll a.logDegrees a.logBlowup)
      (WireBridgeG.Struct.PcsArgs.indicesG G a) boQ.openingProof a.logGmax = 1 ∧
    (mmcsVerifyMultiGWithLog G a.qc boQ.openedValues (heightsAll a.logDegrees a.logBlowup)
      (WireBridgeG.Struct.PcsArgs.indicesG G a) boQ.openingProof a.logGmax).2 ⊆ pcsTraceG G a ∧
    (∀ r, a.prepOpt = .somePreprocessed r → ∃ boP, io3 = .cons boP .nil ∧
      mmcsVerifyMultiG G a.prepCommit boP.openedValues
        (heightsPrep a.logDegrees a.logBlowup a.prepIndices)
        (dropIndexBits (WireBridgeG.Struct.PcsArgs.indicesG G a) (a.logGmax - prepDepth a))
        boP.openingProof (prepDepth a) = 1 ∧
      (mmcsVerifyMultiGWithLog G a.prepCommit boP.openedValues
        (heightsPrep a.logDegrees a.logBlowup a.prepIndices)
        (dropIndexBits (WireBridgeG.Struct.PcsArgs.indicesG G a) (a.logGmax - prepDepth a))
        boP.openingProof (prepDepth a)).2 ⊆ pcsTraceG G a) ∧
    (WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
      boQ.openedValues p).ok ≠ 0 ∧
    verifyCommitMultiG G a.opening.commitPhaseOpenings a.opening.commitPhaseCommits
      (WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
        boQ.openedValues p).allRows
      (WireBridgeG.Struct.PcsArgs.indicesG G a) a.logGmax a.maxLogArity = 1 ∧
    (verifyCommitMultiGWithLog G a.opening.commitPhaseOpenings a.opening.commitPhaseCommits
      (WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
        boQ.openedValues p).allRows
      (WireBridgeG.Struct.PcsArgs.indicesG G a) a.logGmax a.maxLogArity).2 ⊆ pcsTraceG G a

/-- Decomposes an accepting `pcsFriVerifyGWithLog` run into all of its executed sub-traces. -/
theorem pcsFriVerifyGWithLog_decomp (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a) : PcsFriTraceDecompG G a := by
  have hok : (pcsFriVerifyGWithLog G a.postZetaInput a.stage1 a.stage2 a.qOpened a.prepOpt
      a.opening a.s1c a.s2c a.qc a.prepCommit a.prepIndices a.logDegrees a.zeta a.logBlowup
      a.logFinalPolyLen a.maxLogArity a.numQueries a.commitPowBits a.queryPowBits a.pinning
      a.z0).1 = 1 := by
    rw [(pcsFriVerifyGWithLog_tracks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).val_eq G]
    exact hacc
  set tr := pcsTraceG G a
  have hsub : (pcsFriVerifyGWithLog G a.postZetaInput a.stage1 a.stage2 a.qOpened a.prepOpt
      a.opening a.s1c a.s2c a.qc a.prepCommit a.prepIndices a.logDegrees a.zeta a.logBlowup
      a.logFinalPolyLen a.maxLogArity a.numQueries a.commitPowBits a.queryPowBits a.pinning
      a.z0).2 ⊆ tr := List.Subset.refl _
  unfold pcsFriVerifyGWithLog at hok hsub
  dsimp only at hok hsub
  have h01 : (0 : Nat) ≠ 1 := by decide
  iterate 5 (obtain ⟨-, hok, hsub⟩ := ite_logPure_step (· = 1) h01 hok hsub)
  obtain ⟨-, hok, hcolSub, hsub⟩ := logBind_ite_step_sub (· = 1)
    ((sampleExtNGWithLog_tracks _ _).val_eq G) h01 hok hsub
  obtain ⟨-, hok, hopenSub, hsub⟩ := logBind_ite_step_sub (· = 1)
    ((sampleExtNGWithLog_tracks _ _).val_eq G) h01 hok hsub
  obtain ⟨-, hok, hbetaSub, hsub⟩ := logBind_ite_step_sub (· = 1)
    ((pcsBetasGWithLog_tracks _ _ _ _).val_eq G) h01 hok hsub
  obtain ⟨-, hok, hqpwSub, hsub⟩ := logBind_ite_step_sub (· = 1)
    ((pcsCheckWitnessGWithLog_tracks _ _ _).val_eq G) h01 hok hsub
  obtain ⟨hgm, hok, hsub⟩ := ite_logPure_step (· = 1) h01 hok hsub
  obtain ⟨-, hok, hsub⟩ := ite_logPure_step (· = 1) h01 hok hsub
  have hidxSub := List.Subset.trans (subset_logBind_left _ _) hsub
  have hsubI := List.Subset.trans (subset_logBind_right _ _) hsub
  rw [fst_logBind] at hok
  rw [(sampleQueryIndicesGWithLog_tracks _ _ _).val_eq G] at hok hsubI
  refine ⟨by unfold PcsArgs.logGmax; omega, hcolSub, hopenSub, hbetaSub, hqpwSub, hidxSub, ?_⟩
  cases hio : a.opening.inputOpenings with
  | nil => rw [hio] at hok; cases hok
  | cons boS1 io1 =>
  cases io1 with
  | nil => rw [hio] at hok; cases hok
  | cons boS2 io2 =>
  cases io2 with
  | nil => rw [hio] at hok; cases hok
  | cons boQ io3 =>
  rw [hio] at hok hsubI
  dsimp only at hok hsubI
  obtain ⟨hs1f, hok, hs1Sub, hsubI⟩ := logBind_ite_step_sub (· = 1)
    ((mmcsVerifyMultiGWithLog_tracks _ _ _ _ _ _).val_eq G) h01 hok hsubI
  obtain ⟨hs2f, hok, hs2Sub, hsubI⟩ := logBind_ite_step_sub (· = 1)
    ((mmcsVerifyMultiGWithLog_tracks _ _ _ _ _ _).val_eq G) h01 hok hsubI
  obtain ⟨hsqf, hok, hsqSub, hsubI⟩ := logBind_ite_step_sub (· = 1)
    ((mmcsVerifyMultiGWithLog_tracks _ _ _ _ _ _).val_eq G) h01 hok hsubI
  have hs1Ok := (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
    (by simpa [beq_iff_eq] using hs1f)
  have hs2Ok := (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
    (by simpa [beq_iff_eq] using hs2f)
  have hsqOk := (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
    (by simpa [beq_iff_eq] using hsqf)
  have hfold_obs : roundOnto a.stage1 (roundOnto a.stage2 (roundOnto a.qOpened
      (prepOnto a.prepOpt .nil))) = a.obs := rfl
  have hfold_maxO : maxOpeningsAcrossHeights (collectHeightsDesc a.logDegrees a.logBlowup .nil)
      a.logBlowup a.logDegrees a.prepOpt a.prepIndices a.pinning 0 = a.maxOpen := rfl
  have hfold_lgm : sumNatList (extractStepArities a.opening.commitPhaseOpenings) +
      (a.logBlowup + a.logFinalPolyLen) = a.logGmax := rfl
  have hfold_pd : heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices) =
      prepDepth a := rfl
  set idxG := WireBridgeG.Struct.PcsArgs.indicesG G a
  set colG := WireBridgeG.Struct.PcsArgs.colResG G a
  set openG := WireBridgeG.Struct.PcsArgs.openResG G a
  set betaG := WireBridgeG.Struct.PcsArgs.betaResG G a
  set qpwG := WireBridgeG.Struct.PcsArgs.qpwResG G a
  set qLoopFn := WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
    boQ.openedValues
  have hfold_col : sampleExtNG G { input := byteListAppend a.postZetaInput a.obs, output := .nil }
      (CompressWrapPure.tensorNumChallenges a.maxW) = colG := rfl
  have hfold_open : sampleExtNG G colG.state (CompressWrapPure.tensorNumChallenges a.maxOpen) =
      openG := rfl
  have hfold_beta : pcsBetasG G openG.state.input a.opening.commitPhaseCommits
      a.opening.commitPowWitnesses a.commitPowBits = betaG := rfl
  have hfold_qpw : pcsCheckWitnessG G (obsLogArities (byteListAppend betaG.state.input
      (extRowOnto a.opening.finalPoly .nil)) a.opening.commitPhaseOpenings)
      a.opening.queryPowWitness a.queryPowBits = qpwG := rfl
  have hfold_idx : sampleQueryIndicesG G qpwG.state a.numQueries a.logGmax = idxG := rfl
  have hfold_ql : ∀ (po : PreprocessedOpt) (p : U64List3), a.prepOpt = po →
      queryLoop idxG boS1.openedValues boS2.openedValues boQ.openedValues p
        (extractStepSibs a.opening.commitPhaseOpenings)
        (extractStepArities a.opening.commitPhaseOpenings)
        (buildInitBuckets (collectHeightsDesc a.logDegrees a.logBlowup .nil)
          (CompressWrapPure.tensorWeights openG.vals a.maxOpen))
        (buildHeightInfos (collectHeightsDesc a.logDegrees a.logBlowup .nil) a.logBlowup a.zeta)
        (CompressWrapPure.tensorWeights colG.vals a.maxW)
        a.stage1 a.stage2 a.qOpened po a.prepIndices a.logDegrees a.zeta a.logBlowup
        a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity
        betaG.vals a.opening.finalPoly a.pinning a.z0 = qLoopFn p := by
    rintro _ p rfl; rfl
  simp only [hfold_obs, hfold_maxO, hfold_lgm, hfold_pd] at hok hsubI
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    cases io3 with
    | cons _ _ =>
      rw [hpo] at hok; cases hok
    | nil =>
      rw [hpo] at hok hsubI
      have hsubC := List.Subset.trans (subset_logBind_right _ _) hsubI
      rw [fst_logBind, fst_logPure] at hok
      rw [fst_logPure] at hsubC
      have hmW : roundMaxWidth a.qOpened (roundMaxWidth a.stage2 (roundMaxWidth a.stage1 0)) =
          a.maxW := by simp [PcsArgs.maxW, hpo]
      simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        hmW, hfold_col, hfold_open, hfold_beta, hfold_qpw, hfold_idx,
        hfold_ql .noPreprocessed .nil hpo] at hok hsubC
      obtain ⟨hqne, hcmOk, hcmSub⟩ := ite_logPure_step (· = 1) h01 hok hsubC
      rw [(verifyCommitMultiGWithLog_tracks _ _ _ _ _ _).val_eq G] at hcmOk
      exact ⟨boS1, boS2, boQ, .nil, .nil, rfl, ⟨rfl, rfl⟩, hs1Ok, hs1Sub, hs2Ok, hs2Sub,
        hsqOk, hsqSub, (fun _ h => by cases h), (by simpa only [beq_iff_eq] using hqne), hcmOk,
        hcmSub⟩
  | somePreprocessed r =>
    cases io3 with
    | nil =>
      rw [hpo] at hok; cases hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ =>
      rw [hpo] at hok; cases hok
    | nil =>
      rw [hpo] at hok hsubI
      have hsubL := List.Subset.trans (subset_logBind_left _ _) hsubI
      have hsubC := List.Subset.trans (subset_logBind_right _ _) hsubI
      have hmW : roundMaxWidth r (roundMaxWidth a.qOpened (roundMaxWidth a.stage2
          (roundMaxWidth a.stage1 0))) = a.maxW := by simp [PcsArgs.maxW, hpo]
      simp only [hmW, hfold_col, hfold_open, hfold_beta, hfold_qpw, hfold_idx] at hsubL hok hsubC
      have hpSub := List.Subset.trans (subset_logMap _ _) hsubL
      rw [fst_logBind, fst_logMap, (mmcsVerifyMultiGWithLog_tracks _ _ _ _ _ _).val_eq G] at hok
      rw [fst_logMap, (mmcsVerifyMultiGWithLog_tracks _ _ _ _ _ _).val_eq G] at hsubC
      obtain ⟨hpf, hok, hsubC⟩ := ite_logPure_step (· = 1) h01 hok hsubC
      have hpOk := (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
        (by simpa [beq_iff_eq] using hpf)
      simp only [hfold_ql (.somePreprocessed r) boP.openedValues hpo] at hok hsubC
      obtain ⟨hqne, hcmOk, hcmSub⟩ := ite_logPure_step (· = 1) h01 hok hsubC
      rw [(verifyCommitMultiGWithLog_tracks _ _ _ _ _ _).val_eq G] at hcmOk
      exact ⟨boS1, boS2, boQ, .cons boP .nil, boP.openedValues, rfl, ⟨boP, rfl, rfl⟩,
        hs1Ok, hs1Sub, hs2Ok, hs2Sub, hsqOk, hsqSub, (fun _ _ => ⟨boP, rfl, hpOk, hpSub⟩),
        (by simpa only [beq_iff_eq] using hqne), hcmOk, hcmSub⟩

/-- `pcsFriVerifyGWithLog` covers every query of `FixedCheckM.transcriptTailTensorMultiM`. -/
theorem pcsFriVerifyGWithLog_covers_transcriptTailTensorMultiM (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (harB : ∀ la ∈ arities, la < 2 ^ 32)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : ((challengerOf .v6Batch G).observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * arities.length + 80
          ≤ 1024 * 2 ^ 64) :
    let s1 := ((claimValues claims).toList.map Observation.ext).foldl
      Cryptix.CertiFRI.P3.ChallengerState.observe3 s
    runQueries G (transcriptTailTensorMultiM .v6Batch s1 params (claimShape claims) arities proof)
      ⊆ (pcsTraceG G a).map Prod.fst := by
  have hd := pcsFriVerifyGWithLog_decomp G hacc
  have htr := (pcsTranscriptMultiG_bridge G hacc hrel hF hobs hne hkc hko har harB hn hcb hqb hnq
    hcb32 hqb32 hvw hvq hsz).1
  dsimp only at htr ⊢
  rw [htr]
  exact List.append_subset.mpr
    ⟨List.append_subset.mpr
      ⟨List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨map_fst_subset_of_subset hd.colSub, map_fst_subset_of_subset hd.openSub⟩,
          map_fst_subset_of_subset hd.betaSub⟩,
        map_fst_subset_of_subset hd.qpwSub⟩,
      map_fst_subset_of_subset hd.idxSub⟩

/-- `pcsFriVerifyGWithLog` covers every query of `FixedCheckM.transcriptTailTensorM` (binary). -/
theorem pcsFriVerifyGWithLog_covers_transcriptTailTensorM (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hR : numRounds params (claimShape claims) = merkleCapListLen a.opening.commitPhaseCommits)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hla : ∀ st ∈ commitStepListToList a.opening.commitPhaseOpenings, st.logArity = 1)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : ((challengerOf .v6Batch G).observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) + 80
          ≤ 1024 * 2 ^ 64) :
    let s1 := ((claimValues claims).toList.map Observation.ext).foldl
      Cryptix.CertiFRI.P3.ChallengerState.observe3 s
    runQueries G (transcriptTailTensorM .v6Batch s1 params (claimShape claims) proof) ⊆
      (pcsTraceG G a).map Prod.fst := by
  have hd := pcsFriVerifyGWithLog_decomp G hacc
  have htr := runQueries_transcriptTailTensorM_eq G hacc hrel hF hobs hne hkc hko hR hn hcb hqb hnq
    hcb32 hqb32 hla hvw hvq hsz
  dsimp only at htr ⊢
  rw [htr]
  exact List.append_subset.mpr
    ⟨List.append_subset.mpr
      ⟨List.append_subset.mpr
        ⟨List.append_subset.mpr
          ⟨map_fst_subset_of_subset hd.colSub, map_fst_subset_of_subset hd.openSub⟩,
          map_fst_subset_of_subset hd.betaSub⟩,
        map_fst_subset_of_subset hd.qpwSub⟩,
      map_fst_subset_of_subset hd.idxSub⟩

private theorem mirror_batch_withLog (G : ByteOracleFn) {a : PcsArgs}
    (hd : PcsFriTraceDecompG G a) {b : Nat} (hb : b < 3 + prepCount a.prepOpt) :
    ∃ bo, (batchOpeningListToList a.opening.inputOpenings)[b]? = some bo ∧
      mmcsVerifyMultiG G (batchCap a b) bo.openedValues (batchHeights a b)
        (if b < 3 then WireBridgeG.Struct.PcsArgs.indicesG G a
         else dropIndexBits (WireBridgeG.Struct.PcsArgs.indicesG G a)
           (a.logGmax - prepDepth a))
        bo.openingProof (batchDepth a b) = 1 ∧
      (mmcsVerifyMultiGWithLog G (batchCap a b) bo.openedValues (batchHeights a b)
        (if b < 3 then WireBridgeG.Struct.PcsArgs.indicesG G a
         else dropIndexBits (WireBridgeG.Struct.PcsArgs.indicesG G a)
           (a.logGmax - prepDepth a))
        bo.openingProof (batchDepth a b)).2 ⊆ pcsTraceG G a := by
  obtain ⟨boS1, boS2, boQ, io3, _, hio, _, h1, hs1, h2, hs2, h3, hs3, hsp, -, -, -⟩ := hd.openings
  rw [hio]
  match b, hb with
  | 0, _ => exact ⟨boS1, by simp [batchOpeningListToList], h1, hs1⟩
  | 1, _ => exact ⟨boS2, by simp [batchOpeningListToList], h2, hs2⟩
  | 2, _ => exact ⟨boQ, by simp [batchOpeningListToList], h3, hs3⟩
  | b + 3, hb =>
    cases hpo : a.prepOpt with
    | noPreprocessed => rw [hpo] at hb; simp [prepCount] at hb
    | somePreprocessed r =>
      rw [hpo] at hb; simp only [prepCount] at hb
      obtain ⟨boP, rfl, hP, hsP⟩ := hsp r hpo
      obtain rfl : b = 0 := by omega
      exact ⟨boP, by simp [batchOpeningListToList], hP, hsP⟩

/-- **Input-batch MMCS query coverage:** `pcsFriVerifyGWithLog` covers every query of
`FixedCheckM.inputChecksM .v6Batch` across all input batches (main, stage-2, quotient, and optional
preprocessed). -/
theorem pcsFriVerifyGWithLog_covers_inputChecksM (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {proof : PcsProof} {chIdx : Array Nat} (hF : FriRel a.opening proof)
    (hnq : params.numQueries = a.numQueries)
    (hlay : inputLayoutOk a params claims proof = true)
    (hbytes : openedBytesOk a.opening = true)
    (hidx : LRel (fun bits i => bitsToNum bits = i)
      (bitListListToList (WireBridgeG.Struct.PcsArgs.indicesG G a)) chIdx.toList)
    (hval : ValidQueryIndices a.logGmax (WireBridgeG.Struct.PcsArgs.indicesG G a)) :
    runQueries G (inputChecksM .v6Batch params (claimShape claims) (claims.map (·.commitment))
        proof.inputOpenings chIdx) ⊆ (pcsTraceG G a).map Prod.fst := by
  have hd := pcsFriVerifyGWithLog_decomp G hacc
  simp only [inputLayoutOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hlay
  obtain ⟨⟨⟨hsz, hn⟩, hprep⟩, hbat⟩ := hlay
  unfold inputChecksM
  refine runQueries_allM_map_subset G (List.range (claimShape claims).length) _ fun b hb => ?_
  have hb' : b < claims.size := by simpa [claimShape] using hb
  have hbc := hbat b hb'
  rcases hc : claims[b]? with _ | c
  · simp [hc] at hbc
  rcases ho : proof.inputOpenings[b]? with _ | o
  · simp [hc, ho] at hbc
  simp only [hc, ho] at hbc
  simp only [Array.getElem?_map, hc, Option.map_some]
  obtain ⟨bo, hbo, hmok, hmsub⟩ := mirror_batch_withLog G hd (b := b) (by omega)
  obtain ⟨o', ho', hrel⟩ := LRel.getElem?_some hF.2.2.1 hbo
  rw [Array.getElem?_toList, ho] at ho'
  cases ho'
  simp only [batchLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem] at hbc
  obtain ⟨⟨⟨⟨-, hne⟩, hheights⟩, hdepth⟩, hrowsOk⟩ := hbc
  have hlen : chIdx.size = params.numQueries := by
    have := hidx.length_eq
    rw [length_bitListListToList, WireBridgeG.Struct.PcsArgs.indicesG,
      WireBridgeG.Struct.bitListListLen_sampleQueryIndicesG] at this
    simp only [Array.length_toList] at this
    omega
  have hshift : logMaxHeight params.logBlowup (claimShape claims) -
      Merkle.maxLogHeight (batchDims params.logBlowup ((claimShape claims).getD b [])).toList =
      a.logGmax - batchDepth a b := by
    rw [hn, hdepth]
  rw [hshift]
  have hrows : LRel RowsRel (u64List3ToList bo.openedValues) o.openedValues.toList := by
    have hbm : bo ∈ batchOpeningListToList a.opening.inputOpenings := List.mem_of_getElem? hbo
    simp only [openedBytesOk, List.all_eq_true] at hbytes
    exact LRel.imp_mem hrel.1 fun q _ hq hqr => rowsRel_of_words2Rel
      (fun w hw x hx => validU64Bytes_of_wordBytesOk (hbytes bo hbm q hq w hw x hx)) hqr
  have hI : LRel (fun bits i => bitsToNum bits = i >>> (a.logGmax - batchDepth a b))
      (bitListListToList (if b < 3 then WireBridgeG.Struct.PcsArgs.indicesG G a
        else dropIndexBits (WireBridgeG.Struct.PcsArgs.indicesG G a) (a.logGmax - prepDepth a)))
      chIdx.toList := by
    by_cases hb3 : b < 3
    · simp only [batchDepth, hb3, ↓reduceIte, Nat.sub_self, Nat.shiftRight_zero]
      exact hidx
    · simp only [batchDepth, hb3, ↓reduceIte]
      exact lrel_dropIndexBits _ _ _ hval hidx
  have hvIdx : ValidQueryIndices (batchDepth a b)
      (if b < 3 then WireBridgeG.Struct.PcsArgs.indicesG G a
       else dropIndexBits (WireBridgeG.Struct.PcsArgs.indicesG G a) (a.logGmax - prepDepth a)) := by
    by_cases hb3 : b < 3
    · simp only [batchDepth, hb3, ↓reduceIte]; exact hval
    · simp only [batchDepth, hb3, ↓reduceIte]
      have := dropIndexBits_valid (a.logGmax - prepDepth a)
        (WireBridgeG.Struct.PcsArgs.indicesG G a) hval
      rwa [show a.logGmax - (a.logGmax - prepDepth a) = prepDepth a by omega] at this
  exact List.Subset.trans
    (batch_prunedMmcs_covers G hheights.symm hne hdepth hI hlen hrows
      (fun r hr => (hrowsOk r (Array.mem_toList_iff.mp hr)).1)
      (fun r hr => (hrowsOk r (Array.mem_toList_iff.mp hr)).2) hvIdx hrel.2 hmok)
    (map_fst_subset_of_subset hmsub)

/-- Binary FRI commit-row alignment hypothesis linking `queryLoopOnG`'s emitted rows to
`checkQueryTensor` (discharged by the query-loop / ROS bridge on the mirror's PCS run). -/
def PcsCommitRowsAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) (ch : TensorChallenges GoldilocksExt3) : Prop :=
  ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
    a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
    PrepRows a.prepOpt io3 p →
    (WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
      boQ.openedValues p).ok ≠ 0 →
    let n := logMaxHeight params.logBlowup (claimShape claims)
    let rounds := numRounds params (claimShape claims)
    let levelArr := Array.ofFn (n := rounds + 1) fun j =>
      levelOpenings params.logBlowup (claimShape claims) n j.val
    let results := Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensor (F := Goldilocks) params (claimShape claims) (fun j => levelArr.getD j [])
        (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)
    LRel (RowsFrom 0)
      (u64List3ToList (WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues
        boS2.openedValues boQ.openedValues p).allRows)
      (results.map (·.rows)).toList

/-- Multi-arity FRI commit-row alignment hypothesis linking `queryLoopOnG`'s emitted rows to
`checkQueryTensorMulti`. -/
def PcsCommitRowsAgreeMultiG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof)
    (ch : TensorChallenges GoldilocksExt3) : Prop :=
  ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
    a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
    PrepRows a.prepOpt io3 p →
    (WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
      boQ.openedValues p).ok ≠ 0 →
    let n := logMaxHeight params.logBlowup (claimShape claims)
    let rounds := arities.length
    let levelArr := Array.ofFn (n := rounds + 1) fun r =>
      levelOpenings params.logBlowup (claimShape claims) n (cumLogArity arities r.val)
    let results := Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensorMulti (F := Goldilocks) params (claimShape claims) arities
        (fun r => levelArr.getD r []) (claimPoints claims) (claimValues claims) proof ch t.val
        (ch.indices.getD t.val 0)
    LRel (RowsFromMulti 0)
      (u64List3ToList (WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues
        boS2.openedValues boQ.openedValues p).allRows)
      (results.map (·.rows)).toList

/-- **Full binary PCS query coverage:** `pcsFriVerifyGWithLog` covers every query of
`FixedCheckM.verifyFromTensorM .v6Batch` (transcript, input MMCS, and commit MMCS). -/
theorem pcsFriVerifyGWithLog_covers_verifyFromTensorM (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hR : numRounds params (claimShape claims) = merkleCapListLen a.opening.commitPhaseCommits)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hla : ∀ st ∈ commitStepListToList a.opening.commitPhaseOpenings, st.logArity = 1)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : ((challengerOf .v6Batch G).observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) + 80
          ≤ 1024 * 2 ^ 64)
    (hlay : inputLayoutOk a params claims proof = true)
    (hbytes : openedBytesOk a.opening = true)
    (hcommitRows : PcsCommitRowsAgreeG G a params claims proof
      (transcriptTailTensor (challengerOf .v6Batch G)
        (((claimValues claims).toList.map Observation.ext).foldl
          Cryptix.CertiFRI.P3.ChallengerState.observe3 s) params (claimShape claims) proof)) :
    runQueries G (verifyFromTensorM .v6Batch s params (claimShape claims)
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof) ⊆
      (pcsTraceG G a).map Prod.fst := by
  have hd := pcsFriVerifyGWithLog_decomp G hacc
  obtain ⟨-, -, -, -, -, -, hcs⟩ := WireBridgeG.EntryBuffers.pcsAcceptsG_spec G hacc
  obtain ⟨-, -, -, -, hidx, hval⟩ := WireBridgeG.EntryBuffers.pcsChallengesG_bridge G hacc hrel hF
    hobs hne hkc hko hR hn hcb hqb hnq hcb32 hqb32 hla hvw hvq hsz
  have hchEq : WireBridgeG.EntryBuffers.pcsChallengesG G s params claims proof =
      transcriptTailTensor (challengerOf .v6Batch G)
        (((claimValues claims).toList.map Observation.ext).foldl
          Cryptix.CertiFRI.P3.ChallengerState.observe3 s) params (claimShape claims) proof := by
    unfold WireBridgeG.EntryBuffers.pcsChallengesG transcriptFromTensor
    rw [← foldl_observe3_eq_observeAll G]
  rw [hchEq] at hidx
  have hci : (transcriptTailTensor (challengerOf .v6Batch G)
      (((claimValues claims).toList.map Observation.ext).foldl
        Cryptix.CertiFRI.P3.ChallengerState.observe3 s)
      params (claimShape claims) proof).indices.size = params.numQueries := by
    have := hidx.length_eq
    rw [length_bitListListToList] at this
    change bitListListLen (WireBridgeG.Struct.PcsArgs.indicesG G a) = _ at this
    rw [WireBridgeG.Struct.bitListListLen_sampleQueryIndicesG] at this
    simp only [Array.length_toList] at this
    omega
  unfold verifyFromTensorM
  refine runQueries_ite_false_subset G _ _ fun _ => ?_
  rw [runQueries_bind, run_transcriptTailTensorM]
  refine List.append_subset.mpr ⟨pcsFriVerifyGWithLog_covers_transcriptTailTensorM G hacc hrel hF
    hobs hne hkc hko hR hn hcb hqb hnq hcb32 hqb32 hla hvw hvq hsz, ?_⟩
  unfold verifyWithTensorM
  dsimp only
  refine runQueries_ite_false_subset G _ _ fun _ => ?_
  rw [runQueries_bind]
  refine List.append_subset.mpr
    ⟨pcsFriVerifyGWithLog_covers_inputChecksM G hacc hF hnq hlay hbytes hidx hval, ?_⟩
  refine runQueries_ite_false_subset G _ _ fun _ => ?_
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, -, -, -, -, -, -, -, hqok, hcmOk, hcmSub⟩ :=
    hd.openings
  have hrows := hcommitRows boS1 boS2 boQ io3 p hio hprep hqok
  have hcmCov := verifyCommitMultiGWithLog_covers_commitChecksM G (proof := proof)
    (n := logMaxHeight params.logBlowup (claimShape claims)) hci (by simp) (hR.trans hcs.symm)
    hF.2.2.2.1 hF.1 hla hidx (by rw [hn]; exact hval) hrows (by rw [hn]; exact hcmOk)
  exact List.Subset.trans hcmCov (map_fst_subset_of_subset (by rw [hn]; exact hcmSub))

/-- **Full multi-arity PCS query coverage:** `pcsFriVerifyGWithLog` covers every query of
`FixedCheckM.verifyFromTensorMultiArityM .v6Batch` (transcript, input MMCS, and multi-arity commit
MMCS). -/
theorem pcsFriVerifyGWithLog_covers_verifyFromTensorMultiArityM (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) =
      scheduleOfShape params (claimShape claims))
    (harB : ∀ la ∈ scheduleOfShape params (claimShape claims), la < 2 ^ 32)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : ((challengerOf .v6Batch G).observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * (scheduleOfShape params (claimShape claims)).length + 80
          ≤ 1024 * 2 ^ 64)
    (hlay : inputLayoutOk a params claims proof = true)
    (hbytes : openedBytesOk a.opening = true)
    (hcommitRows : PcsCommitRowsAgreeMultiG G a params claims
      (scheduleOfShape params (claimShape claims)) proof
      (transcriptTailTensorMulti (challengerOf .v6Batch G)
        (((claimValues claims).toList.map Observation.ext).foldl
          Cryptix.CertiFRI.P3.ChallengerState.observe3 s) params (claimShape claims)
        (scheduleOfShape params (claimShape claims)) proof)) :
    runQueries G (verifyFromTensorMultiArityM .v6Batch s params (claimShape claims)
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof) ⊆
      (pcsTraceG G a).map Prod.fst := by
  have hd := pcsFriVerifyGWithLog_decomp G hacc
  obtain ⟨-, -, -, -, -, hidx, hval⟩ := pcsTranscriptMultiG_bridge G hacc hrel hF hobs hne hkc hko
    har harB hn hcb hqb hnq hcb32 hqb32 hvw hvq hsz
  unfold verifyFromTensorMultiArityM
  dsimp only
  refine runQueries_ite_false_subset G _ _ fun _ => ?_
  rw [runQueries_bind, run_transcriptTailTensorMultiM]
  refine List.append_subset.mpr
    ⟨pcsFriVerifyGWithLog_covers_transcriptTailTensorMultiM G hacc hrel hF hobs hne hkc hko har
      harB hn hcb hqb hnq hcb32 hqb32 hvw hvq hsz, ?_⟩
  unfold verifyWithTensorMultiM
  dsimp only
  refine runQueries_ite_false_subset G _ _ fun _ => ?_
  rw [runQueries_bind]
  refine List.append_subset.mpr
    ⟨pcsFriVerifyGWithLog_covers_inputChecksM G hacc hF hnq hlay hbytes hidx hval, ?_⟩
  refine runQueries_ite_false_subset G _ _ fun _ => ?_
  have hci : (transcriptTailTensorMulti (challengerOf .v6Batch G)
      (((claimValues claims).toList.map Observation.ext).foldl
        Cryptix.CertiFRI.P3.ChallengerState.observe3 s)
      params (claimShape claims) (scheduleOfShape params (claimShape claims)) proof).indices.size =
      params.numQueries := by
    have := hidx.length_eq
    rw [length_bitListListToList] at this
    change (bitListListLen (WireBridgeG.Struct.PcsArgs.indicesG G a)) = _ at this
    rw [WireBridgeG.Struct.bitListListLen_sampleQueryIndicesG] at this
    simp only [Array.length_toList] at this
    omega
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, -, -, -, -, -, -, -, hqok, hcmOk, hcmSub⟩ :=
    hd.openings
  have hrows := hcommitRows boS1 boS2 boQ io3 p hio hprep hqok
  have hcmCov := verifyCommitMultiGWithLog_covers_commitChecksMultiM G (proof := proof)
    (n := logMaxHeight params.logBlowup (claimShape claims))
    (by have := hd.logGmaxLt; omega) hci (by simp) hF.2.2.2.1 hF.1 har hidx
    (by rw [hn]; exact hval) hrows
    (fun t ht i hi => by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn, ht,
        ↓reduceDIte, Option.map_some, Option.getD_some]
      exact checkQueryTensorMulti_rows_size params (claimShape claims) _ _ _ _ _ _ t _ i hi)
    (by rw [hn]; exact hcmOk)
  exact List.Subset.trans hcmCov (map_fst_subset_of_subset (by rw [hn]; exact hcmSub))

/-- Decomposes an accepting `verifyShardWithFloorGWithLog` run into its shard Fiat–Shamir trace and
its PCS verification trace on `shardPcsArgsG`. -/
theorem verifyShardWithFloorGWithLog_decomp (G : ByteOracleFn) {ef shard : Nat} {sys : SysKey}
    {header : StarkWire.ShardHeader} {proof : StarkWire.ShardProof}
    {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G ef sys header shard proof input lch fch z0 pins).ok = 1) :
    (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs).ok = 1 ∧
      WireBridgeG.Struct.PcsArgs.AcceptsG G
        (WireBridgeG.Struct.shardPcsArgsG G sys proof input shard z0 pins) ∧
      (shardFiatShamirGWithLog G input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs).2 ⊆
        (verifyShardWithFloorGWithLog G ef sys header shard proof input lch fch z0 pins).2 ∧
      pcsTraceG G (WireBridgeG.Struct.shardPcsArgsG G sys proof input shard z0 pins) ⊆
        (verifyShardWithFloorGWithLog G ef sys header shard proof input lch fch z0 pins).2 := by
  have hok' : (verifyShardWithFloorGWithLog G ef sys header shard proof input lch fch z0 pins).1.ok
      = 1 := by
    rw [(verifyShardWithFloorGWithLog_tracks ef sys header shard proof input lch fch z0
      pins).val_eq G]
    exact hok
  have hsub : (verifyShardWithFloorGWithLog G ef sys header shard proof input lch fch z0 pins).2 ⊆
      (verifyShardWithFloorGWithLog G ef sys header shard proof input lch fch z0 pins).2 :=
    List.Subset.refl _
  unfold verifyShardWithFloorGWithLog at hok' hsub
  dsimp only at hok' hsub
  have hbad : ({ ok := 0, lastAcc := extZero } : VerifyShardOut).ok ≠ 1 := by decide
  iterate 18 (obtain ⟨-, hok', hsub⟩ := ite_logPure_step (fun x => x.ok = 1) hbad hok' hsub)
  obtain ⟨hfsf, hok', hfsSub, hsub⟩ := logBind_ite_step_sub (fun x => x.ok = 1)
    ((shardFiatShamirGWithLog_tracks _ _ _ _ _).val_eq G) hbad hok' hsub
  have hfsOk : (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs).ok = 1 :=
    (shardFiatShamirG_ok01 G _ _ _ _ _).resolve_left (by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfsf; exact hfsf.1)
  iterate 3 (obtain ⟨-, hok', hsub⟩ := ite_logPure_step (fun x => x.ok = 1) hbad hok' hsub)
  rw [fst_logMap, (pcsFriVerifyGWithLog_tracks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).val_eq G]
    at hok'
  have hpcsOk : WireBridgeG.Struct.PcsArgs.AcceptsG G
      (WireBridgeG.Struct.shardPcsArgsG G sys proof input shard z0 pins) := by
    refine (pcsFriVerifyG_ok01 G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left ?_
    intro h0
    have h0' : (pcsFriVerifyG G
      (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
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
      (shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs).zeta
      sys.params.logBlowup sys.params.logFinalPolyLen sys.params.maxLogArity
      sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits
      sys.params.pinning z0 == 0) = true := beq_iff_eq.mpr h0
    simp only [h0', ↓reduceIte] at hok'
    cases hok'
  exact ⟨hfsOk, hpcsOk, hfsSub, List.Subset.trans (subset_logMap _ _) hsub⟩

/-- **Shard query coverage:** `verifyShardWithFloorGWithLog` covers every query of
`FixedCheckM.shardOkPinnedWithM`, given PCS query coverage on `shardPcsArgsG` (supplied by
`pcsFriVerifyGWithLog_covers_verifyFromTensorM` or `_verifyFromTensorMultiArityM`). -/
theorem verifyShardWithFloorGWithLog_covers_shardOkPinnedWithM
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} (G : ByteOracleFn) (ma : Bool)
    {ef shard : Nat} {m : SysKey} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {header : StarkWire.ShardHeader} {p : StarkWire.ShardProof}
    {input : ByteList} {lch fch z0m : ExtGl} {pins : ExtGlListList}
    {H : Cryptix.CertiFRI.Stark.ShardHeader Goldilocks Digest} {P : Cryptix.CertiFRI.P3.Wire.ShardProof}
    {beta gamma z0 : GoldilocksExt3} {s : Cryptix.CertiFRI.P3.ChallengerState}
    {pinsA : Array (Array GoldilocksExt3)}
    (hok : (verifyShardWithFloorG G ef m header shard p input lch fch z0m pins).ok = 1)
    (hP : ShardRel p P) (hrel : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hsz : ((challengerOf .v6Batch G).observeAll
      ((challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    (hpcs :
      let ch := mainChallenges (challengerOf .v6Batch G) (s.observe3 (observeNat shard)) P
      let claims := openingClaimsPinned sys P ch.zeta z0 pinsA
      WireBridgeG.Struct.PcsArgs.AcceptsG G
        (WireBridgeG.Struct.shardPcsArgsG G m p input shard z0m pins) →
      (∃ o, ChallengerRel
        { input := (WireBridgeG.Struct.shardPcsArgsG G m p input shard z0m pins).postZetaInput
          output := o } ch.state) →
      runQueries G (if ma then
          verifyFromTensorMultiArityM .v6Batch ch.state sys.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P.openingProof
        else
          verifyFromTensorM .v6Batch ch.state sys.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P.openingProof) ⊆
        (pcsTraceG G (WireBridgeG.Struct.shardPcsArgsG G m p input shard z0m pins)).map Prod.fst) :
    runQueries G (shardOkPinnedWithM qlog .v6Batch ma sys s beta gamma z0 shard H pinsA P) ⊆
      (verifyShardWithFloorGWithLog G ef m header shard p input lch fch z0m pins).2.map
        Prod.fst := by
  obtain ⟨hfsOk, hpcsOk, hfsSub, hpcsSub⟩ := verifyShardWithFloorGWithLog_decomp G hok
  obtain ⟨-, -, hs2, hq, haccs, -, -, -, -, -, -⟩ := hP
  obtain ⟨-, -, hpost⟩ := WireBridgeG.shardFiatShamirG_bridge G hrel hsh hs2 hq haccs hsz hfsOk
  have hmcQ := runQueries_mainChallengesM_eq_shardFiatShamirGWithLog G hrel hsh hs2 hq haccs hsz
    hfsOk
  unfold shardOkPinnedWithM
  dsimp only
  refine runQueries_ite_false_subset G _ _ fun _ => ?_
  unfold checkAfterChallengesPinnedM
  rw [runQueries_bind, run_mainChallengesM]
  refine List.append_subset.mpr ?_
  · rw [hmcQ]
    exact ⟨map_fst_subset_of_subset hfsSub, runQueries_ite_false_subset G _ _ fun _ =>
      List.Subset.trans (hpcs hpcsOk hpost) (map_fst_subset_of_subset hpcsSub)⟩

/-- Every shard `i` of an accepted `verifyShardsWithFloorGWithLog` run is accepted and has its
entire query trace included in the batch's shard-loop trace. -/
theorem verifyShardsWithFloorGWithLog_mem_at (G : ByteOracleFn) {ef : Nat} {sys : SysKey} :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloorG G ef sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof),
        (shardHeaderListToList headers)[i]? = some h →
        (shardProofListToList proofs)[i]? = some p →
        (verifyShardWithFloorG G ef sys h (shard + i) p input lch fch z0
            (nextPins (restPinsN pinned i))).ok = 1 ∧
          (verifyShardWithFloorGWithLog G ef sys h (shard + i) p input lch fch z0
            (nextPins (restPinsN pinned i))).2 ⊆
            (verifyShardsWithFloorGWithLog G ef sys headers proofs pinned shard input lch fch z0
              acc).2
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hh, _ => by simp [shardHeaderListToList] at hh
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, hp => by simp [shardProofListToList] at hp
  | .cons h0 hrest, .cons p0 prest, pinned, shard, input, lch, fch, z0, acc, hok, i, h, p, hh,
      hp => by
    unfold verifyShardsWithFloorG at hok
    dsimp only at hok
    unfold verifyShardsWithFloorGWithLog
    dsimp only
    have hr1 : (verifyShardWithFloorG G ef sys h0 shard p0 input lch fch z0
        (nextPins pinned)).ok = 1 :=
      (verifyShardWithFloorG_ok01 G _ _ _ _ _ _ _ _ _ _).resolve_left fun h0z => by
        simp [h0z] at hok
    have hrf : ((verifyShardWithFloorG G ef sys h0 shard p0 input lch fch z0
        (nextPins pinned)).ok == 0) = false := by simp [hr1]
    simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hok
    cases i with
    | zero =>
      simp only [shardHeaderListToList, shardProofListToList, List.getElem?_cons_zero,
        Option.some.injEq] at hh hp
      subst hh hp
      simpa only [Nat.add_zero, restPinsN] using ⟨hr1, subset_logBind_left _ _⟩
    | succ i =>
      simp only [shardHeaderListToList, shardProofListToList, List.getElem?_cons_succ] at hh hp
      have ih := verifyShardsWithFloorGWithLog_mem_at G hrest prest (restPins pinned) (shard + 1)
        input lch fch z0 _ hok i h p hh hp
      rw [show shard + 1 + i = shard + (i + 1) by omega] at ih
      refine ⟨ih.1, List.Subset.trans ih.2 ?_⟩
      have hsr := subset_logBind_right
        (verifyShardWithFloorGWithLog G ef sys h0 shard p0 input lch fch z0 (nextPins pinned))
        (fun r => if r.ok == 0 then logPure { ok := 0, lastAcc := extZero }
          else verifyShardsWithFloorGWithLog G ef sys hrest prest (restPins pinned) (shard + 1)
            input lch fch z0 (extAdd acc r.lastAcc))
      rw [(verifyShardWithFloorGWithLog_tracks _ _ _ _ _ _ _ _ _ _).val_eq G] at hsr
      simpa only [hrf, Bool.false_eq_true, ↓reduceIte] using hsr

/-- Decomposes an accepting `verifyBatchWithFloorGWithLog` run into its batch-challenge trace and
its shard-loop trace. -/
theorem verifyBatchWithFloorGWithLog_decomp (G : ByteOracleFn) {ef : Nat} {sys : SysKey}
    {batch : StarkWire.BatchProof} (hok : (verifyBatchWithFloorG G ef sys batch).ok ≠ 0) :
    let bch := batchChallengesG G sys batch.headers batch.messages batch.pinned
    let mAcc := messagesAcc extZero batch.messages bch.lch bch.fch
    shardHeaderListLen batch.headers ≤ 65536 ∧
      bch.ok = 1 ∧
      (verifyShardsWithFloorG G ef sys batch.headers batch.proofs batch.pinned 0
        bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc).ok = 1 ∧
      (batchChallengesGWithLog G sys batch.headers batch.messages batch.pinned).2 ⊆
        (verifyBatchWithFloorGWithLog G ef sys batch).2 ∧
      (verifyShardsWithFloorGWithLog G ef sys batch.headers batch.proofs batch.pinned 0
        bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc).2 ⊆
        (verifyBatchWithFloorGWithLog G ef sys batch).2 := by
  obtain ⟨-, hn65, -, hbch, -, hshs⟩ := WireBridgeG.verifyBatchWithFloorG_parts G hok
  have hok' : (verifyBatchWithFloorGWithLog G ef sys batch).1.ok ≠ 0 := by
    rw [(verifyBatchWithFloorGWithLog_tracks ef sys batch).val_eq G]; exact hok
  have hsub : (verifyBatchWithFloorGWithLog G ef sys batch).2 ⊆
      (verifyBatchWithFloorGWithLog G ef sys batch).2 := List.Subset.refl _
  unfold verifyBatchWithFloorGWithLog at hok' hsub
  dsimp only at hok' hsub
  have hbad : ¬ ({ ok := 0, claims := .nil } : VerifyBatchOut).ok ≠ 0 := by decide
  iterate 10 (obtain ⟨-, hok', hsub⟩ := ite_logPure_step (fun x => x.ok ≠ 0) hbad hok' hsub)
  obtain ⟨-, hok', hbchSub, hsub⟩ := logBind_ite_step_sub (fun x => x.ok ≠ 0)
    ((batchChallengesGWithLog_tracks _ _ _ _).val_eq G) hbad hok' hsub
  obtain ⟨-, -, hshSub⟩ := ite_logPure_step (fun x => x.ok ≠ 0) hbad hok' hsub
  exact ⟨hn65, hbch, hshs, hbchSub, List.Subset.trans (subset_logMap _ _) hshSub⟩

/-- **Batch-level query coverage:** `verifyBatchWithFloorGWithLog` covers every query of
`FixedCheckM.verifyBatchPinnedWithM`, given the two batch buffer bounds and per-shard buffer and
PCS query-coverage obligations on `mirrorShardArgsG`. -/
theorem verifyBatchWithFloorGWithLog_covers_verifyBatchPinnedWithM
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} (G : ByteOracleFn) (ma : Bool) {ef : Nat}
    {k : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {m : SysKey}
    {mb : StarkWire.BatchProof} {pb : PinnedBatch}
    (hpin : m.params.pinning = 1)
    (hkey : ∀ L, v6SeedTagOnto (u64ListOnto m.transcriptLimbs (ofUInt8List L)) =
      ofUInt8List ((v6BatchInit k).input.data.toList ++ (obs3ListBytes (shapeMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hfix : ∀ L, capOnto (optCommitCap m.prepCommit) (ofUInt8List L) =
      ofUInt8List ((obs3ListBytes (fixedMessage sys :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList ++ L))
    (hpbB : PreambleB mb.headers mb.messages) (hrel : PinnedBatchRel mb pb)
    (hfirst : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage sys pb.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : ((challengerOf .v6Batch G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) sys pb).2
      (pinnedMessage pb.pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hok : (verifyBatchWithFloorG G ef m mb).ok ≠ 0)
    (hshBuf : ∀ (i : Nat) (P : Cryptix.CertiFRI.P3.Wire.ShardProof),
      pb.batch.proofs[i]? = some P →
      ((challengerOf .v6Batch G).observeAll
        ((challengerOf .v6Batch G).observe (WireBridgeG.lcOfG G (v6BatchInit k) sys pb).2.2
          (observeNat i))
        (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    (hpcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (shardProofListToList mb.proofs)[i]? = some p → pb.batch.proofs[i]? = some P →
      let a := WireBridgeG.Struct.mirrorShardArgsG G m mb i p
      let ch := mainChallenges (challengerOf .v6Batch G)
        ((WireBridgeG.lcOfG G (v6BatchInit k) sys pb).2.2.observe3 (observeNat i)) P
      let claims := openingClaimsPinned sys P ch.zeta
        (WireBridgeG.zOfG G (v6BatchInit k) sys pb).1 (pb.pinned.getD i #[])
      WireBridgeG.Struct.PcsArgs.AcceptsG G a →
      (∃ o, ChallengerRel { input := a.postZetaInput, output := o } ch.state) →
      runQueries G (if ma then
          verifyFromTensorMultiArityM .v6Batch ch.state sys.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P.openingProof
        else
          verifyFromTensorM .v6Batch ch.state sys.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P.openingProof) ⊆
        (pcsTraceG G a).map Prod.fst) :
    runQueries G (verifyBatchPinnedWithM qlog .v6Batch ma (v6BatchInit k) sys pb) ⊆
      (verifyBatchWithFloorGWithLog G ef m mb).2.map Prod.fst := by
  obtain ⟨hn65, hbch, hshs, hbchSub, hshSub⟩ := verifyBatchWithFloorGWithLog_decomp G hok
  obtain ⟨-, hbeq⟩ := WireBridgeG.batchChallengesG_pinned G hpin hbch
  have hfsOk : (pinnedFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) mb.headers
      mb.messages mb.pinned).ok = 1 := by rwa [← hbeq]
  obtain ⟨-, -, -, hch⟩ := WireBridgeG.pinnedFiatShamirG_bridge G hkey hfix hrel.1.1 hrel.1.2.1
    hpbB hrel.2 hfirst hpinned hfsOk
  rw [← hbeq] at hch
  have hbq := runQueries_pinnedBatch_eq_batchChallengesGWithLog G hpin hkey hfix hrel.1.1
    hrel.1.2.1 hpbB hrel.2 hfirst hpinned hbch
  dsimp only at hbq
  unfold verifyBatchPinnedWithM
  dsimp only
  refine runQueries_ite_false_subset G _ _ fun _ => ?_
  rw [runQueries_bind, run_sampleExtM]
  rw [runQueries_bind, run_lookupChallengesM]
  rw [← List.append_assoc]
  refine List.append_subset.mpr ⟨?_, ?_⟩
  · rw [hbq]
    exact map_fst_subset_of_subset hbchSub
  · refine runQueries_ite_false_subset G _ _ fun _ => ?_
    refine runQueries_allM_map_subset G _ _ fun ⟨⟨H, P⟩, i⟩ hmem => ?_
    have hget := List.mem_zipIdx_iff_getElem?.mp hmem
    dsimp only at hget
    obtain ⟨hi, hgi⟩ := List.getElem?_eq_some_iff.mp hget
    rw [List.getElem_zip] at hgi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgi
    have hm := hi
    rw [List.length_zip, Array.length_toList, Array.length_toList] at hm
    obtain ⟨hi1, hi2⟩ := Nat.lt_min.mp hm
    have hHlen : (shardHeaderListToList mb.headers).length = pb.batch.preamble.headers.size := by
      rw [hrel.1.1.length_eq, Array.length_toList]
    have hPlen : (shardProofListToList mb.proofs).length = pb.batch.proofs.size := by
      rw [hrel.1.2.2.length_eq, Array.length_toList]
    have hih : i < (shardHeaderListToList mb.headers).length := by omega
    have hip : i < (shardProofListToList mb.proofs).length := by omega
    have hpRel : ShardRel (shardProofListToList mb.proofs)[i] pb.batch.proofs[i] := by
      have := LRel.getElem hrel.1.2.2 i hip (by simpa using hi2)
      simpa using this
    obtain ⟨hshOk, hshISub⟩ := verifyShardsWithFloorGWithLog_mem_at G mb.headers mb.proofs
      mb.pinned 0 _ _ _ _ _ (by rw [hshs]; decide) i
      (shardHeaderListToList mb.headers)[i] (shardProofListToList mb.proofs)[i]
      (List.getElem?_eq_getElem hih) (List.getElem?_eq_getElem hip)
    rw [Nat.zero_add] at hshOk hshISub
    have hi32 : i < 2 ^ 32 := by
      have := shardHeaderListLen_eq mb.headers; omega
    have hPget : pb.batch.proofs[i]? = some pb.batch.proofs.toList[i] := by
      rw [Array.getElem?_eq_getElem hi2]; simp
    exact List.Subset.trans
      (verifyShardWithFloorGWithLog_covers_shardOkPinnedWithM (qlog := qlog) G ma
        (H := pb.batch.preamble.headers.toList[i]) (P := pb.batch.proofs.toList[i])
        (pinsA := pb.pinned.getD i #[]) hshOk hpRel hch hi32 (hshBuf i _ hPget)
        (hpcs i _ _ (List.getElem?_eq_getElem hip) hPget))
      (map_fst_subset_of_subset (List.Subset.trans hshISub hshSub))

private theorem runKey_of_decodeKey {b : ByteArray} {k : Key} (hk : decodeKey b = some k) :
    Decoder.run Wire.key b = some k := by
  unfold decodeKey at hk
  split at hk
  · rename_i k' hk'
    split at hk
    · cases hk; exact hk'
    · cases hk
  · cases hk

private theorem verifyBatchBytesCoreGWithLog_decomp (G : ByteOracleFn) {ef : Nat}
    {kb cb pb : ByteList} (hacc : verifyBatchBytesCoreG G ef kb cb pb = 1) :
    (readSystem kb).ok = 1 ∧ (readClaims cb).ok = 1 ∧
      (readBatchProof (readSystem kb).val.params.pinning pb).ok = 1 ∧
      (verifyBatchWithFloorG G ef (readSystem kb).val
        (readBatchProof (readSystem kb).val.params.pinning pb).val).ok ≠ 0 ∧
      (verifyBatchBytesCoreGWithLog G ef kb cb pb).2 =
        (verifyBatchWithFloorGWithLog G ef (readSystem kb).val
          (readBatchProof (readSystem kb).val.params.pinning pb).val).2 := by
  unfold verifyBatchBytesCoreG at hacc
  unfold verifyBatchBytesCoreGWithLog
  dsimp only at hacc ⊢
  by_cases hs : (readSystem kb).ok = 0
  · simp [hs] at hacc
  have hs1 := (readSystem_ok01 kb).resolve_left hs
  simp only [show ((readSystem kb).ok == 0) = false by simp [hs1], Bool.false_eq_true,
    ↓reduceIte] at hacc ⊢
  by_cases hc : (readClaims cb).ok = 0
  · simp [hc] at hacc
  have hc1 := (readClaims_ok01 cb).resolve_left hc
  simp only [show ((readClaims cb).ok == 0) = false by simp [hc1], Bool.false_eq_true,
    ↓reduceIte] at hacc ⊢
  by_cases hb : (readBatchProof (readSystem kb).val.params.pinning pb).ok = 0
  · simp [hb] at hacc
  have hb1 := (readBatchProof_ok01 _ pb).resolve_left hb
  simp only [show ((readBatchProof (readSystem kb).val.params.pinning pb).ok == 0) = false by
      simp [hb1],
    Bool.false_eq_true, ↓reduceIte] at hacc ⊢
  have hv : (verifyBatchWithFloorG G ef (readSystem kb).val
      (readBatchProof (readSystem kb).val.params.pinning pb).val).ok ≠ 0 := by
    intro h0; simp [h0] at hacc
  exact ⟨hs1, hc1, hb1, hv, rfl⟩

/-- **Byte-level core verifier query coverage:** `verifyBatchBytesCoreGWithLog G 1` covers every
query of `FixedCheckM.pinnedBatchCheckQueries qlog P k S G a` for decoded `(k, S, a)`. -/
theorem verifyBatchBytesCoreGWithLog_covers_pinnedBatchCheckQueries
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} (G : ByteOracleFn)
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hpin : k.params.stage1Pinning = true) (ha : decodeBatchPinned pb = some a)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hfirst : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : ((challengerOf .v6Batch G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hshBuf : ∀ (i : Nat) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      a.batch.proofs[i]? = some Q →
      ((challengerOf .v6Batch G).observeAll
        ((challengerOf .v6Batch G).observe (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2
          (observeNat i))
        (secondMessage Q)).input.size ≤ 1024 * 2 ^ 64)
    (hpcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some Q →
      let pa := WireBridgeG.Struct.mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p
      let ch := mainChallenges (challengerOf .v6Batch G)
        ((WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2.observe3 (observeNat i)) Q
      let claims := openingClaimsPinned S Q ch.zeta
        (WireBridgeG.zOfG G (v6BatchInit k) S a).1 (a.pinned.getD i #[])
      WireBridgeG.Struct.PcsArgs.AcceptsG G pa →
      (∃ o, ChallengerRel { input := pa.postZetaInput, output := o } ch.state) →
      runQueries G (if P.multiArity then
          verifyFromTensorMultiArityM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof
        else
          verifyFromTensorM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof) ⊆
        (pcsTraceG G pa).map Prod.fst) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
        (ofBytes pb.data.toList)).2.map Prod.fst := by
  obtain ⟨hs1, -, hb1, hv, htrEq⟩ := verifyBatchBytesCoreGWithLog_decomp G hacc
  obtain ⟨hpRel, -, hcm, -⟩ := readSystem_decodeKey kb hk hs1
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hpRel.2.2.2.2.2.2.2, hpin]; rfl
  rw [hp1] at hb1 hv htrEq
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := fun c hc => by
    have h := readSystem_trailer (ofBytes kb.data.toList) hs1
    rw [hc] at h
    exact rankedCount_of_trailerOk h
  have hcan := WireBridgeG.Struct.verifyBatchG_batchCanonical G htr hv
  obtain ⟨a', ha', hrelB⟩ := readBatchProof_decodeBatchPinned pb hb1 hcan
  rw [ha] at ha'
  cases ha'
  rw [htrEq]
  unfold pinnedBatchCheckQueries pinnedBatchCheckWithM
  refine runQueries_ite_false_subset G _ _ fun _ => ?_
  exact verifyBatchWithFloorGWithLog_covers_verifyBatchPinnedWithM G P.multiArity hp1
    (readSystem_transcript kb (runKey_of_decodeKey hk) hs1 (pinnedSystem_spec hS).1)
    (onto_fixed hcm hS) (readBatchProof_preambleB 1 _ hb1) hrelB hfirst hpinned hv hshBuf hpcs

/-- **Root verifier query coverage:** `verifyRootBytesWithFloorGWithLog G 1` covers every query of
`FixedCheckM.pinnedBatchCheckWeakQueries`. -/
theorem verifyRootBytesWithFloorGWithLog_covers_pinnedBatchCheckWeakQueries (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hpin : k.params.stage1Pinning = true) (ha : decodeBatchPinned pb = some a)
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hfirst : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : ((challengerOf .v6Batch G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hshBuf : ∀ (i : Nat) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      a.batch.proofs[i]? = some Q →
      ((challengerOf .v6Batch G).observeAll
        ((challengerOf .v6Batch G).observe (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2
          (observeNat i))
        (secondMessage Q)).input.size ≤ 1024 * 2 ^ 64)
    (hpcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some Q →
      let pa := WireBridgeG.Struct.mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p
      let ch := mainChallenges (challengerOf .v6Batch G)
        ((WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2.observe3 (observeNat i)) Q
      let claims := openingClaimsPinned S Q ch.zeta
        (WireBridgeG.zOfG G (v6BatchInit k) S a).1 (a.pinned.getD i #[])
      WireBridgeG.Struct.PcsArgs.AcceptsG G pa →
      (∃ o, ChallengerRel { input := pa.postZetaInput, output := o } ch.state) →
      runQueries G (if P.multiArity then
          verifyFromTensorMultiArityM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof
        else
          verifyFromTensorM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof) ⊆
        (pcsTraceG G pa).map Prod.fst) :
    pinnedBatchCheckWeakQueries P k S G a ⊆
      (verifyRootBytesWithFloorGWithLog G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst := by
  unfold verifyRootBytesWithFloorG at hacc
  unfold verifyRootBytesWithFloorGWithLog
  dsimp only at hacc ⊢
  by_cases h1 : (r0 != 0 || r1 != 0 || r2 != 0 || r3 != 0 ||
      r4 != 0 || r5 != 0 || r6 != 0 || r7 != 0) = true
  · simp [h1] at hacc
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
  by_cases h2 : ((computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w0 != s0 ||
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w1 != s1 ||
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w2 != s2 ||
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w3 != s3 ||
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w4 != s4 ||
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w5 != s5 ||
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w6 != s6 ||
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w7 != s7) = true
  · simp [h2] at hacc
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
  exact verifyBatchBytesCoreGWithLog_covers_pinnedBatchCheckQueries G hk hS hpin ha hacc hfirst
    hpinned hshBuf hpcs

/-- **Child-verifier query coverage:** `aggrVerifyChildBytesGWithLog` covers every query of
`FixedCheckM.pinnedBatchCheckWeakQueries`. -/
theorem aggrVerifyChildBytesGWithLog_covers_pinnedBatchCheckWeakQueries (G : ByteOracleFn)
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words}
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hpin : k.params.stage1Pinning = true) (ha : decodeBatchPinned pb = some a)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hfirst : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : ((challengerOf .v6Batch G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hshBuf : ∀ (i : Nat) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      a.batch.proofs[i]? = some Q →
      ((challengerOf .v6Batch G).observeAll
        ((challengerOf .v6Batch G).observe (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2
          (observeNat i))
        (secondMessage Q)).input.size ≤ 1024 * 2 ^ 64)
    (hpcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some Q →
      let pa := WireBridgeG.Struct.mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p
      let ch := mainChallenges (challengerOf .v6Batch G)
        ((WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2.observe3 (observeNat i)) Q
      let claims := openingClaimsPinned S Q ch.zeta
        (WireBridgeG.zOfG G (v6BatchInit k) S a).1 (a.pinned.getD i #[])
      WireBridgeG.Struct.PcsArgs.AcceptsG G pa →
      (∃ o, ChallengerRel { input := pa.postZetaInput, output := o } ch.state) →
      runQueries G (if P.multiArity then
          verifyFromTensorMultiArityM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof
        else
          verifyFromTensorM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof) ⊆
        (pcsTraceG G pa).map Prod.fst) :
    pinnedBatchCheckWeakQueries P k S G a ⊆
      (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst := by
  unfold aggrVerifyChildBytesG at hacc
  unfold aggrVerifyChildBytesGWithLog
  dsimp only at hacc ⊢
  by_cases h1 : (digestWordsEqNat (packDigest (blake3HashBytes (ofBytes kb.data.toList)))
      (if kind == 0 then ixvmVkDigest else selfVkDigest) == 0) = true
  · simp only [h1, ↓reduceIte] at hacc; cases hacc
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
  exact verifyBatchBytesCoreGWithLog_covers_pinnedBatchCheckQueries G hk hS hpin ha hacc hfirst
    hpinned hshBuf hpcs

/-- **Zero-fresh-query completeness of `pinnedBatchCheckWeakM` from `aggrVerifyChildBytesG`:**
snaps `aggrVerifyChildBytesGWithLog_covers_pinnedBatchCheckWeakQueries` directly into
`CallsLogBase.pinnedBatchCheckWeakM_complete_of_aggrChildTrace`. -/
theorem pinnedBatchCheckWeakM_complete_of_aggrVerifyChildBytesG (G : ByteOracleFn)
    {l : Log ByteAns} {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words}
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hpin : k.params.stage1Pinning = true) (ha : decodeBatchPinned pb = some a)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hfirst : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : ((challengerOf .v6Batch G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hshBuf : ∀ (i : Nat) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      a.batch.proofs[i]? = some Q →
      ((challengerOf .v6Batch G).observeAll
        ((challengerOf .v6Batch G).observe (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2
          (observeNat i))
        (secondMessage Q)).input.size ≤ 1024 * 2 ^ 64)
    (hpcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some Q →
      let pa := WireBridgeG.Struct.mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p
      let ch := mainChallenges (challengerOf .v6Batch G)
        ((WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2.observe3 (observeNat i)) Q
      let claims := openingClaimsPinned S Q ch.zeta
        (WireBridgeG.zOfG G (v6BatchInit k) S a).1 (a.pinned.getD i #[])
      WireBridgeG.Struct.PcsArgs.AcceptsG G pa →
      (∃ o, ChallengerRel { input := pa.postZetaInput, output := o } ch.state) →
      runQueries G (if P.multiArity then
          verifyFromTensorMultiArityM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof
        else
          verifyFromTensorM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof) ⊆
        (pcsTraceG G pa).map Prod.fst)
    (hlogged : CallsLogged
      (oracleTraceToLog (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l)
    (hweak : P.pinnedBatchCheckWeakOf k S G a = true) :
    Outcome (pinnedBatchCheckWeakM P k S a) l true l :=
  pinnedBatchCheckWeakM_complete_of_aggrChildTrace hlogged
    (subset_map_fst_iff.mp (aggrVerifyChildBytesGWithLog_covers_pinnedBatchCheckWeakQueries G
      hk hS hpin ha hacc hfirst hpinned hshBuf hpcs))
    hweak

/-! ## Section 5: Axiom Audits -/

/-- info: 'CallsLogBridge.runQueries_pinnedFiatShamir_eq_pinnedFiatShamirGWithLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBridge.runQueries_pinnedFiatShamir_eq_pinnedFiatShamirGWithLog

/-- info: 'CallsLogBridge.mmcsVerifyMultiGWithLog_covers_prunedMmcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBridge.mmcsVerifyMultiGWithLog_covers_prunedMmcs

/-- info: 'CallsLogBridge.mmcsVerifyMultiGWithLog_covers_prunedMmcs_ext3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBridge.mmcsVerifyMultiGWithLog_covers_prunedMmcs_ext3

/-- info: 'CallsLogBridge.verifyCommitMultiGWithLog_covers_commitChecksMultiM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBridge.verifyCommitMultiGWithLog_covers_commitChecksMultiM

/-- info: 'CallsLogBridge.aggrVerifyChildBytesGWithLog_covers_pinnedBatchCheckWeakQueries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBridge.aggrVerifyChildBytesGWithLog_covers_pinnedBatchCheckWeakQueries

/-- info: 'CallsLogBridge.pinnedBatchCheckWeakM_complete_of_aggrVerifyChildBytesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBridge.pinnedBatchCheckWeakM_complete_of_aggrVerifyChildBytesG

end CallsLogBridge

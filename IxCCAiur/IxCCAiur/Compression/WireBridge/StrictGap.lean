import IxCCAiur.Compression.WireBridge.Row11BufferBound
import IxCCAiur.Compression.WireBridge.ChildWeak
import IxCCAiur.Compression.WireBridge.NativeRootConsumer
import Ix.Cert.Aggr.MultiStarkAggrPcd
import IxCCAiur.IxVM.CompiledEndToEnd
import IxCCAiur.IxVM.CompiledDriverBridge
import CryptixProofs.CertiFRI.P3.ChallengerUniform
import CryptixProofs.CertiFRI.P3.HonestRunIdealSample
import CryptixProofs.CertiFRI.P3.BitsDischarge
import CryptixProofs.CertiFRI.Theory.Oracle.BadEvent

/-! # Quantitative `SampleBound 64/256` & `verifyBatchBytesPinnedWeak` Strict-Gap Closure
(`WireBridge.StrictGap`)

Quantifies the remaining classical ROM rejection-sampling gap (`SampleBound 64` / `SampleBound 256`,
Row 12 of `docs/deployed-verifier-gaps.md`) and composes:
1. `WireBridge.Row11BufferBound` (all 4 Row-11 BLAKE3 challenger-buffer bounds from wire sizes
   `≤ 2^64`, `MAX_BATCH_ROWS = 2^39`, and single-trace `logDegree ≤ 30`),
2. `WireBridge.ChildWeak` (Rows 5 & 13 unconditional, `restDerivedBQ (fun _ => 0)` discharged),
3. `Ix.Cert.Aggr.MultiStarkAggrPcd` §§7–8 (`Pinned.verifyBatchBytesPinnedWeak` 123-bit PCD), and
4. `IxCCAiur.IxVM.{CompiledEndToEnd,CompiledDriverBridge}` (certified compiled-IxVM leaves)

into concrete end-to-end **weak-mirror-free**, **explicitly-ROM-quantified** compiled-IxVM
aggregation theorems (both `MultiStark.aggregateProgram` and
`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure`) whose every remaining ROM failure term
is an explicit rational/real additive bound strictly absorbed inside the 123-bit budget
`work / 2^123 + ∑ k : Fin d, κ k Q`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1300
set_option maxRecDepth 4000

namespace WireBridge.StrictGap

attribute [local irreducible] npowRec

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ChallengerUniform Cryptix.CertiFRI.P3.DigestWords
open Cryptix.CertiFRI.P3.HonestRunOracle Cryptix.CertiFRI.P3.HonestRunC Cryptix.CertiFRI.P3.HonestRunBound
open Cryptix.CertiFRI.P3.HonestRunIdeal Cryptix.CertiFRI.P3.TightBound
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)

/-! ## Section 1: Exact Goldilocks Rejection-Sampling Failure Bounds (`SampleBound 64` & `256`) -/

/-- Exact rational per-word rejection probability for Goldilocks (`p = 2^64 - 2^32 + 1`):
`(2^64 - p) / 2^64 = (2^32 - 1) / 2^64`. -/
def goldilocksRejectRateQ : ℚ := (2 ^ 32 - 1 : ℚ) / 2 ^ 64

/-- Exact rational per-draw rejection-sampling failure probability at fuel `n`:
`((2^32 - 1) / 2^64)^n`. -/
def sampleBoundFailQ (fuel : ℕ) : ℚ := goldilocksRejectRateQ ^ fuel

/-- Exact rational per-draw failure probability for mirror strict fuel `SampleBound 64`. -/
abbrev sampleBoundFail64Q : ℚ := sampleBoundFailQ 64

/-- Exact rational per-draw failure probability for CertiFRI fuel `SampleBound 256`. -/
abbrev sampleBoundFail256Q : ℚ := sampleBoundFailQ 256

theorem rejectRate_eq_cast_Q :
    ChallengerUniform.rejectRate = (goldilocksRejectRateQ : ℝ) := by
  unfold ChallengerUniform.rejectRate goldilocksRejectRateQ
  push_cast
  rfl

theorem rejectProb_eq_cast_sampleBoundFailQ (n : ℕ) :
    ChallengerUniform.rejectProb n = (sampleBoundFailQ n : ℝ) := by
  rw [rejectProb_eq, sampleBoundFailQ, rejectRate_eq_cast_Q]
  push_cast
  rfl

theorem rejectProb_eq_goldilocks (n : ℕ) :
    ChallengerUniform.rejectProb n =
      ((2 ^ 64 - (Goldilocks.order : ℝ)) / 2 ^ 64) ^ n := by
  rw [rejectProb_eq, rejectRate, order_real]
  congr 1
  ring

theorem rejectRate_lt_inv_two_pow_32 :
    ChallengerUniform.rejectRate < 1 / (2 : ℝ) ^ 32 := by
  rw [rejectRate, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num

theorem rejectRate_le_inv_two_pow_32 :
    ChallengerUniform.rejectRate ≤ 1 / (2 : ℝ) ^ 32 :=
  le_of_lt rejectRate_lt_inv_two_pow_32

theorem rejectRate_nonneg : 0 ≤ ChallengerUniform.rejectRate := by
  rw [rejectRate]; positivity

/-- For any positive fuel `n`, `rejectProb n < 1 / 2^(32 * n)`. -/
theorem rejectProb_lt_two_pow {n : ℕ} (hn : 0 < n) :
    ChallengerUniform.rejectProb n < 1 / (2 : ℝ) ^ (32 * n) := by
  rw [rejectProb_eq]
  have h1 : ChallengerUniform.rejectRate ^ n < (1 / (2 : ℝ) ^ 32) ^ n :=
    pow_lt_pow_left₀ rejectRate_lt_inv_two_pow_32 rejectRate_nonneg (Nat.ne_of_gt hn)
  refine h1.trans_eq ?_
  rw [one_div_pow, ← pow_mul]

/-- For every fuel `n`, `rejectProb n ≤ 1 / 2^(32 * n)`. -/
theorem rejectProb_le_two_pow (n : ℕ) :
    ChallengerUniform.rejectProb n ≤ 1 / (2 : ℝ) ^ (32 * n) := by
  cases n with
  | zero => simp [rejectProb]
  | succ k => exact le_of_lt (rejectProb_lt_two_pow (Nat.succ_pos k))

/-- **Exact `SampleBound 64` per-draw failure bound:**
`rejectProb 64 = ((2^32 - 1) / 2^64)^64 < (1 / 2^32)^64 = 1 / 2^2048`. -/
theorem sampleBound64_perDraw_exact :
    ChallengerUniform.rejectProb 64 = ((2 ^ 32 - 1 : ℝ) / 2 ^ 64) ^ 64 ∧
      ChallengerUniform.rejectProb 64 < (1 / (2 : ℝ) ^ 32) ^ 64 ∧
      ChallengerUniform.rejectProb 64 < 1 / (2 : ℝ) ^ 2048 := by
  refine ⟨by rw [rejectProb_eq, rejectRate], ?_, ?_⟩
  · rw [rejectProb_eq]
    exact pow_lt_pow_left₀ rejectRate_lt_inv_two_pow_32 rejectRate_nonneg (by decide)
  · simpa using rejectProb_lt_two_pow (n := 64) (by decide)

/-- **Exact `SampleBound 256` per-draw failure bound (CertiFRI `rejectionFuel = 256`):**
`rejectProb 256 = ((2^32 - 1) / 2^64)^256 < (1 / 2^32)^256 = 1 / 2^8192`. -/
theorem sampleBound256_perDraw_exact :
    ChallengerUniform.rejectProb ChallengerState.rejectionFuel =
        ((2 ^ 32 - 1 : ℝ) / 2 ^ 64) ^ 256 ∧
      ChallengerUniform.rejectProb ChallengerState.rejectionFuel < (1 / (2 : ℝ) ^ 32) ^ 256 ∧
      ChallengerUniform.rejectProb ChallengerState.rejectionFuel < 1 / (2 : ℝ) ^ 8192 := by
  refine ⟨by rw [rejectProb_eq, rejectionFuel_eq, rejectRate], rejectProb_rejectionFuel_lt, ?_⟩
  simpa [rejectionFuel_eq] using rejectProb_lt_two_pow (n := 256) (by decide)

/-- Exact rational strict bound for `SampleBound 64`: `sampleBoundFail64Q < 1 / 2^2048`. -/
theorem sampleBoundFail64Q_lt : sampleBoundFail64Q < 1 / (2 : ℚ) ^ 2048 := by
  have hr : ((sampleBoundFail64Q : ℚ) : ℝ) < ((1 / (2 : ℚ) ^ 2048 : ℚ) : ℝ) := by
    rw [← rejectProb_eq_cast_sampleBoundFailQ 64, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
      Rat.cast_ofNat]
    exact sampleBound64_perDraw_exact.2.2
  exact Rat.cast_lt.mp hr

/-- Exact rational strict bound for `SampleBound 256`: `sampleBoundFail256Q < 1 / 2^8192`. -/
theorem sampleBoundFail256Q_lt : sampleBoundFail256Q < 1 / (2 : ℚ) ^ 8192 := by
  have hr : ((sampleBoundFail256Q : ℚ) : ℝ) < ((1 / (2 : ℚ) ^ 8192 : ℚ) : ℝ) := by
    rw [← rejectProb_eq_cast_sampleBoundFailQ 256, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
      Rat.cast_ofNat]
    simpa [rejectionFuel_eq] using sampleBound256_perDraw_exact.2.2
  exact Rat.cast_lt.mp hr

/-- Per-draw cubic-extension (`ext3`) failure bound at `SampleBound 64`: `< 3 / 2^2048`. -/
theorem ext3_sampleBound64_perDraw_lt :
    3 * ChallengerUniform.rejectProb 64 < 3 / (2 : ℝ) ^ 2048 := by
  have h := sampleBound64_perDraw_exact.2.2
  rw [← mul_one_div]
  exact mul_lt_mul_of_pos_left h (by norm_num)

/-- Per-draw cubic-extension (`ext3`) failure bound at `SampleBound 256`: `< 3 / 2^8192`. -/
theorem ext3_sampleBound256_perDraw_lt :
    3 * ChallengerUniform.rejectProb ChallengerState.rejectionFuel < 3 / (2 : ℝ) ^ 8192 := by
  have h := sampleBound256_perDraw_exact.2.2
  rw [← mul_one_div]
  exact mul_lt_mul_of_pos_left h (by norm_num)

/-! ## Section 2: `ByteAns` ROM Lifting — Exact `Q`-Draw Union Bounds (`64` & `256`) -/

/-- Fuel-parameterized cubic-extension rejection sampler in CertiFRI's `ByteAns` ROM
(generalizing `HonestRunC.sampleExt3OptC` from fixed `256` to arbitrary `fuel`). -/
def sampleExt3OptFuelC (fuel : ℕ) (s : ChallengerState) :
    OracleComp ByteAns (Option (GoldilocksExt3 × ChallengerState)) :=
  (sampleBaseWithC fuel s).bind fun
    | none => .pure none
    | some (c0, s1) => (sampleBaseWithC fuel s1).bind fun
      | none => .pure none
      | some (c1, s2) => (sampleBaseWithC fuel s2).bind fun
        | none => .pure none
        | some (c2, s3) => .pure (some (⟨c0, c1, c2⟩, s3))

theorem sampleExt3OptFuelC_eq_exec (fuel : ℕ) (s : ChallengerState) (hs : s.exhausted = false) :
    sampleExt3OptFuelC fuel s = (exec (ext3Rd fuel) s).bind fun r => .pure (cv3o r) := by
  unfold sampleExt3OptFuelC ext3Rd
  rw [exec_bind, sampleBaseWithC_eq_exec fuel s hs, bind_assoc, bind_assoc]
  refine bind_congr_leaves (leaves_exec _ hs) fun r hr => ?_
  rcases r with ⟨_ | c0, s1⟩
  · rfl
  simp only [pure_bind]
  show (sampleBaseWithC fuel s1).bind _ = (exec ((rejRd fuel).bind _) s1).bind _
  rw [exec_bind, sampleBaseWithC_eq_exec fuel s1 hr, bind_assoc, bind_assoc]
  refine bind_congr_leaves (leaves_exec _ hr) fun r hr => ?_
  rcases r with ⟨_ | c1, s2⟩
  · rfl
  simp only [pure_bind]
  show (sampleBaseWithC fuel s2).bind _ = (exec ((rejRd fuel).bind _) s2).bind _
  rw [exec_bind, sampleBaseWithC_eq_exec fuel s2 hr, bind_assoc, bind_assoc]
  refine bind_congr_leaves (leaves_exec _ hr) fun r _ => ?_
  rcases r with ⟨_ | c2, s3⟩ <;> rfl

theorem queryBound_sampleExt3OptFuelC (fuel : ℕ) (s : ChallengerState) :
    (sampleExt3OptFuelC fuel s).QueryBound (24 * fuel) := by
  unfold sampleExt3OptFuelC
  have hq : 8 * fuel + (8 * fuel + (8 * fuel + 0)) ≤ 24 * fuel := by omega
  refine (QueryBound.bind (m := 8 * fuel + (8 * fuel + 0)) (queryBound_sampleBaseWithC fuel s)
    fun r => ?_).mono hq
  rcases r with _ | ⟨c0, s1⟩
  · exact queryBound_pure _ _
  · refine QueryBound.bind (m := 8 * fuel + 0) (queryBound_sampleBaseWithC fuel s1) fun r => ?_
    rcases r with _ | ⟨c1, s2⟩
    · exact queryBound_pure _ _
    · refine QueryBound.bind (m := 0) (queryBound_sampleBaseWithC fuel s2) fun r => ?_
      rcases r with _ | ⟨c2, s3⟩
      · exact queryBound_pure _ _
      · exact queryBound_pure _ _

/-- **Single base draw in `ByteAns` ROM (without transcript collision):**
from any fresh empty-output state `s`, `sampleBaseWithC fuel s` fails with probability at most
`rejectProb fuel` (`< 2^-2048` at `fuel = 64`, `< 2^-8192` at `fuel = 256`). -/
theorem prob_sampleBaseWithC_none_noColl (fuel : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (hs : s.exhausted = false) (ho : s.output = []) (hfr : Fr l s) :
    prob (fun r l' => r = none ∧ ¬ HasBad badQ l') (sampleBaseWithC fuel s) l ≤
      ChallengerUniform.rejectProb fuel := by
  classical
  rw [sampleBaseWithC_eq_exec fuel s hs]
  have h1 :
      prob (fun r l' => r = none ∧ ¬ HasBad badQ l')
          ((exec (rejRd fuel) s).bind fun r => .pure (cv1 r)) l =
        prob (fun r l' => r.1 = none ∧ ¬ HasBad badQ l') (exec (rejRd fuel) s) l := by
    rw [prob_bind]
    unfold prob
    refine expect_congr_of_outcome fun r l' _ => ?_
    rw [expect_pure]
    rcases r with ⟨_ | a, s'⟩ <;> simp [cv1]
  rw [h1]
  have h2 := execFreshBound (fun o : Option Goldilocks => o = none) (rejRd fuel) s [] l
    (.inl ⟨ho, rfl⟩) hfr
  rw [feed_nil, eW_rejRd] at h2
  refine h2.trans (le_of_eq ?_)
  simp [Finset.sum_const_zero]

/-- **Single cubic-extension draw in `ByteAns` ROM (without transcript collision):**
from any fresh empty-output state `s`, `sampleExt3OptFuelC fuel s` fails with probability at most
`3 * rejectProb fuel`. -/
theorem prob_sampleExt3OptFuelC_none_noColl (fuel : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (hs : s.exhausted = false) (ho : s.output = []) (hfr : Fr l s) :
    prob (fun r l' => r = none ∧ ¬ HasBad badQ l') (sampleExt3OptFuelC fuel s) l ≤
      3 * ChallengerUniform.rejectProb fuel := by
  classical
  rw [sampleExt3OptFuelC_eq_exec fuel s hs]
  have h1 :
      prob (fun r l' => r = none ∧ ¬ HasBad badQ l')
          ((exec (ext3Rd fuel) s).bind fun r => .pure (cv3o r)) l =
        prob (fun r l' => r.1 = none ∧ ¬ HasBad badQ l') (exec (ext3Rd fuel) s) l := by
    rw [prob_bind]
    unfold prob
    refine expect_congr_of_outcome fun r l' _ => ?_
    rw [expect_pure]
    rcases r with ⟨_ | a, s'⟩ <;> simp [cv3o]
  rw [h1]
  have h2 := execFreshBound (fun o : Option GoldilocksExt3 => o = none) (ext3Rd fuel) s [] l
    (.inl ⟨ho, rfl⟩) hfr
  rw [feed_nil] at h2
  have h3 := eW_ext3Rd_le
    (fun o : Option GoldilocksExt3 => @ite ℝ (o = none) (Classical.propDecidable _) 1 0)
    (fun _ => by simp) (by simp) (by simp) fuel
  refine h2.trans (h3.trans (le_of_eq ?_))
  simp [Finset.sum_const_zero]

/-- Sequential `Q`-draw base-element sampling experiment in `ByteAns` ROM: absorbs a tag observation
between draws so each draw starts from a fresh empty-output transcript state, returning `true` iff
at least one of the `Q` draws exhausts `fuel`. -/
def baseDrawsC (fuel : ℕ) : ℕ → ChallengerState → OracleComp ByteAns Bool
  | 0, _ => .pure false
  | q + 1, s =>
    (sampleBaseWithC fuel s).bind fun
      | none => .pure true
      | some (a, s') => baseDrawsC fuel q (ChallengerState.observe3 s' (.base a))

/-- Sequential `Q`-draw cubic-extension sampling experiment in `ByteAns` ROM: absorbs the sampled
extension element between draws so each draw starts from a fresh empty-output state, returning
`true` iff at least one of the `Q` draws exhausts `fuel`. -/
def ext3DrawsC (fuel : ℕ) : ℕ → ChallengerState → OracleComp ByteAns Bool
  | 0, _ => .pure false
  | q + 1, s =>
    (sampleExt3OptFuelC fuel s).bind fun
      | none => .pure true
      | some (e, s') => ext3DrawsC fuel q (ChallengerState.observe3 s' (.ext e))

theorem queryBound_baseDrawsC (fuel : ℕ) :
    ∀ (Q : ℕ) (s : ChallengerState), (baseDrawsC fuel Q s).QueryBound (8 * fuel * Q)
  | 0, _ => queryBound_pure _ _
  | q + 1, s => by
    unfold baseDrawsC
    have hle : 8 * fuel + 8 * fuel * q ≤ 8 * fuel * (q + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    refine (QueryBound.bind (queryBound_sampleBaseWithC fuel s) fun r => ?_).mono hle
    rcases r with _ | ⟨a, s'⟩
    · exact queryBound_pure _ _
    · exact queryBound_baseDrawsC fuel q _

theorem queryBound_ext3DrawsC (fuel : ℕ) :
    ∀ (Q : ℕ) (s : ChallengerState), (ext3DrawsC fuel Q s).QueryBound (24 * fuel * Q)
  | 0, _ => queryBound_pure _ _
  | q + 1, s => by
    unfold ext3DrawsC
    have hle : 24 * fuel + 24 * fuel * q ≤ 24 * fuel * (q + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    refine (QueryBound.bind (queryBound_sampleExt3OptFuelC fuel s) fun r => ?_).mono hle
    rcases r with _ | ⟨e, s'⟩
    · exact queryBound_pure _ _
    · exact queryBound_ext3DrawsC fuel q _

private theorem hasBad_of_prefix {bad : Log ByteAns → (x : DomainSep.KeyedInput) → ByteAns x → Prop}
    {l l' : Log ByteAns} (h : HasBad bad l) (hp : l <+: l') : HasBad bad l' :=
  HasBadFrom.of_prefix h hp

/-- **`Q`-draw union bound in `ByteAns` ROM (base draws, no collision):**
`Q` sequential base transcript draws at fuel `fuel` exhaust their fuel with probability at most
`Q * rejectProb fuel`. -/
theorem prob_baseDrawsC_noColl (fuel : ℕ) :
    ∀ (Q : ℕ) {s : ChallengerState} {l : Log ByteAns},
      s.exhausted = false → s.output = [] → Fr l s →
      prob (fun failed l' => failed = true ∧ ¬ HasBad badQ l') (baseDrawsC fuel Q s) l ≤
        (Q : ℝ) * ChallengerUniform.rejectProb fuel
  | 0, s, l, _, _, _ => by
    classical
    rw [baseDrawsC, prob_pure]
    simp
  | q + 1, s, l, hs, ho, hfr => by
    classical
    unfold baseDrawsC
    rw [prob_bind]
    let cont : Option (Goldilocks × ChallengerState) → OracleComp ByteAns Bool := fun r =>
      match r with
      | none => .pure true
      | some (a, s') => baseDrawsC fuel q (ChallengerState.observe3 s' (.base a))
    have hstep :
        expect (fun r l' => prob (fun failed l'' => failed = true ∧ ¬ HasBad badQ l'') (cont r) l')
          (sampleBaseWithC fuel s) l ≤
        expect (fun r l' =>
          (if r = none ∧ ¬ HasBad badQ l' then (1 : ℝ) else 0) +
            (q : ℝ) * ChallengerUniform.rejectProb fuel)
          (sampleBaseWithC fuel s) l := by
      refine expect_mono_of_outcome fun r l' hout => ?_
      have hnn : 0 ≤ (q : ℝ) * ChallengerUniform.rejectProb fuel :=
        mul_nonneg (Nat.cast_nonneg _) (rejectProb_nonneg fuel)
      by_cases hcoll : HasBad badQ l'
      · have hzero :
            prob (fun failed l'' => failed = true ∧ ¬ HasBad badQ l'') (cont r) l' = 0 :=
          prob_eq_zero_of_outcome fun _ _ hx hE => hE.2 (hasBad_of_prefix hcoll hx.prefix)
        rw [hzero]
        split_ifs <;> linarith
      · rcases r with _ | ⟨a, s'⟩
        · change prob (fun failed l'' => failed = true ∧ ¬ HasBad badQ l'') (.pure true) l' ≤ _
          rw [prob_pure]
          simp [hcoll, hnn]
        · simp only [reduceCtorEq, false_and, ↓reduceIte, zero_add]
          rw [sampleBaseWithC_eq_exec fuel s hs] at hout
          obtain ⟨⟨o, s₁⟩, l₁, hr, hpure⟩ := outcome_bind.mp hout
          obtain ⟨hcv, rfl⟩ := outcome_pure.mp hpure
          rcases o with _ | a'
          · simp [cv1] at hcv
          · simp only [cv1, Option.some.injEq, Prod.mk.injEq] at hcv
            obtain ⟨rfl, rfl⟩ := hcv
            obtain ⟨_, hfr', -, -, hex'⟩ := exec_keeps (fun _ => False) (rejRd fuel) s l
              (some a) s' l' hr hcoll (pendOk_of_output_nil ho) hfr (fun _ h => h.elim)
            have hfrObs : Fr l' (ChallengerState.observe3 s' (.base a)) := by
              have h := fr_observeAll3 hfr' [.base a]
              simpa [observeAll3] using h
            exact prob_baseDrawsC_noColl fuel q (by rw [observe3_exhausted]; exact hex' hs)
              (observe3_output s' (.base a)) hfrObs
    refine hstep.trans ?_
    rw [expect_add, expect_const]
    have hfirst := prob_sampleBaseWithC_none_noColl fuel hs ho hfr
    have hfirstEq :
        expect (fun r l' => if r = none ∧ ¬ HasBad badQ l' then (1 : ℝ) else 0)
            (sampleBaseWithC fuel s) l =
          prob (fun r l' => r = none ∧ ¬ HasBad badQ l') (sampleBaseWithC fuel s) l := by
      unfold prob
      refine expect_congr_of_outcome fun r l' _ => ?_
      by_cases h : r = none ∧ ¬ HasBad badQ l' <;> simp [h]
    rw [hfirstEq]
    have hcast : ((q + 1 : ℕ) : ℝ) * ChallengerUniform.rejectProb fuel =
        ChallengerUniform.rejectProb fuel + (q : ℝ) * ChallengerUniform.rejectProb fuel := by
      push_cast; ring
    rw [hcast]
    exact add_le_add hfirst le_rfl

/-- **`Q`-draw union bound in `ByteAns` ROM (cubic-extension draws, no collision):**
`Q` sequential `ext3` transcript draws at fuel `fuel` exhaust their fuel with probability at most
`3 * Q * rejectProb fuel`. -/
theorem prob_ext3DrawsC_noColl (fuel : ℕ) :
    ∀ (Q : ℕ) {s : ChallengerState} {l : Log ByteAns},
      s.exhausted = false → s.output = [] → Fr l s →
      prob (fun failed l' => failed = true ∧ ¬ HasBad badQ l') (ext3DrawsC fuel Q s) l ≤
        3 * (Q : ℝ) * ChallengerUniform.rejectProb fuel
  | 0, s, l, _, _, _ => by
    classical
    rw [ext3DrawsC, prob_pure]
    simp
  | q + 1, s, l, hs, ho, hfr => by
    classical
    unfold ext3DrawsC
    rw [prob_bind]
    let cont : Option (GoldilocksExt3 × ChallengerState) → OracleComp ByteAns Bool := fun r =>
      match r with
      | none => .pure true
      | some (e, s') => ext3DrawsC fuel q (ChallengerState.observe3 s' (.ext e))
    have hstep :
        expect (fun r l' => prob (fun failed l'' => failed = true ∧ ¬ HasBad badQ l'') (cont r) l')
          (sampleExt3OptFuelC fuel s) l ≤
        expect (fun r l' =>
          (if r = none ∧ ¬ HasBad badQ l' then (1 : ℝ) else 0) +
            3 * (q : ℝ) * ChallengerUniform.rejectProb fuel)
          (sampleExt3OptFuelC fuel s) l := by
      refine expect_mono_of_outcome fun r l' hout => ?_
      have hnn : 0 ≤ 3 * (q : ℝ) * ChallengerUniform.rejectProb fuel := by
        have := rejectProb_nonneg fuel; positivity
      by_cases hcoll : HasBad badQ l'
      · have hzero :
            prob (fun failed l'' => failed = true ∧ ¬ HasBad badQ l'') (cont r) l' = 0 :=
          prob_eq_zero_of_outcome fun _ _ hx hE => hE.2 (hasBad_of_prefix hcoll hx.prefix)
        rw [hzero]
        split_ifs <;> linarith
      · rcases r with _ | ⟨e, s'⟩
        · change prob (fun failed l'' => failed = true ∧ ¬ HasBad badQ l'') (.pure true) l' ≤ _
          rw [prob_pure]
          simp [hcoll, hnn]
        · simp only [reduceCtorEq, false_and, ↓reduceIte, zero_add]
          rw [sampleExt3OptFuelC_eq_exec fuel s hs] at hout
          obtain ⟨⟨o, s₁⟩, l₁, hr, hpure⟩ := outcome_bind.mp hout
          obtain ⟨hcv, rfl⟩ := outcome_pure.mp hpure
          rcases o with _ | e'
          · simp [cv3o] at hcv
          · simp only [cv3o, Option.some.injEq, Prod.mk.injEq] at hcv
            obtain ⟨rfl, rfl⟩ := hcv
            obtain ⟨_, hfr', -, -, hex'⟩ := exec_keeps (fun _ => False) (ext3Rd fuel) s l
              (some e) s' l' hr hcoll (pendOk_of_output_nil ho) hfr (fun _ h => h.elim)
            have hfrObs : Fr l' (ChallengerState.observe3 s' (.ext e)) := by
              have h := fr_observeAll3 hfr' [.ext e]
              simpa [observeAll3] using h
            exact prob_ext3DrawsC_noColl fuel q (by rw [observe3_exhausted]; exact hex' hs)
              (observe3_output s' (.ext e)) hfrObs
    refine hstep.trans ?_
    rw [expect_add, expect_const]
    have hfirst := prob_sampleExt3OptFuelC_none_noColl fuel hs ho hfr
    have hfirstEq :
        expect (fun r l' => if r = none ∧ ¬ HasBad badQ l' then (1 : ℝ) else 0)
            (sampleExt3OptFuelC fuel s) l =
          prob (fun r l' => r = none ∧ ¬ HasBad badQ l') (sampleExt3OptFuelC fuel s) l := by
      unfold prob
      refine expect_congr_of_outcome fun r l' _ => ?_
      by_cases h : r = none ∧ ¬ HasBad badQ l' <;> simp [h]
    rw [hfirstEq]
    have hcast : 3 * ((q + 1 : ℕ) : ℝ) * ChallengerUniform.rejectProb fuel =
        3 * ChallengerUniform.rejectProb fuel + 3 * (q : ℝ) * ChallengerUniform.rejectProb fuel := by
      push_cast; ring
    rw [hcast]
    exact add_le_add hfirst le_rfl

/-- **`SampleBound 64` `Q`-draw union bound in `ByteAns` ROM (no collision):**
`≤ Q * rejectProb 64 ≤ Q / 2^2048`. -/
theorem prob_baseDrawsC_64_noColl (Q : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (hs : s.exhausted = false) (ho : s.output = []) (hfr : Fr l s) :
    prob (fun failed l' => failed = true ∧ ¬ HasBad badQ l') (baseDrawsC 64 Q s) l ≤
      (Q : ℝ) / 2 ^ 2048 := by
  refine (prob_baseDrawsC_noColl 64 Q hs ho hfr).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_of_lt sampleBound64_perDraw_exact.2.2) (Nat.cast_nonneg Q)

/-- **`SampleBound 256` `Q`-draw union bound in `ByteAns` ROM (no collision):**
`≤ Q * rejectProb 256 ≤ Q / 2^8192`. -/
theorem prob_baseDrawsC_256_noColl (Q : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (hs : s.exhausted = false) (ho : s.output = []) (hfr : Fr l s) :
    prob (fun failed l' => failed = true ∧ ¬ HasBad badQ l')
        (baseDrawsC ChallengerState.rejectionFuel Q s) l ≤
      (Q : ℝ) / 2 ^ 8192 := by
  refine (prob_baseDrawsC_noColl ChallengerState.rejectionFuel Q hs ho hfr).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_of_lt sampleBound256_perDraw_exact.2.2) (Nat.cast_nonneg Q)

/-- **`SampleBound 64` `Q`-draw cubic-extension union bound in `ByteAns` ROM (no collision):**
`≤ 3 * Q / 2^2048`. -/
theorem prob_ext3DrawsC_64_noColl (Q : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (hs : s.exhausted = false) (ho : s.output = []) (hfr : Fr l s) :
    prob (fun failed l' => failed = true ∧ ¬ HasBad badQ l') (ext3DrawsC 64 Q s) l ≤
      3 * (Q : ℝ) / 2 ^ 2048 := by
  refine (prob_ext3DrawsC_noColl 64 Q hs ho hfr).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_of_lt sampleBound64_perDraw_exact.2.2) (by positivity)

/-- **`SampleBound 256` `Q`-draw cubic-extension union bound in `ByteAns` ROM (no collision):**
`≤ 3 * Q / 2^8192`. -/
theorem prob_ext3DrawsC_256_noColl (Q : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (hs : s.exhausted = false) (ho : s.output = []) (hfr : Fr l s) :
    prob (fun failed l' => failed = true ∧ ¬ HasBad badQ l')
        (ext3DrawsC ChallengerState.rejectionFuel Q s) l ≤
      3 * (Q : ℝ) / 2 ^ 8192 := by
  refine (prob_ext3DrawsC_noColl ChallengerState.rejectionFuel Q hs ho hfr).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_of_lt sampleBound256_perDraw_exact.2.2) (by positivity)

/-- Unconditional `Q`-draw union bound in `ByteAns` ROM (including transcript collisions):
`prob (failed = true) ≤ Q * rejectProb fuel + collisionBound (8 * fuel * Q)`. -/
theorem prob_baseDrawsC_total (fuel Q : ℕ) {s : ChallengerState}
    (hs : s.exhausted = false) (ho : s.output = []) :
    prob (fun failed _ => failed = true) (baseDrawsC fuel Q s) [] ≤
      (Q : ℝ) * ChallengerUniform.rejectProb fuel + collisionBound (8 * fuel * Q) := by
  have hsplit := prob_le_prob_and_not_add
    (fun failed (_ : Log ByteAns) => failed = true)
    (fun _ l' => HasBad badQ l') (baseDrawsC fuel Q s) []
  have hfr : Fr [] s := fun _ h _ => h rfl
  exact hsplit.trans (add_le_add (prob_baseDrawsC_noColl fuel Q hs ho hfr)
    (prob_hasBad_badQ_le (queryBound_baseDrawsC fuel Q s)))

/-- Unconditional `SampleBound 64` `Q`-draw total bound in `ByteAns` ROM:
`≤ Q / 2^2048 + collisionBound (512 * Q)`. -/
theorem prob_baseDrawsC_64_total (Q : ℕ) {s : ChallengerState}
    (hs : s.exhausted = false) (ho : s.output = []) :
    prob (fun failed _ => failed = true) (baseDrawsC 64 Q s) [] ≤
      (Q : ℝ) / 2 ^ 2048 + collisionBound (512 * Q) := by
  have h := prob_baseDrawsC_total 64 Q hs ho
  have h1 : (Q : ℝ) * ChallengerUniform.rejectProb 64 ≤ (Q : ℝ) / 2 ^ 2048 := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_of_lt sampleBound64_perDraw_exact.2.2) (Nat.cast_nonneg Q)
  simpa [show 8 * 64 * Q = 512 * Q by omega] using h.trans (add_le_add h1 le_rfl)

/-- Unconditional `SampleBound 256` `Q`-draw total bound in `ByteAns` ROM:
`≤ Q / 2^8192 + collisionBound (2048 * Q)`. -/
theorem prob_baseDrawsC_256_total (Q : ℕ) {s : ChallengerState}
    (hs : s.exhausted = false) (ho : s.output = []) :
    prob (fun failed _ => failed = true) (baseDrawsC ChallengerState.rejectionFuel Q s) [] ≤
      (Q : ℝ) / 2 ^ 8192 + collisionBound (2048 * Q) := by
  have h := prob_baseDrawsC_total ChallengerState.rejectionFuel Q hs ho
  have h1 : (Q : ℝ) * ChallengerUniform.rejectProb ChallengerState.rejectionFuel ≤
      (Q : ℝ) / 2 ^ 8192 := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_of_lt sampleBound256_perDraw_exact.2.2) (Nat.cast_nonneg Q)
  simpa [rejectionFuel_eq, show 8 * 256 * Q = 2048 * Q by omega] using
    h.trans (add_le_add h1 le_rfl)

/-! ## Section 3: Adaptive `Q`-Query `ByteAns` ROM Rejection-Failure Bound (`SampleRomBad`) -/

/-- A 32-byte `Digest` whose four 64-bit sampled words are ALL non-canonical (`≥ Goldilocks.order`). -/
def allFourNonCanonical (d : Digest) : Prop :=
  ∀ j : Fin 4, Goldilocks.order ≤ (readWords d j).toNat

instance instDecidableAllFourNonCanonical (d : Digest) : Decidable (allFourNonCanonical d) := by
  unfold allFourNonCanonical
  exact Fintype.decidableForallFintype

/-- Exact count of all-four-non-canonical 32-byte digests: `(2^32 - 1)^4`. -/
theorem card_allFourNonCanonical :
    (Finset.univ.filter allFourNonCanonical).card = (2 ^ 32 - 1) ^ 4 := by
  have hset :
      Finset.univ.filter allFourNonCanonical =
        (Fintype.piFinset fun _ : Fin 4 => noncanonical).map digestWords.symm.toEmbedding := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fintype.mem_piFinset, noncanonical, Equiv.toEmbedding_apply]
    constructor
    · intro hd
      refine ⟨digestWords d, fun j => hd j, digestWords.symm_apply_apply d⟩
    · rintro ⟨w, hw, rfl⟩ j
      have heq : readWords (digestWords.symm w) = w := digestWords.apply_symm_apply w
      rw [heq]
      exact hw j
  rw [hset, Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_noncanonical]

/-- Exact fraction bound for `allFourNonCanonical` among `2^256` digests: `rejectRate ^ 4`. -/
theorem fractionLE_allFourNonCanonical :
    FractionLE allFourNonCanonical (ChallengerUniform.rejectRate ^ 4) := by
  rw [fractionLE_iff_card_filter, card_allFourNonCanonical, card_digest, rejectRate]
  have hpow : (((2 ^ 32 - 1 : ℕ) ^ 4 : ℕ) : ℝ) = (2 ^ 32 - 1 : ℝ) ^ 4 := by
    norm_num
  rw [hpow]
  have hcard : ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 64 : ℝ) ^ 4 := by norm_num
  rw [hcard, div_pow, div_mul_cancel₀ _ (by positivity)]

/-- Number of logged `ByteAns` answers whose four sampled words are all non-canonical. -/
def countAllNonCan (l : Log ByteAns) : ℕ :=
  (l.filter fun e => decide (allFourNonCanonical e.2)).length

/-- Log event: at least one logged digest has all four sampled words non-canonical. -/
def HasOneAllNonCan (l : Log ByteAns) : Prop :=
  1 ≤ countAllNonCan l

/-- Log event: at least two logged digests have all four sampled words non-canonical. -/
def HasTwoAllNonCan (l : Log ByteAns) : Prop :=
  2 ≤ countAllNonCan l

/-- Combined adaptive `ByteAns` ROM bad event for rejection sampling: either at least two logged
digests have all four words non-canonical, or a transcript collision `badQ` occurs. On its
complement, every logged transcript draw succeeds within `≤ 8` words (hence `SampleBound 64` and
`SampleBound 256` both hold simultaneously). -/
def SampleRomBad (l : Log ByteAns) : Prop :=
  HasTwoAllNonCan l ∨ HasBad badQ l

private theorem countAllNonCan_append (l₁ l₂ : Log ByteAns) :
    countAllNonCan (l₁ ++ l₂) = countAllNonCan l₁ + countAllNonCan l₂ := by
  simp [countAllNonCan, List.filter_append]

private theorem countAllNonCan_singleton (e : Sigma ByteAns) :
    countAllNonCan [e] = if allFourNonCanonical e.2 then 1 else 0 := by
  unfold countAllNonCan
  by_cases h : allFourNonCanonical e.2 <;> simp [h]

private theorem hasBadFrom_of_countAllNonCan_succ {l t : Log ByteAns}
    (h : countAllNonCan l + 1 ≤ countAllNonCan (l ++ t)) :
    HasBadFrom (fun _ _ d => allFourNonCanonical d) l.length (l ++ t) := by
  rw [countAllNonCan_append] at h
  have hpos : 0 < countAllNonCan t := by omega
  unfold countAllNonCan at hpos
  have hne : (t.filter fun e => decide (allFourNonCanonical e.2)) ≠ [] :=
    List.ne_nil_of_length_pos hpos
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  have ⟨het, hbad⟩ := List.mem_filter.mp he
  obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem het
  refine ⟨l ++ t₁, e, t₂, by simp [List.append_assoc], by simp, of_decide_eq_true hbad⟩

/-- Adaptive `Q`-query bound for getting at least one additional all-four-non-canonical digest:
`≤ Q * rejectRate ^ 4`. -/
theorem prob_countAllNonCan_step_le {α : Type} {c : OracleComp ByteAns α} {Q : ℕ}
    (hc : c.QueryBound Q) (l : Log ByteAns) :
    prob (fun _ l' => countAllNonCan l + 1 ≤ countAllNonCan l') c l ≤
      (Q : ℝ) * ChallengerUniform.rejectRate ^ 4 := by
  have h1 :
      prob (fun _ l' => countAllNonCan l + 1 ≤ countAllNonCan l') c l ≤
        prob (fun _ l' => HasBadFrom (fun _ _ d => allFourNonCanonical d) l.length l') c l := by
    refine prob_mono_of_outcome fun _ l' hout hcnt => ?_
    obtain ⟨t, rfl⟩ := hout.prefix
    exact hasBadFrom_of_countAllNonCan_succ hcnt
  refine h1.trans ?_
  have h2 := prob_hasBadFrom_le
    (bad := fun _ _ d => allFourNonCanonical d)
    (ε := fun _ => ChallengerUniform.rejectRate ^ 4)
    (fun _ => pow_nonneg rejectRate_nonneg 4)
    (fun _ _ _ => fractionLE_allFourNonCanonical) hc l
  simpa using h2

/-- Adaptive `Q`-query bound for `HasOneAllNonCan` from the empty log:
`≤ Q * rejectRate ^ 4 ≤ Q / 2^128`. -/
theorem prob_hasOneAllNonCan_le {α : Type} {c : OracleComp ByteAns α} {Q : ℕ}
    (hc : c.QueryBound Q) :
    prob (fun _ l' => HasOneAllNonCan l') c [] ≤
      (Q : ℝ) * ChallengerUniform.rejectRate ^ 4 := by
  simpa [HasOneAllNonCan, countAllNonCan] using prob_countAllNonCan_step_le hc []

private theorem choose2_real_nonneg (Q : ℕ) : (0 : ℝ) ≤ (Q : ℝ) * ((Q : ℝ) - 1) / 2 := by
  cases Q with
  | zero => norm_num
  | succ m =>
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 =
        ((m : ℝ) + 1) * (m : ℝ) / 2 := by push_cast; ring
    rw [h1]
    exact div_nonneg (mul_nonneg (by linarith) hm) (by norm_num)

private theorem prob_countAllNonCan_ge_two_from {α : Type} :
    ∀ (c : OracleComp ByteAns α) (Q : ℕ), c.QueryBound Q →
      ∀ (l : Log ByteAns), countAllNonCan l = 0 →
        prob (fun _ l' => 2 ≤ countAllNonCan l') c l ≤
          ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8
  | .pure a, Q, _, l, hl => by
    rw [prob_pure]
    have hnot : ¬ (2 ≤ countAllNonCan l) := by omega
    rw [ite_eq_right hnot]
    exact mul_nonneg (choose2_real_nonneg Q) (pow_nonneg rejectRate_nonneg 8)
  | .queryBind x k, 0, hc, _, _ => absurd hc (queryBound_queryBind_zero x k)
  | .queryBind x k, Q + 1, hc, l, hl => by
    cases hx : l.dlookup x with
    | some y =>
      rw [prob_queryBind_of_lookup hx]
      refine (prob_countAllNonCan_ge_two_from (k y) Q (hc y) l hl).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg rejectRate_nonneg 8)
      have hQ : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      push_cast
      nlinarith
    | none =>
      rw [prob_queryBind_of_fresh hx]
      have hcard : (Fintype.card (ByteAns x) : ℝ) = 2 ^ 256 := by
        show (Fintype.card Digest : ℝ) = 2 ^ 256
        rw [card_digest]; norm_num
      rw [hcard]
      have hterm : ∀ d : Digest,
          prob (fun _ l' => 2 ≤ countAllNonCan l') (k d) (l ++ [⟨x, d⟩]) ≤
            (if allFourNonCanonical d then (Q : ℝ) * ChallengerUniform.rejectRate ^ 4 else 0) +
              ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 := by
        intro d
        have hcnt : countAllNonCan (l ++ [⟨x, d⟩]) = if allFourNonCanonical d then 1 else 0 := by
          rw [countAllNonCan_append, countAllNonCan_singleton, hl, Nat.zero_add]
        by_cases hd : allFourNonCanonical d
        · rw [ite_eq_left hd]
          have hstep := prob_countAllNonCan_step_le (hc d) (l ++ [⟨x, d⟩])
          rw [hcnt, ite_eq_left hd] at hstep
          have hnn : 0 ≤ ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 :=
            mul_nonneg (choose2_real_nonneg Q) (pow_nonneg rejectRate_nonneg 8)
          linarith
        · rw [ite_eq_right hd, zero_add]
          exact prob_countAllNonCan_ge_two_from (k d) Q (hc d) (l ++ [⟨x, d⟩])
            (by rw [hcnt, ite_eq_right hd])
      have hsum :
          (∑ d : Digest, prob (fun _ l' => 2 ≤ countAllNonCan l') (k d) (l ++ [⟨x, d⟩])) ≤
            (∑ d : Digest, if allFourNonCanonical d then (Q : ℝ) * ChallengerUniform.rejectRate ^ 4 else 0) +
              (2 : ℝ) ^ 256 * (((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8) := by
        calc (∑ d : Digest, prob (fun _ l' => 2 ≤ countAllNonCan l') (k d) (l ++ [⟨x, d⟩]))
            ≤ ∑ d : Digest, ((if allFourNonCanonical d then (Q : ℝ) * ChallengerUniform.rejectRate ^ 4 else 0) +
                ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8) :=
              Finset.sum_le_sum fun d _ => hterm d
          _ = (∑ d : Digest, if allFourNonCanonical d then (Q : ℝ) * ChallengerUniform.rejectRate ^ 4 else 0) +
                (Fintype.card Digest : ℝ) * (((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = _ := by rw [card_digest]; norm_num
      have hbadSum :
          (∑ d : Digest, if allFourNonCanonical d then (Q : ℝ) * ChallengerUniform.rejectRate ^ 4 else 0) =
            (2 : ℝ) ^ 256 * ((Q : ℝ) * ChallengerUniform.rejectRate ^ 8) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          card_allFourNonCanonical]
        have hpow : (((2 ^ 32 - 1 : ℕ) ^ 4 : ℕ) : ℝ) = (2 ^ 32 - 1 : ℝ) ^ 4 := by norm_num
        rw [hpow, rejectRate]
        ring
      rw [hbadSum] at hsum
      refine (div_le_div_of_nonneg_right hsum (by positivity)).trans (le_of_eq ?_)
      push_cast
      ring

/-- **Adaptive `Q`-query bound for `HasTwoAllNonCan` (exact Goldilocks rate):**
for ANY `Q`-query `ByteAns` computation `c`,
`prob (HasTwoAllNonCan) c [] ≤ (Q * (Q - 1) / 2) * rejectRate ^ 8`. -/
theorem prob_hasTwoAllNonCan_le {α : Type} {c : OracleComp ByteAns α} {Q : ℕ}
    (hc : c.QueryBound Q) :
    prob (fun _ l' => HasTwoAllNonCan l') c [] ≤
      ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 :=
  prob_countAllNonCan_ge_two_from c Q hc [] rfl

/-- Closed-form power-of-two upper bound for `HasTwoAllNonCan`: `≤ Q^2 / 2^257`. -/
theorem prob_hasTwoAllNonCan_le_pow257 {α : Type} {c : OracleComp ByteAns α} {Q : ℕ}
    (hc : c.QueryBound Q) :
    prob (fun _ l' => HasTwoAllNonCan l') c [] ≤ (Q : ℝ) ^ 2 / 2 ^ 257 := by
  refine (prob_hasTwoAllNonCan_le hc).trans ?_
  have hr8 : ChallengerUniform.rejectRate ^ 8 ≤ (1 / (2 : ℝ) ^ 32) ^ 8 :=
    pow_le_pow_left₀ rejectRate_nonneg rejectRate_le_inv_two_pow_32 8
  have h1 : (1 / (2 : ℝ) ^ 32) ^ 8 = 1 / (2 : ℝ) ^ 256 := by norm_num
  rw [h1] at hr8
  have hq : ((Q : ℝ) * ((Q : ℝ) - 1) / 2) ≤ (Q : ℝ) ^ 2 / 2 := by
    have hnn : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    nlinarith
  have hq0 : 0 ≤ (Q : ℝ) * ((Q : ℝ) - 1) / 2 := by
    cases Q with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 = ((m : ℝ) + 1) * (m : ℝ) / 2 := by
        push_cast; ring
      rw [this]; positivity
  calc ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8
      ≤ ((Q : ℝ) ^ 2 / 2) * (1 / (2 : ℝ) ^ 256) :=
        mul_le_mul hq hr8 (pow_nonneg rejectRate_nonneg 8) (by positivity)
    _ = (Q : ℝ) ^ 2 / 2 ^ 257 := by ring

/-- Exact closed form for CertiFRI's `collisionBound Q = Q * (Q + 1) / 2^257`. -/
theorem collisionBound_eq (Q : ℕ) :
    collisionBound Q = (Q : ℝ) * ((Q : ℝ) + 1) / 2 ^ 257 := by
  induction Q with
  | zero => simp [collisionBound]
  | succ q ih =>
    unfold collisionBound at ih ⊢
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Combined adaptive `Q`-query `ByteAns` ROM bound for `SampleRomBad`:**
`prob (SampleRomBad) c [] ≤ (Q * (Q - 1) / 2) * rejectRate ^ 8 + collisionBound Q`. -/
theorem prob_sampleRomBad_le {α : Type} {c : OracleComp ByteAns α} {Q : ℕ}
    (hc : c.QueryBound Q) :
    prob (fun _ l' => SampleRomBad l') c [] ≤
      ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 + collisionBound Q := by
  refine (prob_or_le (fun _ l' => HasTwoAllNonCan l') (fun _ l' => HasBad badQ l') c []).trans ?_
  exact add_le_add (prob_hasTwoAllNonCan_le hc) (prob_hasBad_badQ_le hc)

/-- Closed-form power-of-two upper bound for `SampleRomBad`:
`≤ (Q^2 + Q * (Q + 1)) / 2^257`. -/
theorem prob_sampleRomBad_le_pow257 {α : Type} {c : OracleComp ByteAns α} {Q : ℕ}
    (hc : c.QueryBound Q) :
    prob (fun _ l' => SampleRomBad l') c [] ≤
      ((Q : ℝ) ^ 2 + (Q : ℝ) * ((Q : ℝ) + 1)) / 2 ^ 257 := by
  refine (prob_or_le (fun _ l' => HasTwoAllNonCan l') (fun _ l' => HasBad badQ l') c []).trans ?_
  have h1 := prob_hasTwoAllNonCan_le_pow257 hc
  have h2 := prob_hasBad_badQ_le hc
  rw [collisionBound_eq] at h2
  linarith [add_div ((Q : ℝ) ^ 2) ((Q : ℝ) * ((Q : ℝ) + 1)) (2 ^ 257)]

/-! ### Deterministic `SampleBound 64` & `SampleBound 256` Sufficiency on `¬ SampleRomBad l` -/

/-- Monotonicity of `sampleBaseWith` success in fuel. -/
theorem sampleBaseWith_isSome_mono (hash : ByteArray → ByteArray) :
    ∀ {n m : ℕ}, n ≤ m → ∀ {s : ChallengerState},
      (ChallengerState.sampleBaseWith hash n s).isSome = true →
      (ChallengerState.sampleBaseWith hash m s).isSome = true
  | 0, _, _, _, h => by simp [ChallengerState.sampleBaseWith] at h
  | n + 1, m, hnm, s, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold ChallengerState.sampleBaseWith at h ⊢
    split at h
    · simp at h
    · rename_i hex
      simp only [hex, Bool.false_eq_true, ↓reduceIte]
      cases hc : Goldilocks.ofCanonical? (ChallengerState.sampleWord hash s).1 with
      | some a => simp
      | none =>
        simp only [hc] at h
        exact sampleBaseWith_isSome_mono hash (by omega) h

private theorem wordsState_exhausted (d : Digest) (k : ℕ) :
    (wordsState d k).exhausted = false := rfl

private theorem sampleBaseWith_succ_eq (hash : ByteArray → ByteArray) (n : ℕ)
    {s : ChallengerState} (hs : s.exhausted = false) :
    ChallengerState.sampleBaseWith hash (n + 1) s =
      match Goldilocks.ofCanonical? (ChallengerState.sampleWord hash s).1 with
      | some a => some (a, (ChallengerState.sampleWord hash s).2)
      | none => ChallengerState.sampleBaseWith hash n (ChallengerState.sampleWord hash s).2 := by
  conv_lhs => unfold ChallengerState.sampleBaseWith
  rw [hs]
  rfl

/-- If `d` is NOT `allFourNonCanonical`, then from `s` with `s.output = []`, `s.exhausted = false`,
and `hash s.input = d.toBytes`, `sampleBaseWith hash 4 s` succeeds (`isSome = true`). -/
theorem sampleBaseWith_4_isSome_of_not_allFourNonCanonical (hash : ByteArray → ByteArray)
    {s : ChallengerState} {d : Digest}
    (hs : s.exhausted = false) (ho : s.output = []) (hd : hash s.input = d.toBytes)
    (hnot : ¬ allFourNonCanonical d) :
    (ChallengerState.sampleBaseWith hash 4 s).isSome = true := by
  have hword0 : ChallengerState.sampleWord hash s = (readWords d 0, wordsState d 1) :=
    sampleWord_of_hash hash s d ho hd
  have hword1 : ChallengerState.sampleWord hash (wordsState d 1) = (readWords d 1, wordsState d 2) :=
    sampleWord_wordsState hash d ⟨1, by decide⟩ (by decide)
  have hword2 : ChallengerState.sampleWord hash (wordsState d 2) = (readWords d 2, wordsState d 3) :=
    sampleWord_wordsState hash d ⟨2, by decide⟩ (by decide)
  have hword3 : ChallengerState.sampleWord hash (wordsState d 3) = (readWords d 3, wordsState d 4) :=
    sampleWord_wordsState hash d ⟨3, by decide⟩ (by decide)
  have hex : ∃ j : Fin 4, (Goldilocks.ofCanonical? (readWords d j)).isSome = true := by
    by_contra hall
    apply hnot
    intro j
    have hnone : Goldilocks.ofCanonical? (readWords d j) = none := by
      cases h : Goldilocks.ofCanonical? (readWords d j) with
      | none => rfl
      | some a => exact absurd ⟨j, by simp [h]⟩ hall
    exact Goldilocks.ofCanonical?_eq_none_iff.mp hnone
  obtain ⟨j, hj⟩ := hex
  rw [sampleBaseWith_succ_eq hash 3 hs, hword0]
  cases hc0 : Goldilocks.ofCanonical? (readWords d 0) with
  | some _ => rfl
  | none =>
    dsimp only
    rw [sampleBaseWith_succ_eq hash 2 (wordsState_exhausted d 1), hword1]
    cases hc1 : Goldilocks.ofCanonical? (readWords d 1) with
    | some _ => rfl
    | none =>
      dsimp only
      rw [sampleBaseWith_succ_eq hash 1 (wordsState_exhausted d 2), hword2]
      cases hc2 : Goldilocks.ofCanonical? (readWords d 2) with
      | some _ => rfl
      | none =>
        dsimp only
        rw [sampleBaseWith_succ_eq hash 0 (wordsState_exhausted d 3), hword3]
        cases hc3 : Goldilocks.ofCanonical? (readWords d 3) with
        | some _ => rfl
        | none =>
          fin_cases j <;> simp_all

private theorem sampleBaseWith_step4_allNonCan (hash : ByteArray → ByteArray)
    {s : ChallengerState} {d : Digest} (n : ℕ)
    (hs : s.exhausted = false) (ho : s.output = []) (hd : hash s.input = d.toBytes)
    (hall : allFourNonCanonical d) :
    ChallengerState.sampleBaseWith hash (n + 4) s =
      ChallengerState.sampleBaseWith hash n (wordsState d 4) := by
  have hword0 : ChallengerState.sampleWord hash s = (readWords d 0, wordsState d 1) :=
    sampleWord_of_hash hash s d ho hd
  have hword1 : ChallengerState.sampleWord hash (wordsState d 1) = (readWords d 1, wordsState d 2) :=
    sampleWord_wordsState hash d ⟨1, by decide⟩ (by decide)
  have hword2 : ChallengerState.sampleWord hash (wordsState d 2) = (readWords d 2, wordsState d 3) :=
    sampleWord_wordsState hash d ⟨2, by decide⟩ (by decide)
  have hword3 : ChallengerState.sampleWord hash (wordsState d 3) = (readWords d 3, wordsState d 4) :=
    sampleWord_wordsState hash d ⟨3, by decide⟩ (by decide)
  have hnone : ∀ j : Fin 4, Goldilocks.ofCanonical? (readWords d j) = none := fun j =>
    Goldilocks.ofCanonical?_eq_none_iff.mpr (hall j)
  rw [sampleBaseWith_succ_eq hash (n + 3) hs, hword0, hnone 0]
  dsimp only
  rw [sampleBaseWith_succ_eq hash (n + 2) (wordsState_exhausted d 1), hword1, hnone 1]
  dsimp only
  rw [sampleBaseWith_succ_eq hash (n + 1) (wordsState_exhausted d 2), hword2, hnone 2]
  dsimp only
  rw [sampleBaseWith_succ_eq hash n (wordsState_exhausted d 3), hword3, hnone 3]

private theorem mem_of_dlookup_eq_some {l : Log ByteAns} {x : DomainSep.KeyedInput} {d : Digest}
    (h : l.dlookup x = some d) : (⟨x, d⟩ : Sigma ByteAns) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e rest ih =>
    cases e with
    | mk k v =>
      by_cases hkx : k = x
      · subst hkx
        simp only [List.dlookup_cons_eq, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · rw [List.dlookup_cons_ne _ _ (Ne.symm hkx)] at h
        exact List.mem_cons_of_mem _ (ih h)

private theorem two_le_countAllNonCan_of_two_entries {l : Log ByteAns}
    {x₁ x₂ : DomainSep.KeyedInput} {d₁ d₂ : Digest}
    (hne : x₁ ≠ x₂)
    (h1 : l.dlookup x₁ = some d₁) (h2 : l.dlookup x₂ = some d₂)
    (hb1 : allFourNonCanonical d₁) (hb2 : allFourNonCanonical d₂) :
    2 ≤ countAllNonCan l := by
  have hm1 : (⟨x₁, d₁⟩ : Sigma ByteAns) ∈ l := mem_of_dlookup_eq_some h1
  have hm2 : (⟨x₂, d₂⟩ : Sigma ByteAns) ∈ l := mem_of_dlookup_eq_some h2
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm1
  have hm2' : (⟨x₂, d₂⟩ : Sigma ByteAns) ∈ l₁ ∨ (⟨x₂, d₂⟩ : Sigma ByteAns) ∈ l₂ := by
    simp only [List.mem_append, List.mem_cons] at hm2
    rcases hm2 with h | heq | h
    · exact .inl h
    · exfalso; exact hne (congrArg Sigma.fst heq).symm
    · exact .inr h
  have hcnt1 : 1 ≤ countAllNonCan [⟨x₁, d₁⟩] := by
    rw [countAllNonCan_singleton, ite_eq_left hb1]
  have hmem_ge : ∀ {t : Log ByteAns}, (⟨x₂, d₂⟩ : Sigma ByteAns) ∈ t → 1 ≤ countAllNonCan t := by
    intro t ht
    obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
    rw [countAllNonCan_append, show (⟨x₂, d₂⟩ : Sigma ByteAns) :: b = [⟨x₂, d₂⟩] ++ b from rfl,
      countAllNonCan_append, countAllNonCan_singleton, ite_eq_left hb2]
    omega
  rw [countAllNonCan_append, show (⟨x₁, d₁⟩ : Sigma ByteAns) :: l₂ = [⟨x₁, d₁⟩] ++ l₂ from rfl,
    countAllNonCan_append]
  rcases hm2' with h | h
  · have := hmem_ge h; omega
  · have := hmem_ge h; omega

/-- **Deterministic `SampleBound 64` & `SampleBound 256` sufficiency on `¬ SampleRomBad l`:**
on any collision-free, `¬ HasTwoAllNonCan l` log `l` (with `l.NodupKeys`) and oracle `G` agreeing
with `l`, from any empty-output non-exhausted state `s` whose next transcript hash(es) are in `l`,
`sampleBaseWith (transcriptOf .v6Batch G) 8 s` ALREADY succeeds — hence BOTH `SampleBound 64`
(`fuel = 64`) AND CertiFRI's `SampleBound 256` (`fuel = 256`) succeed simultaneously! -/
theorem sampleBaseWith_8_64_256_isSome_of_noSampleRomBad
    {l : Log ByteAns} {G : DomainSep.KeyedInput → Digest}
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hgood : ¬ SampleRomBad l) {s : ChallengerState}
    (hs : s.exhausted = false) (ho : s.output = [])
    {d₁ : Digest} (hd1 : l.dlookup (tq s.input) = some d₁)
    (hd2 : allFourNonCanonical d₁ → ∃ d₂, l.dlookup (tq d₁.toBytes) = some d₂) :
    (ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) 8 s).isSome = true ∧
      (ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) 64 s).isSome = true ∧
      (ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) ChallengerState.rejectionFuel s).isSome = true := by
  have h8 : (ChallengerState.sampleBaseWith (transcriptOf .v6Batch G) 8 s).isSome = true := by
    have hhash1 : transcriptOf .v6Batch G s.input = d₁.toBytes := by
      change (G (tq s.input)).toBytes = d₁.toBytes
      rw [hG (tq s.input) d₁ hd1]
    by_cases h1 : allFourNonCanonical d₁
    · obtain ⟨d₂, hd2'⟩ := hd2 h1
      have hne : tq s.input ≠ tq d₁.toBytes := by
        intro heq
        have hinp : s.input = d₁.toBytes := tq_injective heq
        have hm1 : (⟨tq s.input, d₁⟩ : Sigma ByteAns) ∈ l := mem_of_dlookup_eq_some hd1
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm1
        apply hgood
        right
        refine hasBad_iff.mpr ⟨l₁, ⟨tq s.input, d₁⟩, l₂, rfl, ?_⟩
        exact ⟨s.input, .inl rfl, by rw [hinp]⟩
      have hnot2 : ¬ allFourNonCanonical d₂ := fun h2 =>
        hgood (Or.inl (two_le_countAllNonCan_of_two_entries hne hd1 hd2' h1 h2))
      have hhash2 : transcriptOf .v6Batch G (wordsState d₁ 4).input = d₂.toBytes := by
        rw [wordsState_input]
        change (G (tq d₁.toBytes)).toBytes = d₂.toBytes
        rw [hG (tq d₁.toBytes) d₂ hd2']
      rw [sampleBaseWith_step4_allNonCan (transcriptOf .v6Batch G) 4 hs ho hhash1 h1]
      exact sampleBaseWith_4_isSome_of_not_allFourNonCanonical (transcriptOf .v6Batch G)
        rfl (wordsState_four_output d₁) hhash2 hnot2
    · exact sampleBaseWith_isSome_mono (transcriptOf .v6Batch G) (by decide : 4 ≤ 8)
        (sampleBaseWith_4_isSome_of_not_allFourNonCanonical (transcriptOf .v6Batch G)
          hs ho hhash1 h1)
  exact ⟨h8,
    sampleBaseWith_isSome_mono (transcriptOf .v6Batch G) (by decide : 8 ≤ 64) h8,
    sampleBaseWith_isSome_mono (transcriptOf .v6Batch G) (by decide : 8 ≤ 256) h8⟩

/-! ## Section 4: Tight 123-Bit Headroom & Explicit ROM-Gap Absorption (`≤ work / 2^123`) -/

/-- **Tighter single-key `simBound` discharge with explicit headroom (`63/4` vs `16` per `2^128`):**
proves `min 1 (simBound ...) ≤ (63 / 4) * work / 2^128`, saving `1/4 * work / 2^128` per key
(`1/2 * work / 2^128 = work / 2^129` across the two-key system) inside the 123-bit budget
`work / 2^123 = 32 * work / 2^128`. -/
theorem simBound_setup_with_headroom (S NT SQ NS ND Q W : ℕ)
    (hS : S ≤ 2 ^ 16) (hB : NS + ND ≤ 2 ^ 48) (hNT : NT ≤ NS + ND)
    (hSQ : SQ ≤ 2 * (NS + ND)) :
    min 1 (Ix.Cert.Aggr.RecursionPinnedTight.simBound NT SQ ((NS + Q) + ND)
        (NS * (S + 1) + W + ND * (S + 1))) ≤
      (63 / 4 : ℝ) * (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 128 := by
  have heq :
      Ix.Cert.Aggr.RecursionPinnedTight.simBound NT SQ ((NS + Q) + ND)
          (NS * (S + 1) + W + ND * (S + 1)) =
        Cryptix.CertiFRI.P3.TightBound.simBound NT SQ ((NS + Q) + ND)
          (NS * (S + 1) + W + ND * (S + 1)) := rfl
  rw [heq, Cryptix.CertiFRI.P3.TightBound.simBound_eq]
  have hS' : (S : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hS
  have hX0 : (0 : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := Nat.cast_nonneg _
  exact bitsCore_min (ε := 1 / 2 ^ 128) (a := 9) (ρ := 2 ^ 16 + 4) (B := 2 ^ 48)
    (X := (((NS + Q) + ND + W : ℕ) : ℝ)) (X0 := ((NS + ND : ℕ) : ℝ))
    (m0 := (((NS + Q) + ND : ℕ) : ℝ))
    (m := ((NS * (S + 1) + W + ND * (S + 1) + ((NS + Q) + ND) * 9 : ℕ) : ℝ))
    (sq := (SQ : ℝ)) (nt := (NT : ℝ)) (K := ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 1))
    (d := 63 / 4) (r := 2) (G := 2 ^ 100)
    (by positivity) (by norm_num) (by norm_num) hX0
    (by exact_mod_cast (by omega : NS + ND ≤ (NS + Q) + ND + W))
    (by exact_mod_cast hB) (Nat.cast_nonneg _)
    (by exact_mod_cast (by omega : (NS + Q) + ND ≤ (NS + Q) + ND + W))
    (Nat.cast_nonneg _)
    (by push_cast; nlinarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (by
      have h1 : ((NS + ND : ℕ) : ℝ) * ((S : ℝ) + 4) ≤ ((NS + ND : ℕ) : ℝ) * (2 ^ 16 + 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hX0
      have hNT' : (NT : ℝ) ≤ ((NS + ND : ℕ) : ℝ) := by exact_mod_cast hNT
      have hSQ' : (SQ : ℝ) ≤ 2 * ((NS + ND : ℕ) : ℝ) := by exact_mod_cast hSQ
      nlinarith)
    (by norm_num) (by positivity) (by norm_num) (by exact_mod_cast hSQ)
    (by norm_num) (by norm_num)

/-- Pure arithmetic 123-bit absorption lemma: any non-negative ROM sampling error bounded by
`work / 2^129` whenever `work < 2^123` is strictly absorbed alongside `(63 / 2) * work / 2^128`
into `work / 2^123` after capping at `min 1`. -/
theorem romGap_absorbed_123 {rootErr sampleErr work : ℝ}
    (hroot : min 1 rootErr ≤ (63 / 2 : ℝ) * work / 2 ^ 128)
    (hsamp_nn : 0 ≤ sampleErr)
    (hsamp : work < 2 ^ 123 → sampleErr ≤ work / 2 ^ 129) :
    min 1 (rootErr + sampleErr) ≤ work / 2 ^ 123 := by
  by_cases hw : (2 : ℝ) ^ 123 ≤ work
  · refine (min_le_left 1 _).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  · have hlt : work < 2 ^ 123 := not_le.mp hw
    have hs := hsamp hlt
    have hsplit : min 1 (rootErr + sampleErr) ≤ min 1 rootErr + sampleErr := by
      by_cases hr1 : rootErr ≤ 1
      · rw [min_eq_right hr1]; exact min_le_right 1 _
      · rw [min_eq_left (le_of_not_ge hr1)]
        exact (min_le_left 1 _).trans (by linarith)
    have hsum : (63 / 2 : ℝ) * work / 2 ^ 128 + work / 2 ^ 129 = work / 2 ^ 123 := by ring
    linarith

/-- Whenever `Q ≤ work < 2^123`, the full adaptive `SampleRomBad` bound
`(Q * (Q - 1) / 2) * rejectRate^8 + collisionBound Q` is at most `work / 2^129` (in fact
`≤ work / 2^133`). -/
theorem sampleRomBad_bound_le_headroom {Q : ℕ} {work : ℝ}
    (hQw : (Q : ℝ) ≤ work) (hw : work < 2 ^ 123) :
    ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 + collisionBound Q ≤
      work / 2 ^ 129 := by
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hQlt : (Q : ℝ) < 2 ^ 123 := lt_of_le_of_lt hQw hw
  have hr8 : ChallengerUniform.rejectRate ^ 8 ≤ 1 / (2 : ℝ) ^ 256 := by
    have := pow_le_pow_left₀ rejectRate_nonneg rejectRate_le_inv_two_pow_32 8
    refine this.trans (le_of_eq (by norm_num))
  have hpart1 : ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 ≤
      (Q : ℝ) ^ 2 / 2 ^ 257 := by
    have hq : (Q : ℝ) * ((Q : ℝ) - 1) / 2 ≤ (Q : ℝ) ^ 2 / 2 := by nlinarith
    have hq0 : 0 ≤ (Q : ℝ) * ((Q : ℝ) - 1) / 2 := by
      cases Q with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 = ((m : ℝ) + 1) * (m : ℝ) / 2 := by
          push_cast; ring
        rw [this]; positivity
    calc ((Q : ℝ) * ((Q : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8
        ≤ ((Q : ℝ) ^ 2 / 2) * (1 / (2 : ℝ) ^ 256) :=
          mul_le_mul hq hr8 (pow_nonneg rejectRate_nonneg 8) (by positivity)
      _ = (Q : ℝ) ^ 2 / 2 ^ 257 := by ring
  rw [collisionBound_eq]
  have hQ1 : (Q : ℝ) + 1 ≤ 2 ^ 123 := by
    have hQnat : Q < 2 ^ 123 := by exact_mod_cast hQlt
    exact_mod_cast (by omega : Q + 1 ≤ 2 ^ 123)
  have hsq : (Q : ℝ) ^ 2 ≤ (Q : ℝ) * 2 ^ 123 := by nlinarith
  have hmul : (Q : ℝ) * ((Q : ℝ) + 1) ≤ (Q : ℝ) * 2 ^ 123 := by nlinarith
  have hsum : (Q : ℝ) ^ 2 / 2 ^ 257 + (Q : ℝ) * ((Q : ℝ) + 1) / 2 ^ 257 ≤ work / 2 ^ 129 := by
    have h1 : (Q : ℝ) ^ 2 / 2 ^ 257 + (Q : ℝ) * ((Q : ℝ) + 1) / 2 ^ 257 ≤
        (2 * ((Q : ℝ) * 2 ^ 123)) / 2 ^ 257 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 * ((Q : ℝ) * 2 ^ 123)) / 2 ^ 257 ≤ work / 2 ^ 129 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h1.trans h2
  linarith

private theorem three_div_two_pow_le_inv_two_pow_129 {k : ℕ} (hk : 131 ≤ k) :
    (3 : ℝ) / 2 ^ k ≤ 1 / 2 ^ 129 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (3 : ℝ) * 2 ^ 129 ≤ (2 : ℝ) ^ 2 * 2 ^ 129 := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ 129 := by positivity
    nlinarith
  have h2 : (2 : ℝ) ^ 2 * 2 ^ 129 = (2 : ℝ) ^ 131 := by rw [← pow_add]
  have h3 : (2 : ℝ) ^ 131 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  linarith

/-- Whenever `Q_draws ≤ work`, `3 * Q_draws * rejectProb 64 ≤ work / 2^129` (in fact
`≤ 3 * work / 2^2048`), strictly absorbed with over 1917 bits of margin! -/
theorem sampleBound64_draws_le_headroom {Q_draws : ℕ} {work : ℝ}
    (hQw : (Q_draws : ℝ) ≤ work) :
    3 * (Q_draws : ℝ) * ChallengerUniform.rejectProb 64 ≤ work / 2 ^ 129 := by
  have h64 := le_of_lt sampleBound64_perDraw_exact.2.2
  have hnn : (0 : ℝ) ≤ work := (Nat.cast_nonneg Q_draws).trans hQw
  have h1 : 3 * (Q_draws : ℝ) * ChallengerUniform.rejectProb 64 ≤
      work * (3 / (2 : ℝ) ^ 2048) := by
    calc 3 * (Q_draws : ℝ) * ChallengerUniform.rejectProb 64
        ≤ 3 * work * ChallengerUniform.rejectProb 64 :=
          mul_le_mul_of_nonneg_right (by linarith) (rejectProb_nonneg 64)
      _ ≤ 3 * work * (1 / (2 : ℝ) ^ 2048) := mul_le_mul_of_nonneg_left h64 (by positivity)
      _ = work * (3 / (2 : ℝ) ^ 2048) := by
          rw [mul_one_div, mul_comm (3 : ℝ) work, mul_div_assoc]
  have h2 : work * (3 / (2 : ℝ) ^ 2048) ≤ work * (1 / (2 : ℝ) ^ 129) :=
    mul_le_mul_of_nonneg_left (three_div_two_pow_le_inv_two_pow_129 (by decide)) hnn
  have h3 : work * (1 / (2 : ℝ) ^ 129) = work / 2 ^ 129 := mul_one_div _ _
  exact h1.trans (h2.trans (le_of_eq h3))

/-- Whenever `Q_draws ≤ work`, `3 * Q_draws * rejectProb 256 ≤ work / 2^129` (with over 8061 bits
of margin!). -/
theorem sampleBound256_draws_le_headroom {Q_draws : ℕ} {work : ℝ}
    (hQw : (Q_draws : ℝ) ≤ work) :
    3 * (Q_draws : ℝ) * ChallengerUniform.rejectProb ChallengerState.rejectionFuel ≤
      work / 2 ^ 129 := by
  have h256 := le_of_lt sampleBound256_perDraw_exact.2.2
  have hnn : (0 : ℝ) ≤ work := (Nat.cast_nonneg Q_draws).trans hQw
  have h1 : 3 * (Q_draws : ℝ) * ChallengerUniform.rejectProb ChallengerState.rejectionFuel ≤
      work * (3 / (2 : ℝ) ^ 8192) := by
    calc 3 * (Q_draws : ℝ) * ChallengerUniform.rejectProb ChallengerState.rejectionFuel
        ≤ 3 * work * ChallengerUniform.rejectProb ChallengerState.rejectionFuel :=
          mul_le_mul_of_nonneg_right (by linarith) (rejectProb_nonneg _)
      _ ≤ 3 * work * (1 / (2 : ℝ) ^ 8192) := mul_le_mul_of_nonneg_left h256 (by positivity)
      _ = work * (3 / (2 : ℝ) ^ 8192) := by
          rw [mul_one_div, mul_comm (3 : ℝ) work, mul_div_assoc]
  have h2 : work * (3 / (2 : ℝ) ^ 8192) ≤ work * (1 / (2 : ℝ) ^ 129) :=
    mul_le_mul_of_nonneg_left (three_div_two_pow_le_inv_two_pow_129 (by decide)) hnn
  have h3 : work * (1 / (2 : ℝ) ^ 129) = work / 2 ^ 129 := mul_one_div _ _
  exact h1.trans (h2.trans (le_of_eq h3))

/-! ### Two-Key Weak-Verifier Headroom & Explicit ROM-Gap Absorption -/

section TwoKeyWeakHeadroom

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth Ix.Cert.Aggr.RecursionPcdKinds
open Ix.Cert.Aggr.MultiStarkAggrPcd
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned
open Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
  Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak (fixedCheckWeakOf)

private theorem aiurProfile_shards_le_sg (k : Key) : (aiurProfile k).bounds.shards ≤ 2 ^ 16 := by
  unfold aiurProfile aiurBounds
  cases Pinned.pinnedBuild k <;> simp [aiurBoundsOf, aiurSizeBounds, Ix.Cert.MultiStark.MAX_BATCH_SHARDS]

private theorem min_one_add_le_add_min_one_sg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  by_cases ha1 : a ≤ 1
  · by_cases hb1 : b ≤ 1
    · rw [min_eq_right ha1, min_eq_right hb1]
      exact min_le_right 1 (a + b)
    · rw [min_eq_right ha1, min_eq_left (le_of_not_ge hb1)]
      exact (min_le_left 1 (a + b)).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge ha1)]
    have hminb : 0 ≤ min 1 b := le_min (by norm_num) hb
    exact (min_le_left 1 (a + b)).trans (by linarith)

private theorem simBound_nonneg_sg (NT SQ Qc Wc : ℕ) :
    0 ≤ Ix.Cert.Aggr.RecursionPinnedTight.simBound NT SQ Qc Wc := by
  unfold Ix.Cert.Aggr.RecursionPinnedTight.simBound Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLossCost
  have h1 : (0 : ℝ) ≤ ((5 * Qc + SQ : ℕ) : ℝ) / 2 ^ 128 := by positivity
  have h2 : (0 : ℝ) ≤ 3 * ((Wc + Qc * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by positivity
  have h3 : (0 : ℝ) ≤ ((Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ)) / 2 ^ 256 := by
    have hsq : (Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ) = (Qc : ℝ) ^ 2 := by ring
    rw [hsq]; positivity
  have h4 : (0 : ℝ) ≤
      1 / 2 ^ 256 * ((Wc + Qc * 9 : ℕ) : ℝ) * (((Wc + Qc * 9 : ℕ) : ℝ) + 1) / 2 := by
    positivity
  linarith

private theorem twoKeyTightErr_nonneg_sg (PA PV : Profile) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (NS ND Q : ℕ) (W : Bool → ℕ) (b : Bool) :
    0 ≤ twoKeyTightErr PA PV sysA sysV TA TV NS ND Q W b := by
  unfold twoKeyTightErr keyTightErr
  exact simBound_nonneg_sg _ _ _ _

/-- **Two-key weak-verifier root error with explicit `work / 2^129` headroom inside `work / 2^123`:**
proves `min 1 (∑ i, twoKeyTightErr ... i) ≤ (63 / 2) * work / 2^128`, saving `work / 2^129` below
`work / 2^123 = 32 * work / 2^128` to absorb the full ROM rejection-sampling & collision gap. -/
theorem twoKeyTightErr_sum_with_headroom_weak
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (Q : ℕ) (W : Bool → ℕ) :
    let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV children calls
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    min 1 (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W i) ≤
      (63 / 2 : ℝ) * (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 128 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, -, hksA, hTA, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, -, hksV, hTV, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkV' htsV
  have hSA : (aiurProfile kA).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le_sg kA
  have hSV : (aiurProfile kV).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le_sg kV
  have hNTA : fixedRootQueries starkModel (sysA.withFixedCommit default) TA ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTA
  have hNTV : fixedRootQueries starkModel (sysV.withFixedCommit default) TV ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTV
  have hqA : (sysA.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwA hksA
  have hqV : (sysV.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwV hksV
  set R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    hvA hvV children calls
  set NTA := fixedRootQueries starkModel (sysA.withFixedCommit default) TA
  set NTV := fixedRootQueries starkModel (sysV.withFixedCommit default) TV
  set NA := ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
    (aiurProfile kA).bounds.shards
  set NV := ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
    (aiurProfile kV).bounds.shards
  set NS := NTA + NTV
  set ND := R.verifier.queries
  have hND_eq : ND = max (NTA + NA) (NTV + NV) := by
    change Finset.univ.sup (fun b : Bool =>
      (twoKeyVerifiersWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        hvA hvV b).queries) = _
    have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
    rw [huniv, Finset.sup_insert, Finset.sup_singleton]
    simp only [twoKeyVerifiersWeak, fixedNodeVerifierWeak, nodeQueries, NTA, NTV, NA, NV]
    rfl
  have hNA_le : NA ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NA = ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
      (aiurProfile kA).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSA (by omega)) 2304
  have hNV_le : NV ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NV = ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
      (aiurProfile kV).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSV (by omega)) 2304
  have hB : NS + ND ≤ 2 ^ 48 := by rw [hND_eq]; omega
  have hSQA : (aiurProfile kA).bounds.shards *
      shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysA.withFixedCommit default) (aiurProfile kA).bounds NTA hSA
    have hle : NTA + (NTA + NA) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hSQV : (aiurProfile kV).bounds.shards *
      shardQueriesPinnedSponge (sysV.withFixedCommit default) (aiurProfile kV).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysV.withFixedCommit default) (aiurProfile kV).bounds NTV hSV
    have hle : NTV + (NTV + NV) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hA : min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W true) ≤
      (63 / 4 : ℝ) * (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 128 := by
    have h0 := simBound_setup_with_headroom (aiurProfile kA).bounds.shards NTA
      ((aiurProfile kA).bounds.shards *
        shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32)
      NS ND Q (W true) hSA hB (by omega) hSQA
    refine h0.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W true ≤ (NS + Q) + ND + max (W true) (W false))
  have hV : min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W false) ≤
      (63 / 4 : ℝ) * (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 128 := by
    have h0 := simBound_setup_with_headroom (aiurProfile kV).bounds.shards NTV
      ((aiurProfile kV).bounds.shards *
        shardQueriesPinnedSponge (sysV.withFixedCommit default) (aiurProfile kV).bounds.toBounds 32)
      NS ND Q (W false) hSV hB (by omega) hSQV
    refine h0.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W false ≤ (NS + Q) + ND + max (W true) (W false))
  have hsum : (∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W i) =
      twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W true +
      twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W false := by
    rw [Fintype.sum_bool]
  change min 1 (∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W i) ≤
    (63 / 2 : ℝ) * (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 128
  rw [hsum]
  refine (min_one_add_le_add_min_one_sg
    (twoKeyTightErr_nonneg_sg _ _ _ _ _ _ _ _ _ _ true)
    (twoKeyTightErr_nonneg_sg _ _ _ _ _ _ _ _ _ _ false)).trans ?_
  have hring : (63 / 4 : ℝ) * (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 128 +
      (63 / 4 : ℝ) * (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 128 =
      (63 / 2 : ℝ) * (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 128 := by ring
  linarith

/-- **Explicit 123-bit absorption of `SampleBound 64` (`Q_draws` ext3/base draws) alongside the
two-key weak-verifier tight root error:**
`min 1 (∑ i, twoKeyTightErr ... i + 3 * Q_draws * rejectProb 64) ≤ work / 2^123`. -/
theorem twoKeyTightErr_add_sampleBound64_bits_123_weak
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (Q : ℕ) (W : Bool → ℕ) (Q_draws : ℕ)
    (hdraws : Q_draws ≤ (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV + Q) +
      (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        hvA hvV children calls).verifier.queries + max (W true) (W false)) :
    let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV children calls
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    min 1 ((∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W i) + 3 * (Q_draws : ℝ) * ChallengerUniform.rejectProb 64) ≤
      (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  have hroot := twoKeyTightErr_sum_with_headroom_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
    children calls Q W
  have hQw : (Q_draws : ℝ) ≤
      (((fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV + Q) +
        (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls).verifier.queries + max (W true) (W false) : ℕ) : ℝ) := by
    exact_mod_cast hdraws
  exact romGap_absorbed_123 hroot
    (mul_nonneg (by positivity) (rejectProb_nonneg 64))
    (fun _ => sampleBound64_draws_le_headroom hQw)

/-- **Explicit 123-bit absorption of `SampleBound 256` (`Q_draws` ext3/base draws) alongside the
two-key weak-verifier tight root error:**
`min 1 (∑ i, twoKeyTightErr ... i + 3 * Q_draws * rejectProb 256) ≤ work / 2^123`. -/
theorem twoKeyTightErr_add_sampleBound256_bits_123_weak
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (Q : ℕ) (W : Bool → ℕ) (Q_draws : ℕ)
    (hdraws : Q_draws ≤ (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV + Q) +
      (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        hvA hvV children calls).verifier.queries + max (W true) (W false)) :
    let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV children calls
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    min 1 ((∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W i) +
      3 * (Q_draws : ℝ) * ChallengerUniform.rejectProb ChallengerState.rejectionFuel) ≤
      (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  have hroot := twoKeyTightErr_sum_with_headroom_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
    children calls Q W
  have hQw : (Q_draws : ℝ) ≤
      (((fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV + Q) +
        (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls).verifier.queries + max (W true) (W false) : ℕ) : ℝ) := by
    exact_mod_cast hdraws
  exact romGap_absorbed_123 hroot
    (mul_nonneg (by positivity) (rejectProb_nonneg _))
    (fun _ => sampleBound256_draws_le_headroom hQw)

/-- **Explicit 123-bit absorption of the full adaptive `SampleRomBad` event (`HasTwoAllNonCan ∨
HasBad badQ`) across the ENTIRE `twoKeyRecSystemWeak` experiment (`Q_tot = NS + Q + R.queries`):**
`min 1 (∑ i, twoKeyTightErr ... i + (Q_tot*(Q_tot-1)/2) * rejectRate^8 + collisionBound Q_tot) ≤ work / 2^123`. -/
theorem twoKeyTightErr_add_sampleRomBad_bits_123_weak
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (Q : ℕ) (W : Bool → ℕ) :
    let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV children calls
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let Qtot := (NS + Q) + R.verifier.queries
    min 1 ((∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W i) +
      (((Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 +
        collisionBound Qtot)) ≤
      (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  have hroot := twoKeyTightErr_sum_with_headroom_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
    children calls Q W
  set R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    hvA hvV children calls
  set NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
    fixedRootQueries starkModel (sysV.withFixedCommit default) TV
  set Qtot := (NS + Q) + R.verifier.queries
  have hQw : (Qtot : ℝ) ≤ (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Qtot ≤ (NS + Q) + R.verifier.queries + max (W true) (W false))
  have hs_nn : 0 ≤ ((Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 +
      collisionBound Qtot := by
    have h1 := mul_nonneg (choose2_real_nonneg Qtot) (pow_nonneg rejectRate_nonneg 8)
    have h2 : 0 ≤ collisionBound Qtot := by
      rw [collisionBound_eq]; positivity
    linarith
  exact romGap_absorbed_123 hroot hs_nn (fun hw => sampleRomBad_bound_le_headroom hQw hw)

end TwoKeyWeakHeadroom

/-! ## Section 5: Weak-Mirror-Free Child Bridge (`Row11BufferBound` + `ChildWeak` → `VmChildStatement16`) -/

section WeakChildBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.MultiStarkAggrPcd
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (Digest16 ClaimsFor claimFp batchClaimsFp)
open Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
  Cryptix.CertiFRI.P3.GoldilocksExt3

private theorem exists_root_of_isVmNode_sg {kA kV : Key} {n : ByteNode}
    (hV : IsVmNode kA kV n) : ∃ d, n.1 = encodeKey (keyWith kV d) := by
  unfold IsVmNode familyIdx at hV
  split at hV
  · cases hV
  · split at hV
    · assumption
    · cases hV

private theorem keyOk_keyWith_sg (k : Key) (d d' : Digest) :
    Pinned.keyOk (keyWith k d) = Pinned.keyOk (keyWith k d') := by
  unfold Pinned.keyOk
  congr 1
  congr 1
  congr 1
  unfold Pinned.keyAdmissionOk Pinned.pinnedBuild Key.buildSystem
  by_cases h : (k.params.capHeight != 0) = true
  · simp [keyWith, h]
  · simp only [keyWith, h, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    rfl

private theorem keyOk_family_sg {k : Key} {r : Digest} (h : k.preprocessedCommit = some #[r])
    (hk : Pinned.keyOk k = true) (d : Digest) : Pinned.keyOk (keyWith k d) = true := by
  have hself : keyWith k r = k := by
    show { k with preprocessedCommit := some #[r] } = k
    rw [← h]
  rw [keyOk_keyWith_sg k d r, hself]
  exact hk

private theorem batchPolicyOk_keyWith_sg (k : Key) (e : Digest) (messagesBytes proofBytes : ByteArray) :
    Pinned.batchPolicyOk (keyWith k e) messagesBytes proofBytes =
      Pinned.batchPolicyOk k messagesBytes proofBytes := rfl

private theorem facts_of_accepted_leaf_weak {kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    (hks : kV.toPinnedSystem = some sysV)
    (hroot : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith kV d)) = some (keyWith kV d))
    (hfixed : sysV.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {e : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile kV).verifyBytesPinnedWeakOf G (encodeKey (keyWith kV e))
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOk kV o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    Pinned.messagesOk kV pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOk kV pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sysV.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sysV.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith kV d).toPinnedSystem = some (sysV.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOfWith (qlog := fun _ => 0)
    hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOfWith (qlog := fun _ => 0)
    hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hacc
  rw [hdecK e] at hk'
  cases hk'
  rw [hsys e] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [Pinned.batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOfWith, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild kV = some sysV := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    have := Ix.Cert.IxVMBridge.lookupRowsBudget_lt sysV (Pinned.aiurSizeBounds kV)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hcl]
    simp [hcc]

/-- **16-word (`512-bit B2M16`) leaf facts for a compiled IxVM child preamble:** exact
`Digest16` / `claimFp` counterpart to `Ix.Cert.Aggr.RecursionConsumer.LeafFacts`. -/
def LeafFacts16 (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idx : ℕ) (d : Digest16) (pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest) : Prop :=
  BatchStatementHoldsFieldPlainBase starkModel sysV TV Goldilocks.toZMod (aiurProfile kV).bounds
      pre ∧
    Pinned.messagesOk kV pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOk kV pre = true ∧
    (∀ q ∈ shardPairs pre, (sysV.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sysV.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
    batchClaimsFp pre = [claimFp idx d]

/-- **16-word (`512-bit B2M16`) IxVM child statement:** exact `Digest16` / `ClaimsFor`
counterpart to `Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement`. -/
def VmChildStatement16 (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (c : ByteNode) : Prop :=
  IsVmNode kA kV c → ∀ d : Digest16, ClaimsFor idx d c.2.1 →
    LeafFacts16 kV sysV TV idx d (pinnedBatchOf c.2.2).batch.preamble

/-- **Weak-verifier analogue of `NativeRootConsumer.vmChildStatement_of_pinned`:**
a kind-0 IxVM child accepted by `Pinned.verifyBatchBytesPinnedWeak` with `VmChildHolds` directly
satisfies `VmChildStatement16` (all of `LeafFacts16`: message policy, `MAX_BATCH_ROWS` bound,
preprocessed heights, two-adicity, lookup-row budget, and single claim). -/
theorem vmChildStatement_of_pinnedWeak {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) (hkey : Pinned.keyOk kV = true) {c : ByteNode}
    (hpin : ∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
      Pinned.verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true)
    (hH : VmChildHolds kA kV sysV TV c) : VmChildStatement16 kA kV sysV TV idx c := by
  intro hV d hcl
  obtain ⟨e, he⟩ := exists_root_of_isVmNode_sg hV
  have hk : decodeKey c.1 = some (keyWith kV e) := he ▸ hdecK e
  have hweak := hpin _ hk (keyOk_family_sg hrootV hkey e)
  unfold Pinned.verifyBatchBytesPinnedWeak Pinned.verifyBatchBytesPinnedQ at hweak
  rw [hk] at hweak
  simp only [Bool.and_eq_true] at hweak
  obtain ⟨⟨-, hpol⟩, hv⟩ := hweak
  rw [batchPolicyOk_keyWith_sg] at hpol
  obtain ⟨-, -, _, -, hbs, -⟩ := Pinned.keyOk_checks hkey
  rw [Pinned.aiurProfile_keyWith hbs e, ← Cryptix.CertiFRI.Stark.Profile.verifyBytesPinnedOf_keyedDigestWith,
    he] at hv
  obtain ⟨hm, hr, hh, ht, hl, hc⟩ :=
    facts_of_accepted_leaf_weak (o := (c.2.1, Pinned.proofMessagesBytes c.2.2, c.2.2))
      hsV hrootV hdecK hfixed hv hpol
  exact ⟨hH hV, hm, hr, hh, ht, hl, hc idx d hcl⟩

/-- **Weak-mirror-free child bridge (`Row11BufferBound` wire sizes `≤ 2^64` + `ChildWeak`):**
composes `Row11.verifyBatchBytesPinnedWeak_of_childAccepted_wireSizes` (discharging all 4 Row-11
challenger-buffer bounds AND all Row-5/Row-13 `restDerivedBQ` checks) directly into
`Pinned.verifyBatchBytesPinnedWeak` and `VmChildStatement16` — ZERO `MirrorRunnableFull` and ZERO
`< 2^40` `streamsFit` guard required! -/
theorem vmChildStatement_of_childAccepted_wireSizes {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) (hkey : Pinned.keyOk kV = true)
    (hunsegV : Pinned.keyHasUnsegmentedRom kV = false)
    (hwtV : WireBridge.keyRowWeightsMirrorOk kV = true)
    {dV dA : Digest32Words} {c : ByteNode} {len : ℕ}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List c.1.data.toList)
      (ofUInt8List c.2.1.data.toList) (ofUInt8List c.2.2.data.toList) = 1)
    (hkb : c.1.size ≤ WireBridge.Row11.wireSizeCap)
    (hpb : c.2.2.size ≤ WireBridge.Row11.wireSizeCap)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim = len)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true)
    (hclaim : ∀ k, decodeKey c.1 = some k → Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true)
    (hH : VmChildHolds kA kV sysV TV c) :
    (∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
      Pinned.keyHasUnsegmentedRom k = false →
      WireBridge.keyRowWeightsMirrorOk k = true →
      Pinned.verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true) ∧
    VmChildStatement16 kA kV sysV TV idx c := by
  have hpin : ∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
      Pinned.keyHasUnsegmentedRom k = false →
      WireBridge.keyRowWeightsMirrorOk k = true →
      Pinned.verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true := fun k hk hke hunseg hwt =>
    WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_wireSizes
      hacc hkb hpb hone hlen hk hke hunseg hwt hbounds (hclaim k hk)
  refine ⟨hpin, fun hV => ?_⟩
  obtain ⟨e, he⟩ := exists_root_of_isVmNode_sg hV
  exact vmChildStatement_of_pinnedWeak hsV hrootV hdecK hfixed hkey
    (fun k hk hke => by
      have heq : k = keyWith kV e := Option.some.inj (hk.symm.trans (he ▸ hdecK e))
      have hunseg : Pinned.keyHasUnsegmentedRom k = false := by
        rw [heq, keyHasUnsegmentedRom_keyWith]; exact hunsegV
      have hwt : WireBridge.keyRowWeightsMirrorOk k = true := by
        rw [heq]; exact hwtV
      exact hpin k hk hke hunseg hwt)
    hH hV

/-- **Weak-mirror-free child bridge from Aiur batch row bounds (`rows ≤ MAX_BATCH_ROWS = 2^39`):**
connects `StarkIO::read_byte_stream`'s `≤ 8 * rows + 7` byte bound (`rows ≤ 2^39`) directly to
`Pinned.verifyBatchBytesPinnedWeak` and `VmChildStatement16`. -/
theorem vmChildStatement_of_childAccepted_rowBound {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) (hkey : Pinned.keyOk kV = true)
    (hunsegV : Pinned.keyHasUnsegmentedRom kV = false)
    (hwtV : WireBridge.keyRowWeightsMirrorOk kV = true)
    {dV dA : Digest32Words} {c : ByteNode} {len rowsK rowsP : ℕ}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List c.1.data.toList)
      (ofUInt8List c.2.1.data.toList) (ofUInt8List c.2.2.data.toList) = 1)
    (hrowsK : rowsK ≤ MAX_BATCH_ROWS) (hkb : c.1.size ≤ 8 * rowsK + 7)
    (hrowsP : rowsP ≤ MAX_BATCH_ROWS) (hpb : c.2.2.size ≤ 8 * rowsP + 7)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim = len)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true)
    (hclaim : ∀ k, decodeKey c.1 = some k → Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true)
    (hH : VmChildHolds kA kV sysV TV c) :
    (∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
      Pinned.keyHasUnsegmentedRom k = false →
      WireBridge.keyRowWeightsMirrorOk k = true →
      Pinned.verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true) ∧
    VmChildStatement16 kA kV sysV TV idx c :=
  vmChildStatement_of_childAccepted_wireSizes hsV hrootV hdecK hfixed hkey hunsegV hwtV hacc
    (WireBridge.Row11.wireSize_of_batchRowBound hrowsK hkb)
    (WireBridge.Row11.wireSize_of_batchRowBound hrowsP hpb)
    hone hlen hbounds hclaim hH

/-- **Weak-mirror-free child bridge from single-trace Goldilocks height (`logDegree ≤ 30`):**
simultaneously derives `VerifierEntries.streamFits`, `Pinned.verifyBatchBytesPinnedWeak`, and
`VmChildStatement16`. -/
theorem vmChildStatement_of_childAccepted_traceHeight {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) (hkey : Pinned.keyOk kV = true)
    (hunsegV : Pinned.keyHasUnsegmentedRom kV = false)
    (hwtV : WireBridge.keyRowWeightsMirrorOk kV = true)
    {dV dA : Digest32Words} {c : ByteNode} {len logK logP : ℕ}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List c.1.data.toList)
      (ofUInt8List c.2.1.data.toList) (ofUInt8List c.2.2.data.toList) = 1)
    (hlogK : logK ≤ 30) (hkb : c.1.size ≤ 8 * 2 ^ logK + 7)
    (hlogP : logP ≤ 30) (hpb : c.2.2.size ≤ 8 * 2 ^ logP + 7)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim = len)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true)
    (hclaim : ∀ k, decodeKey c.1 = some k → Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true)
    (hH : VmChildHolds kA kV sysV TV c) :
    VerifierEntries.streamFits (ofBytes c.1.data.toList) VerifierEntries.streamLimit = true ∧
    VerifierEntries.streamFits (ofBytes c.2.2.data.toList) VerifierEntries.streamLimit = true ∧
    (∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
      Pinned.keyHasUnsegmentedRom k = false →
      WireBridge.keyRowWeightsMirrorOk k = true →
      Pinned.verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true) ∧
    VmChildStatement16 kA kV sysV TV idx c := by
  have hfitK := WireBridge.Row11.streamFits_of_traceRows_le_2p30
    (Nat.pow_le_pow_right (by decide) hlogK) hkb
  have hfitP := WireBridge.Row11.streamFits_of_traceRows_le_2p30
    (Nat.pow_le_pow_right (by decide) hlogP) hpb
  obtain ⟨hpin, hstmt⟩ := vmChildStatement_of_childAccepted_wireSizes hsV hrootV hdecK hfixed hkey
    hunsegV hwtV hacc (WireBridge.Row11.wireSize_of_streamFits hfitK).2
    (WireBridge.Row11.wireSize_of_streamFits hfitP).2 hone hlen hbounds hclaim hH
  exact ⟨hfitK, hfitP, hpin, hstmt⟩

end WeakChildBridge

/-! ## Section 6: End-to-End Weak-Mirror-Free & Explicitly-ROM-Quantified Compiled-IxVM Aggregation
(`handwritten_aggr` & `fixed_ixvm_aggr`) -/

section EndToEndCompiledIxVMStrictGap

universe w u

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Ix.Cert.Aggr Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth Ix.Cert.Aggr.RecursionPcdKinds
open Ix.Cert.Aggr.MultiStarkAggrPcd
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest16 ClaimsFor callableIndexFast)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
   activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (CertifiedIxVMLinkedBelow effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
  (VerifiedIxVMProgramBoundedArgs VerifiedIxVMProgramFields16Bounded IxVMCompiledConclusion
   rootChecksFields16B rootFactsFields16_of_checks rootFactsFields16_of_checks_result
   compiledIxVMConclusion_of_fieldPlainBase_bounded)
open IxCCAiur.IxVM.CompiledEndToEnd (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold)
open IxCCAiur.IxVM.CompiledDriverBridge
  (linkTypedWithEnv_prepared_entries_eq certifiedIxVMLinkedBelow_of_driverCertifiedOpt
   bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq)
open Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
  Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak (fixedCheckWeakOf)

set_option maxHeartbeats 800000 in
/-- **Core ROM-quantified weak-verifier arbitrary-depth `d` 123-bit PCD engine:**
simultaneously bounds the probability that the root accepts AND EITHER `TreeFails` occurs OR the
adaptive `ByteAns` ROM rejection-sampling / collision bad event `SampleRomBad` (`HasTwoAllNonCan ∨
HasBad badQ`, ruling out BOTH `SampleBound 64` AND `SampleBound 256` exhaustion) occurs, strictly
absorbed inside `work / 2^123 + ∑ k : Fin d, κ k Q`! -/
theorem parametric_aggr_pcd_depth_weak_strictGap_bits_123 {prog : Aiur.Modules.Program Fp}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared prog)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ (TreeFails ch (root r.1) d l ∨ SampleRomBad l))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨sysA', hsA', -, -, -, hdecA', -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p h => verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hdecA hdecA' h, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, hRootAll⟩ := twoKey_rootKnowledge_tight_weak proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf TreeFails
    d hNotFails A adv Q hQ root hcl W hW NS
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hAcc hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hAcc hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  set expComp := experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
    (sysV.withFixedCommit default) TV) adv) root
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA
      (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hExpQ : expComp.QueryBound ((NS + Q) + R.verifier.queries) :=
    queryBound_experiment R.verifier (queryBound_afterSetup hS hQ) root
  have hRootProb := hRootAll children calls A adv Q W hQ root hW
  have hSampleProb := prob_sampleRomBad_le hExpQ
  have hB1 :
      prob (fun r l => (r.2 = true ∧ ¬ R.Good l (root r.1)) ∨ SampleRomBad l) expComp [] ≤
        (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
    have hsum :
        prob (fun r l => (r.2 = true ∧ ¬ R.Good l (root r.1)) ∨ SampleRomBad l) expComp [] ≤
          (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
            (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
            NS R.verifier.queries Q W i) +
          (((((NS + Q) + R.verifier.queries : ℕ) : ℝ) *
              ((((NS + Q) + R.verifier.queries : ℕ) : ℝ) - 1) / 2) *
            ChallengerUniform.rejectRate ^ 8 +
            collisionBound ((NS + Q) + R.verifier.queries)) :=
      (prob_or_le (fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
        (fun _ l => SampleRomBad l) expComp []).trans (add_le_add hRootProb hSampleProb)
    exact (le_min (prob_le_one _ _ _) hsum).trans
      (twoKeyTightErr_add_sampleRomBad_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
        children calls Q W)
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => (r.2 = true ∧ ¬ R.Good l (root r.1)) ∨ SampleRomBad l)
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m)
    fun r l hout ⟨hacc, hEv⟩ => ?_).trans
      (add_le_add hB1 (prob_exists_key_le _ _ _ fun k => hlev k.1))
  rcases hEv with hF | hBad
  · by_cases hG : R.Good l (root r.1)
    · refine Or.inr ?_
      by_contra hno
      have hAcc : Accepts R.verifier l (root r.1) :=
        accepts_of_outcome (root_stays_after hout hacc)
      have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
        (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
      exact hNotFails Valid (pruneLeaves (IsVmNode kA kV) ch) l (root r.1)
        (fun p n hp hm => hall p hp n (nodeAt_pruneLeaves hm))
        (fun l' n hv hV => hLeaf n hV (hleaf l' n hv hV))
        (fun l' n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l' n hv hL)
        (fun l' n hL => pruneLeaves_of_leaf hL)
        hF
    · exact Or.inl (Or.inl ⟨hacc, hG⟩)
  · exact Or.inl (Or.inr hBad)

private theorem programLink_of_cert_exact_sg
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  have hsem := Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id
    cert := cert
    callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
        Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩⟩

private theorem verifiedProg_cast_sg
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgs source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgs source entry argsOf c₁ := by
  cases hEq; exact h

/-- Compiled-IxVM leaf validity predicate (`SetTheory V`). -/
def CompiledIxVMLeafValid (V : Type w) [Ix.Kernel.SetTheory V]
    (kA kV : Key) (idxV : ℕ) (n : ByteNode) : Prop :=
  IsVmNode kA kV n → ∀ dd : Digest16, ClaimsFor idxV dd n.2.1 → IxVMCompiledConclusion V dd

/-- Compiled-IxVM tree failure event at depth `≤ d`: some kind-0 compiled-IxVM leaf fails
`IxVMCompiledConclusion V`. -/
def CompiledIxVMTreeFails (V : Type w) [Ix.Kernel.SetTheory V]
    (kA kV : Key) (idxV : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode) (n₀ : ByteNode) (d : ℕ)
    (l : Log ByteAns) : Prop :=
  ∃ (p : List ℕ) (n : ByteNode) (dd : Digest16),
    p.length ≤ d ∧ nodeAt children l n₀ p = some n ∧
    IsVmNode kA kV n ∧ ClaimsFor idxV dd n.2.1 ∧ ¬ IxVMCompiledConclusion V dd

private theorem compiledIxVMLeafValid_of_vmChildStatement (V : Type w) [Ix.Kernel.SetTheory V]
    {sourceV : Generic.Source Fp} {entryV : String} {groupsV : List (String × List String)}
    {idV : String → Except String Nat} {certV : CompiledCertOf sourceV entryV idV}
    {exV : Aiur.Execution.Export Fp} {idxV : ℕ}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    (hProg : VerifiedIxVMProgramFields16Bounded sourceV entryV certV)
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    {n : ByteNode}
    (hStmt : VmChildStatement16 kA kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV n) :
    CompiledIxVMLeafValid V kA kV idxV n := by
  intro hV dd hcl
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hrootV
  obtain ⟨_, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_sg hbV hexV hkV hsV (rootFactsFields16_of_checks hrootV)
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields16_of_checks_result hrootV)
  have hProgL : VerifiedIxVMProgramFields16Bounded sourceV entryV L.cert :=
    verifiedProg_cast_sg hLcert hProg
  obtain ⟨hS, hm, hr, hh, ht, hl, hc⟩ := hStmt hV dd hcl
  exact compiledIxVMConclusion_of_fieldPlainBase_bounded V L hProgL hLUnit
    hS hm hr hh ht hl hc

private theorem not_compiledIxVMTreeFails_of_valid (V : Type w) [Ix.Kernel.SetTheory V]
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop}
    {ch : Log ByteAns → ByteNode → List ByteNode} {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n) :
    ¬ CompiledIxVMTreeFails V kA kV idxV ch n₀ d l := by
  rintro ⟨p, n, dd, hp, hn, hV, hcl, hnot⟩
  exact hnot (hleaf l n (hall p n hp hn) hV hV dd hcl)

private theorem vm_key_facts_sg {vkV : ByteArray} {kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) :
    kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV] ∧
      (∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e)) ∧
      sysV.FixedOk := by
  obtain ⟨sysV', hsV', -, hroot, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysV'
  obtain ⟨hw, hck, -, -, -, -, -, -, -, hadm, -, -, -⟩ := checked_hyps hchkV' htsV
  exact ⟨hroot,
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck,
    (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1⟩

/-- **End-to-End Weak-Mirror-Free & Explicitly-ROM-Quantified `handwritten_aggr`
(`MultiStark.aggregateProgram`) × Certified Compiled IxVM 123-Bit Depth-`d` PCD Theorem:**
Composes:
1. `Row11BufferBound` (all 4 Row-11 BLAKE3 challenger-buffer bounds from `≤ 2^64` wire sizes,
   `MAX_BATCH_ROWS = 2^39`, and single-trace `logDegree ≤ 30`),
2. `ChildWeak` (Rows 5 & 13 unconditional, `restDerivedBQ` discharged — ZERO `MirrorRunnableFull`),
3. `MultiStarkAggrPcd` §§7–8 (`Pinned.verifyBatchBytesPinnedWeak` 123-bit PCD),
4. Certified compiled-IxVM leaf soundness (`IxVMCompiledConclusion V`), and
5. Explicit `SampleRomBad` (`SampleBound 64` & `SampleBound 256` rejection-sampling failure +
   transcript collision) quantified directly inside the `ByteAns` ROM experiment and strictly
   absorbed inside `work / 2^123 + ∑ k : Fin d, κ k Q`! -/
theorem handwritten_aggr_compiledIxVM_strictGap_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    {sourceV : Generic.Source Fp} {entryV : String} {groupsV : List (String × List String)}
    {idV : String → Except String Nat} {certV : CompiledCertOf sourceV entryV idV}
    {exV : Aiur.Execution.Export Fp} {idxV : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hProgV : VerifiedIxVMProgramFields16Bounded sourceV entryV certV)
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      false true = true)
    (hkeyV : Pinned.keyOk kV = true)
    (hunsegV : Pinned.keyHasUnsegmentedRom kV = false)
    (hwtV : WireBridge.keyRowWeightsMirrorOk kV = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    (∀ (claimsBytes proofBytes : ByteArray),
      Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (dV dA : Digest32Words) (c : ByteNode) (len : ℕ),
      (∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List c.1.data.toList)
        (ofUInt8List c.2.1.data.toList) (ofUInt8List c.2.2.data.toList) = 1) →
      c.1.size ≤ WireBridge.Row11.wireSizeCap →
      c.2.2.size ≤ WireBridge.Row11.wireSizeCap →
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1 →
      u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim = len →
      Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
      (∀ k, decodeKey c.1 = some k → Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) →
      VmChildHolds kA kV sysV TV c →
      (∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
        Pinned.keyHasUnsegmentedRom k = false →
        WireBridge.keyRowWeightsMirrorOk k = true →
        Pinned.verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true) ∧
      VmChildStatement16 kA kV sysV TV idxV c) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement16 kA kV sysV TV idxV)
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                (CompiledIxVMTreeFails V kA kV idxV ch (root r.1) d l ∨ SampleRomBad l))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hrootK, hdecK, hfixedV⟩ := vm_key_facts_sg hdecV hchkV hsV
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    parametric_aggr_pcd_depth_weak_strictGap_bits_123 (prog := MultiStark.aggregateProgram)
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgram_ast_pinned, recursionProgram_ast_pinned, hvb, ?_, vA, hvA, vV, hvV, ?_⟩
  · intro dV dA c len hacc hkb hpb hone hlen hbounds hclaim hH
    exact vmChildStatement_of_childAccepted_wireSizes hsV hrootK hdecK hfixedV hkeyV hunsegV hwtV
      hacc hkb hpb hone hlen hbounds hclaim hH
  · intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS
    exact hmain preparedA argsOf execChildren children calls Class
      (VmChildStatement16 kA kV sysV TV idxV) (CompiledIxVMLeafValid V kA kV idxV) κ hK
      (fun _ _ hStmt =>
        compiledIxVMLeafValid_of_vmChildStatement V hProgV hbV hexV hkV hsV hrootV hStmt)
      (CompiledIxVMTreeFails V kA kV idxV) d
      (fun _ _ _ _ hall hleaf _ _ => not_compiledIxVMTreeFails_of_valid V hall hleaf)
      A adv Q hQ root hcl W hW

/-- **End-to-End Weak-Mirror-Free & Explicitly-ROM-Quantified `fixed_ixvm_aggr`
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure`) × Certified Compiled IxVM 123-Bit
Depth-`d` PCD Theorem.** -/
theorem fixed_ixvm_aggr_compiledIxVM_strictGap_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    {sourceV : Generic.Source Fp} {entryV : String} {groupsV : List (String × List String)}
    {idV : String → Except String Nat} {certV : CompiledCertOf sourceV entryV idV}
    {exV : Aiur.Execution.Export Fp} {idxV : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hProgV : VerifiedIxVMProgramFields16Bounded sourceV entryV certV)
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      false true = true)
    (hkeyV : Pinned.keyOk kV = true)
    (hunsegV : Pinned.keyHasUnsegmentedRom kV = false)
    (hwtV : WireBridge.keyRowWeightsMirrorOk kV = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    FixedIxvmAggregateProgramAstPinned progA = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    (∀ (claimsBytes proofBytes : ByteArray),
      Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (dV dA : Digest32Words) (c : ByteNode) (len : ℕ),
      (∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List c.1.data.toList)
        (ofUInt8List c.2.1.data.toList) (ofUInt8List c.2.2.data.toList) = 1) →
      c.1.size ≤ WireBridge.Row11.wireSizeCap →
      c.2.2.size ≤ WireBridge.Row11.wireSizeCap →
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1 →
      u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim = len →
      Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
      (∀ k, decodeKey c.1 = some k → Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) →
      VmChildHolds kA kV sysV TV c →
      (∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
        Pinned.keyHasUnsegmentedRom k = false →
        WireBridge.keyRowWeightsMirrorOk k = true →
        Pinned.verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true) ∧
      VmChildStatement16 kA kV sysV TV idxV c) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement16 kA kV sysV TV idxV)
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                (CompiledIxVMTreeFails V kA kV idxV ch (root r.1) d l ∨ SampleRomBad l))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hrootK, hdecK, hfixedV⟩ := vm_key_facts_sg hdecV hchkV hsV
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    parametric_aggr_pcd_depth_weak_strictGap_bits_123 (prog := progA)
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgramWithIxvmKeyPure_ast_pinned hprog, recursionProgram_ast_pinned, hvb, ?_,
    vA, hvA, vV, hvV, ?_⟩
  · intro dV dA c len hacc hkb hpb hone hlen hbounds hclaim hH
    exact vmChildStatement_of_childAccepted_wireSizes hsV hrootK hdecK hfixedV hkeyV hunsegV hwtV
      hacc hkb hpb hone hlen hbounds hclaim hH
  · intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS
    exact hmain preparedA argsOf execChildren children calls Class
      (VmChildStatement16 kA kV sysV TV idxV) (CompiledIxVMLeafValid V kA kV idxV) κ hK
      (fun _ _ hStmt =>
        compiledIxVMLeafValid_of_vmChildStatement V hProgV hbV hexV hkV hsV hrootV hStmt)
      (CompiledIxVMTreeFails V kA kV idxV) d
      (fun _ _ _ _ hall hleaf _ _ => not_compiledIxVMTreeFails_of_valid V hall hleaf)
      A adv Q hQ root hcl W hW

private theorem strictOk_parts_sg {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true ∧
    IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true := by
  unfold CertifiedCutoverReport.strictOk at hStrict
  simp only [Bool.and_eq_true] at hStrict
  obtain ⟨⟨hMand, hPtrB⟩, _⟩ := hStrict
  unfold evaluateCertifiedCutoverChecks at hPtrB
  dsimp only at hPtrB
  simp only [Bool.and_eq_true] at hPtrB
  exact ⟨hMand, hPtrB.2⟩

private theorem driver_strict_to_prog_and_artifact_sg
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf l.prepared.environment.source l.entry idV)
    (hDepthCap :
      groupedCallDepth MAX_BATCH_ROWS
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false MAX_BATCH_ROWS fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          MAX_BATCH_ROWS)
        0 constFold = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    VerifiedIxVMProgramFields16Bounded l.prepared.environment.source l.entry certV := by
  obtain ⟨hMand, hPtr⟩ := strictOk_parts_sg hStrict
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hmax : MAX_BATCH_ROWS = 2 ^ 39 := by decide
  rw [hmax] at hDepthCap hHfuel
  exact ⟨⟨certV.toModulesArtifact l.prepared hentries⟩,
    verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold
      (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hMand hPtr) hDepthCap hHfuel⟩

/-- **Driver-Certified End-to-End `handwritten_aggr` × Compiled IxVM Strict-Gap 123-Bit PCD:**
directly composes `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `strictOk = true` +
`CertifiedBindings23Cert` (producing `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`) with
`handwritten_aggr_compiledIxVM_strictGap_bits_123`. -/
theorem handwritten_aggr_compiledIxVM_driver_strictGap_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat} {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth MAX_BATCH_ROWS
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false MAX_BATCH_ROWS fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          MAX_BATCH_ROWS)
        0 constFold = true)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      false true = true)
    (hkeyV : Pinned.keyOk kV = true)
    (hunsegV : Pinned.keyHasUnsegmentedRom kV = false)
    (hwtV : WireBridge.keyRowWeightsMirrorOk kV = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    (∀ (claimsBytes proofBytes : ByteArray),
      Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (dV dA : Digest32Words) (c : ByteNode) (len : ℕ),
      (∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List c.1.data.toList)
        (ofUInt8List c.2.1.data.toList) (ofUInt8List c.2.2.data.toList) = 1) →
      c.1.size ≤ WireBridge.Row11.wireSizeCap →
      c.2.2.size ≤ WireBridge.Row11.wireSizeCap →
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1 →
      u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim = len →
      Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
      (∀ k, decodeKey c.1 = some k → Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) →
      VmChildHolds kA kV sysV TV c →
      (∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
        Pinned.keyHasUnsegmentedRom k = false →
        WireBridge.keyRowWeightsMirrorOk k = true →
        Pinned.verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true) ∧
      VmChildStatement16 kA kV sysV TV idxV c) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement16 kA kV sysV TV idxV)
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                (CompiledIxVMTreeFails V kA kV idxV ch (root r.1) d l ∨ SampleRomBad l))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hMod, hProgV⟩ := driver_strict_to_prog_and_artifact_sg hFrontDrv hLinkDrv hStrict hBind
    hRunTrans c23 hBindFids certV hDepthCap hHfuel
  exact ⟨hMod, handwritten_aggr_compiledIxVM_strictGap_bits_123 V hProgV hbV hexV hkV hsV hrootV
    hdecA hchkA hsA hdecV hchkV hkeyV hunsegV hwtV s₀⟩

/-- **Driver-Certified End-to-End `fixed_ixvm_aggr` × Compiled IxVM Strict-Gap 123-Bit PCD:**
directly composes `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `strictOk = true` +
`CertifiedBindings23Cert` (producing `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`) with
`fixed_ixvm_aggr_compiledIxVM_strictGap_bits_123`. -/
theorem fixed_ixvm_aggr_compiledIxVM_driver_strictGap_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat} {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : ℕ}
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth MAX_BATCH_ROWS
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false MAX_BATCH_ROWS fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          MAX_BATCH_ROWS)
        0 constFold = true)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      false true = true)
    (hkeyV : Pinned.keyOk kV = true)
    (hunsegV : Pinned.keyHasUnsegmentedRom kV = false)
    (hwtV : WireBridge.keyRowWeightsMirrorOk kV = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    FixedIxvmAggregateProgramAstPinned progA = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    (∀ (claimsBytes proofBytes : ByteArray),
      Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (dV dA : Digest32Words) (c : ByteNode) (len : ℕ),
      (∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List c.1.data.toList)
        (ofUInt8List c.2.1.data.toList) (ofUInt8List c.2.2.data.toList) = 1) →
      c.1.size ≤ WireBridge.Row11.wireSizeCap →
      c.2.2.size ≤ WireBridge.Row11.wireSizeCap →
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1 →
      u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).claim = len →
      Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk c.1 = true →
      (∀ k, decodeKey c.1 = some k → Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) →
      VmChildHolds kA kV sysV TV c →
      (∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
        Pinned.keyHasUnsegmentedRom k = false →
        WireBridge.keyRowWeightsMirrorOk k = true →
        Pinned.verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true) ∧
      VmChildStatement16 kA kV sysV TV idxV c) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement16 kA kV sysV TV idxV)
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                (CompiledIxVMTreeFails V kA kV idxV ch (root r.1) d l ∨ SampleRomBad l))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hMod, hProgV⟩ := driver_strict_to_prog_and_artifact_sg hFrontDrv hLinkDrv hStrict hBind
    hRunTrans c23 hBindFids certV hDepthCap hHfuel
  exact ⟨hMod, fixed_ixvm_aggr_compiledIxVM_strictGap_bits_123 V hprog hProgV hbV hexV hkV hsV
    hrootV hdecA hchkA hsA hdecV hchkV hkeyV hunsegV hwtV s₀⟩

/-- **Closed-tree non-vacuity control (`κ = 0`) for the weak-verifier strict-gap PCD engine:**
on any closed two-key weak recursive system (`AggregateExecutionRelFor` + `hstmt` + `hclosed`),
`ChildKnowledgeAfter` holds unconditionally with `κ = 0`, collapsing the full depth-`d` failure
probability (including `SampleRomBad`) to pure `work / 2^123`! -/
theorem strictGap_nonvacuous_closed_weak {prog : Aiur.Modules.Program Fp}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared prog)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop),
        AggregateExecutionRelFor preparedA (IsAggrNode kA kV) R argsOf execChildren →
        (∀ l n, Accepts R.verifier l n → R.Good l n → IsVmNode kA kV n → Holds n) →
        (∀ l n, Accepts R.verifier l n → R.Good l n →
          ∀ c ∈ children l n, Accepts R.verifier l c ∧ R.Good l c) →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ (TreeFails ch (root r.1) d l ∨ SampleRomBad l))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨-, vA, hvA, vV, hvV, hmain⟩ :=
    parametric_aggr_pcd_depth_weak_strictGap_bits_123 (prog := prog)
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid hAgg hstmt hclosed
    hLeaf TreeFails d hNotFails A adv Q hQ root hcl W hW NS
  have hK := parametric_childKnowledge_of_closed_weak
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) Class
    hAgg hstmt hclosed
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    hmain preparedA argsOf execChildren children calls Class Holds LeafValid (fun _ _ => 0)
      hK hLeaf TreeFails d hNotFails A adv Q hQ root hcl W hW
  exact ⟨Valid, ch, h1, h2, h3, by
    simpa only [Finset.sum_const_zero, add_zero] using hprob⟩

end EndToEndCompiledIxVMStrictGap

/-! ## Section 7: Concrete Arithmetic Headroom, Non-Vacuity Controls & Full Axiom Audit Fences -/

/-- Unit-work (`work = 1`) arithmetic headroom check for `SampleBound 64`:
`(63/2) / 2^128 + rejectProb 64 ≤ 1 / 2^123`. -/
theorem headroom_unit_sampleBound64 :
    (63 / 2 : ℝ) / 2 ^ 128 + ChallengerUniform.rejectProb 64 ≤ 1 / 2 ^ 123 := by
  have h1 := sampleBound64_draws_le_headroom (Q_draws := 1) (work := 1) (by norm_num)
  have h2 : ChallengerUniform.rejectProb 64 ≤ 3 * (1 : ℕ) * ChallengerUniform.rejectProb 64 := by
    have := rejectProb_nonneg 64
    push_cast; linarith
  have hsum : (63 / 2 : ℝ) / 2 ^ 128 + 1 / 2 ^ 129 = 1 / 2 ^ 123 := by ring
  linarith

/-- Unit-work (`work = 1`) arithmetic headroom check for `SampleBound 256`:
`(63/2) / 2^128 + rejectProb 256 ≤ 1 / 2^123`. -/
theorem headroom_unit_sampleBound256 :
    (63 / 2 : ℝ) / 2 ^ 128 + ChallengerUniform.rejectProb ChallengerState.rejectionFuel ≤
      1 / 2 ^ 123 := by
  have h1 := sampleBound256_draws_le_headroom (Q_draws := 1) (work := 1) (by norm_num)
  have h2 : ChallengerUniform.rejectProb ChallengerState.rejectionFuel ≤
      3 * (1 : ℕ) * ChallengerUniform.rejectProb ChallengerState.rejectionFuel := by
    have := rejectProb_nonneg ChallengerState.rejectionFuel
    push_cast; linarith
  have hsum : (63 / 2 : ℝ) / 2 ^ 128 + 1 / 2 ^ 129 = 1 / 2 ^ 123 := by ring
  linarith

/-- Unit-work (`work = 1`) arithmetic headroom check for `ext3` `SampleBound 64`:
`(63/2) / 2^128 + 3 * rejectProb 64 ≤ 1 / 2^123`. -/
theorem headroom_unit_ext3_sampleBound64 :
    (63 / 2 : ℝ) / 2 ^ 128 + 3 * ChallengerUniform.rejectProb 64 ≤ 1 / 2 ^ 123 := by
  have h1 := sampleBound64_draws_le_headroom (Q_draws := 1) (work := 1) (by norm_num)
  push_cast at h1
  have hsum : (63 / 2 : ℝ) / 2 ^ 128 + 1 / 2 ^ 129 = 1 / 2 ^ 123 := by ring
  linarith

/-- Concrete fixed-budget (`work = 2^60`) adaptive `SampleRomBad` headroom check:
`(63/2) * 2^60 / 2^128 + (2^60 * (2^60 - 1) / 2) * rejectRate^8 + collisionBound (2^60) ≤ 1 / 2^63`. -/
theorem headroom_adaptive_2p60 :
    (63 / 2 : ℝ) * (2 ^ 60 : ℝ) / 2 ^ 128 +
      ((((2 ^ 60 : ℕ) : ℝ) * (((2 ^ 60 : ℕ) : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 +
        collisionBound (2 ^ 60)) ≤ 1 / 2 ^ 63 := by
  have h1 := sampleRomBad_bound_le_headroom (Q := 2 ^ 60) (work := 2 ^ 60)
    (by norm_num) (by norm_num)
  have hsum : (63 / 2 : ℝ) * (2 ^ 60 : ℝ) / 2 ^ 128 + (2 ^ 60 : ℝ) / 2 ^ 129 = 1 / 2 ^ 63 := by
    norm_num
  linarith

/-- Concrete fixed-budget (`work = 2^80`) adaptive `SampleRomBad` headroom check:
`(63/2) * 2^80 / 2^128 + (2^80 * (2^80 - 1) / 2) * rejectRate^8 + collisionBound (2^80) ≤ 1 / 2^43`. -/
theorem headroom_adaptive_2p80 :
    (63 / 2 : ℝ) * (2 ^ 80 : ℝ) / 2 ^ 128 +
      ((((2 ^ 80 : ℕ) : ℝ) * (((2 ^ 80 : ℕ) : ℝ) - 1) / 2) * ChallengerUniform.rejectRate ^ 8 +
        collisionBound (2 ^ 80)) ≤ 1 / 2 ^ 43 := by
  have h1 := sampleRomBad_bound_le_headroom (Q := 2 ^ 80) (work := 2 ^ 80)
    (by norm_num) (by norm_num)
  have hsum : (63 / 2 : ℝ) * (2 ^ 80 : ℝ) / 2 ^ 128 + (2 ^ 80 : ℝ) / 2 ^ 129 = 1 / 2 ^ 43 := by
    norm_num
  linarith

/-- Fixed-budget specialization (`work ≤ 2^60` and `work ≤ 2^80`) for any 123-bit strict-gap
probability bound `p ≤ work / 2^123 + ∑ k : Fin d, κ k Q` under `κ k Q ≤ work / 2^124`. -/
theorem fixedBudget_of_strictGap_bits_123 {d : ℕ} {p work : ℝ} {κ : ℕ → ℕ → ℝ} {Q : ℕ}
    (hp : p ≤ work / 2 ^ 123 + ∑ k : Fin d, κ k Q)
    (hκ : ∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) (hw : 0 ≤ work) :
    p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
      (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
      (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  have hsum : ∑ k : Fin d, κ k Q ≤ (d : ℝ) * (work / 2 ^ 123) := by
    calc ∑ k : Fin d, κ k Q
        ≤ ∑ _k : Fin d, (work / 2 ^ 124) := Finset.sum_le_sum fun k _ => hκ k
      _ = (d : ℝ) * (work / 2 ^ 124) := by simp
      _ ≤ (d : ℝ) * (work / 2 ^ 123) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
        have : work / (2 : ℝ) ^ 124 ≤ work / 2 ^ 123 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (2 : ℝ) ^ 123 ≤ (2 : ℝ) ^ 124 := by norm_num
          nlinarith
        exact this
  have hmain : p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) := by linarith
  refine ⟨hmain, fun h60 => ?_, fun h80 => ?_⟩
  · have hdiv : work / (2 : ℝ) ^ 123 ≤ 1 / 2 ^ 63 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℝ) ^ 60 * 2 ^ 63 = 2 ^ 123 := by norm_num
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 1 + (d : ℝ))
    have heq : (1 + (d : ℝ)) * (1 / (2 : ℝ) ^ 63) = (1 + (d : ℝ)) / (2 : ℝ) ^ 63 := by ring
    linarith
  · have hdiv : work / (2 : ℝ) ^ 123 ≤ 1 / 2 ^ 43 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℝ) ^ 80 * 2 ^ 43 = 2 ^ 123 := by norm_num
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 1 + (d : ℝ))
    have heq : (1 + (d : ℝ)) * (1 / (2 : ℝ) ^ 43) = (1 + (d : ℝ)) / (2 : ℝ) ^ 43 := by ring
    linarith

/-! ### Executable Non-Vacuity Guards -/

#guard decide (goldilocksRejectRateQ < (1 : ℚ) / 2 ^ 32)
#guard WireBridge.MirrorFixture.fixtures.all fun f =>
  decide (f.key.size ≤ WireBridge.Row11.wireSizeCap)
    && decide (f.proof.size ≤ WireBridge.Row11.wireSizeCap)
    && decide (f.key.size < 2 ^ 40)
    && decide (f.proof.size < 2 ^ 40)

/-! ### Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'WireBridge.StrictGap.rejectRate_eq_cast_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectRate_eq_cast_Q

/-- info: 'WireBridge.StrictGap.rejectProb_eq_cast_sampleBoundFailQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectProb_eq_cast_sampleBoundFailQ

/-- info: 'WireBridge.StrictGap.rejectProb_eq_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectProb_eq_goldilocks

/-- info: 'WireBridge.StrictGap.rejectRate_lt_inv_two_pow_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectRate_lt_inv_two_pow_32

/-- info: 'WireBridge.StrictGap.rejectRate_le_inv_two_pow_32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectRate_le_inv_two_pow_32

/-- info: 'WireBridge.StrictGap.rejectRate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectRate_nonneg

/-- info: 'WireBridge.StrictGap.rejectProb_lt_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectProb_lt_two_pow

/-- info: 'WireBridge.StrictGap.rejectProb_le_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejectProb_le_two_pow

/-- info: 'WireBridge.StrictGap.sampleBound64_perDraw_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBound64_perDraw_exact

/-- info: 'WireBridge.StrictGap.sampleBound256_perDraw_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBound256_perDraw_exact

/-- info: 'WireBridge.StrictGap.sampleBoundFail64Q_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBoundFail64Q_lt

/-- info: 'WireBridge.StrictGap.sampleBoundFail256Q_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBoundFail256Q_lt

/-- info: 'WireBridge.StrictGap.ext3_sampleBound64_perDraw_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ext3_sampleBound64_perDraw_lt

/-- info: 'WireBridge.StrictGap.ext3_sampleBound256_perDraw_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ext3_sampleBound256_perDraw_lt

/-- info: 'WireBridge.StrictGap.sampleExt3OptFuelC_eq_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleExt3OptFuelC_eq_exec

/-- info: 'WireBridge.StrictGap.queryBound_sampleExt3OptFuelC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms queryBound_sampleExt3OptFuelC

/-- info: 'WireBridge.StrictGap.prob_sampleBaseWithC_none_noColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_sampleBaseWithC_none_noColl

/-- info: 'WireBridge.StrictGap.prob_sampleExt3OptFuelC_none_noColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_sampleExt3OptFuelC_none_noColl

/-- info: 'WireBridge.StrictGap.queryBound_baseDrawsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms queryBound_baseDrawsC

/-- info: 'WireBridge.StrictGap.queryBound_ext3DrawsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms queryBound_ext3DrawsC

/-- info: 'WireBridge.StrictGap.prob_baseDrawsC_noColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_baseDrawsC_noColl

/-- info: 'WireBridge.StrictGap.prob_ext3DrawsC_noColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_ext3DrawsC_noColl

/-- info: 'WireBridge.StrictGap.prob_baseDrawsC_64_noColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_baseDrawsC_64_noColl

/-- info: 'WireBridge.StrictGap.prob_baseDrawsC_256_noColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_baseDrawsC_256_noColl

/-- info: 'WireBridge.StrictGap.prob_ext3DrawsC_64_noColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_ext3DrawsC_64_noColl

/-- info: 'WireBridge.StrictGap.prob_ext3DrawsC_256_noColl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_ext3DrawsC_256_noColl

/-- info: 'WireBridge.StrictGap.prob_baseDrawsC_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_baseDrawsC_total

/-- info: 'WireBridge.StrictGap.prob_baseDrawsC_64_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_baseDrawsC_64_total

/-- info: 'WireBridge.StrictGap.prob_baseDrawsC_256_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_baseDrawsC_256_total

/-- info: 'WireBridge.StrictGap.card_allFourNonCanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_allFourNonCanonical

/-- info: 'WireBridge.StrictGap.fractionLE_allFourNonCanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fractionLE_allFourNonCanonical

/-- info: 'WireBridge.StrictGap.prob_countAllNonCan_step_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_countAllNonCan_step_le

/-- info: 'WireBridge.StrictGap.prob_hasOneAllNonCan_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_hasOneAllNonCan_le

/-- info: 'WireBridge.StrictGap.prob_hasTwoAllNonCan_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_hasTwoAllNonCan_le

/-- info: 'WireBridge.StrictGap.prob_hasTwoAllNonCan_le_pow257' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_hasTwoAllNonCan_le_pow257

/-- info: 'WireBridge.StrictGap.collisionBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collisionBound_eq

/-- info: 'WireBridge.StrictGap.prob_sampleRomBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_sampleRomBad_le

/-- info: 'WireBridge.StrictGap.prob_sampleRomBad_le_pow257' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_sampleRomBad_le_pow257

/-- info: 'WireBridge.StrictGap.sampleBaseWith_isSome_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBaseWith_isSome_mono

/-- info: 'WireBridge.StrictGap.sampleBaseWith_4_isSome_of_not_allFourNonCanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBaseWith_4_isSome_of_not_allFourNonCanonical

/-- info: 'WireBridge.StrictGap.sampleBaseWith_8_64_256_isSome_of_noSampleRomBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBaseWith_8_64_256_isSome_of_noSampleRomBad

/-- info: 'WireBridge.StrictGap.simBound_setup_with_headroom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simBound_setup_with_headroom

/-- info: 'WireBridge.StrictGap.romGap_absorbed_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms romGap_absorbed_123

/-- info: 'WireBridge.StrictGap.sampleRomBad_bound_le_headroom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleRomBad_bound_le_headroom

/-- info: 'WireBridge.StrictGap.sampleBound64_draws_le_headroom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBound64_draws_le_headroom

/-- info: 'WireBridge.StrictGap.sampleBound256_draws_le_headroom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleBound256_draws_le_headroom

/-- info: 'WireBridge.StrictGap.twoKeyTightErr_sum_with_headroom_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyTightErr_sum_with_headroom_weak

/-- info: 'WireBridge.StrictGap.twoKeyTightErr_add_sampleBound64_bits_123_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyTightErr_add_sampleBound64_bits_123_weak

/-- info: 'WireBridge.StrictGap.twoKeyTightErr_add_sampleBound256_bits_123_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyTightErr_add_sampleBound256_bits_123_weak

/-- info: 'WireBridge.StrictGap.twoKeyTightErr_add_sampleRomBad_bits_123_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyTightErr_add_sampleRomBad_bits_123_weak

/-- info: 'WireBridge.StrictGap.vmChildStatement_of_pinnedWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmChildStatement_of_pinnedWeak

/-- info: 'WireBridge.StrictGap.vmChildStatement_of_childAccepted_wireSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmChildStatement_of_childAccepted_wireSizes

/-- info: 'WireBridge.StrictGap.vmChildStatement_of_childAccepted_rowBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmChildStatement_of_childAccepted_rowBound

/-- info: 'WireBridge.StrictGap.vmChildStatement_of_childAccepted_traceHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmChildStatement_of_childAccepted_traceHeight

/-- info: 'WireBridge.StrictGap.parametric_aggr_pcd_depth_weak_strictGap_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_aggr_pcd_depth_weak_strictGap_bits_123

/-- info: 'WireBridge.StrictGap.handwritten_aggr_compiledIxVM_strictGap_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_aggr_compiledIxVM_strictGap_bits_123

/-- info: 'WireBridge.StrictGap.fixed_ixvm_aggr_compiledIxVM_strictGap_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_compiledIxVM_strictGap_bits_123

/-- info: 'WireBridge.StrictGap.handwritten_aggr_compiledIxVM_driver_strictGap_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_aggr_compiledIxVM_driver_strictGap_bits_123

/-- info: 'WireBridge.StrictGap.fixed_ixvm_aggr_compiledIxVM_driver_strictGap_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_compiledIxVM_driver_strictGap_bits_123

/-- info: 'WireBridge.StrictGap.headroom_unit_sampleBound64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms headroom_unit_sampleBound64

/-- info: 'WireBridge.StrictGap.headroom_unit_sampleBound256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms headroom_unit_sampleBound256

/-- info: 'WireBridge.StrictGap.headroom_unit_ext3_sampleBound64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms headroom_unit_ext3_sampleBound64

/-- info: 'WireBridge.StrictGap.headroom_adaptive_2p60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms headroom_adaptive_2p60

/-- info: 'WireBridge.StrictGap.headroom_adaptive_2p80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms headroom_adaptive_2p80

/-- info: 'WireBridge.StrictGap.fixedBudget_of_strictGap_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedBudget_of_strictGap_bits_123

/-- info: 'WireBridge.StrictGap.strictGap_nonvacuous_closed_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictGap_nonvacuous_closed_weak

end WireBridge.StrictGap

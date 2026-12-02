import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.FixedTables

/-! # What `ix verify` checks of a pinned batch (`Ix.Cert.MultiStark.ConsumerChecks`)

The field-balance statements of `Ix.Cert.MultiStark.PinnedSoundness`
(`soundness_verifyBatchBytes_pinned_keyed_field`, `_noFixed_field`) take runnable hypotheses on
the key beyond acceptance by `verifyBatchBytes`: `keyOk`, `keyedBaseOk`, `keyedPlainOk` and the
production parameters (`logBlowup = 2`, at least `128` queries, query proof of work `20`).
`ixVerifyAccepts` is the acceptance `ix verify` runs (`Ix.Cli.BatchVerifierLean`): the verifier
accepts and the key passes all of them (`fieldHypothesesOk`), so the statements apply to every
batch it accepts (`ixVerifyAccepts_spec`).

The statement for a key with fixed traces (`soundness_verifyBatchBytes_imported_field_base_tight`)
also takes fixed traces `T` that the key's pinned system accepts and of which the key's
commitment is the root. `ix verify` checks them separately on the fixed traces of the key's
program (`FixedTables.programFixedCheck`); with both checks, `ixVerify_hypotheses` gives every
hypothesis of that statement, or of `soundness_verifyBatchBytes_pinned_noFixed_field_tight` for a
key without fixed traces.
-/

namespace Ix.Cert.MultiStark.Pinned

open CertiFri CertiFri.P3
open CertiFri.P3.Wire (Key KeyParams decodeKey)

/-- The production parameters of the field-balance statements. -/
def productionParamsOk (p : KeyParams) : Bool :=
  p.logBlowup == 2 && decide (128 ≤ p.numQueries) && p.queryPowBits == 20

/-- **The key hypotheses of the field-balance statements**: the verifier's key checks, the
checks of the generated-key statements, the plain-constraint check and the production
parameters. -/
def fieldHypothesesOk (k : Key) : Bool :=
  keyOk k && keyedBaseOk k && keyedPlainOk k && productionParamsOk k.params

theorem fieldHypothesesOk_spec {k : Key} (h : fieldHypothesesOk k = true) :
    keyOk k = true ∧ keyedBaseOk k = true ∧ keyedPlainOk k = true ∧
      k.params.logBlowup = 2 ∧ 128 ≤ k.params.numQueries ∧ k.params.queryPowBits = 20 := by
  simp only [fieldHypothesesOk, productionParamsOk, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4, h5⟩, h6⟩⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **The acceptance of `ix verify`** for a batch proof: `verifyBatchBytes` accepts, and the key
decodes and passes `fieldHypothesesOk`. A key without stage-1 pinning fails `keyOk`. -/
def ixVerifyAccepts (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyBatchBytes vkBytes claimsBytes proofBytes &&
    match decodeKey vkBytes with
    | some k => fieldHypothesesOk k
    | none => false

/-- **What `ix verify` establishes**: acceptance by `verifyBatchBytes` of a key that decodes and
passes every key hypothesis of the field-balance statements. -/
theorem ixVerifyAccepts_spec {vkBytes claimsBytes proofBytes : ByteArray}
    (h : ixVerifyAccepts vkBytes claimsBytes proofBytes = true) :
    ∃ key, decodeKey vkBytes = some key ∧
      verifyBatchBytes vkBytes claimsBytes proofBytes = true ∧
      keyOk key = true ∧ keyedBaseOk key = true ∧ keyedPlainOk key = true ∧
      key.params.logBlowup = 2 ∧ 128 ≤ key.params.numQueries ∧
      key.params.queryPowBits = 20 := by
  simp only [ixVerifyAccepts, Bool.and_eq_true] at h
  obtain ⟨hv, hk⟩ := h
  cases hd : decodeKey vkBytes with
  | none => simp [hd] at hk
  | some key =>
    simp only [hd] at hk
    exact ⟨key, rfl, hv, fieldHypothesesOk_spec hk⟩

/-- **The hypotheses `ix verify` establishes**: when `ixVerifyAccepts` accepts and the fixed-trace
check of the key's program passes, the key decodes, `verifyBatchBytes` accepts, the key passes
`keyOk`, `keyedBaseOk`, `keyedPlainOk` and the production parameters, its pinned system is `sys`,
and either it has no fixed trace (the hypotheses of
`soundness_verifyBatchBytes_pinned_noFixed_field_tight`) or `sys` accepts the fixed traces `T` of
the program and the key commits to their root (with the others, the hypotheses of
`soundness_verifyBatchBytes_imported_field_base_tight`). -/
theorem ixVerify_hypotheses {vkBytes claimsBytes proofBytes sourceBytes : ByteArray}
    (h : ixVerifyAccepts vkBytes claimsBytes proofBytes = true)
    (hf : FixedTables.programFixedCheck vkBytes sourceBytes = true) :
    ∃ key sys, decodeKey vkBytes = some key ∧
      verifyBatchBytes vkBytes claimsBytes proofBytes = true ∧
      keyOk key = true ∧ keyedBaseOk key = true ∧ keyedPlainOk key = true ∧
      key.params.logBlowup = 2 ∧ 128 ≤ key.params.numQueries ∧
      key.params.queryPowBits = 20 ∧ key.toPinnedSystem = some sys ∧
      (noFixedOk key = true ∨
        (noFixedOk key = false ∧ ∃ T : FixedKeygen.FixedTrace Goldilocks,
          Exec.Stark.fixedTraceOk sys T = true ∧
          key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])) := by
  obtain ⟨key, hk, hv, hkey, hbase, hplain, hbl, hqn, hqpow⟩ := ixVerifyAccepts_spec h
  obtain ⟨-, -, sys, hs, -⟩ := keyOk_checks hkey
  refine ⟨key, sys, hk, hv, hkey, hbase, hplain, hbl, hqn, hqpow, hs, ?_⟩
  obtain ⟨key', hk', hcase⟩ := FixedTables.programFixedCheck_spec hf
  rw [hk] at hk'
  cases hk'
  rcases hcase with hnf | ⟨sys', src, -, hs', hT, hroot⟩
  · exact Or.inl hnf
  · rw [hs] at hs'
    cases hs'
    by_cases hnf : noFixedOk key = true
    · exact Or.inl hnf
    · exact Or.inr ⟨by simpa using hnf, _, hT, hroot⟩

end Ix.Cert.MultiStark.Pinned

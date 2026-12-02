import Ix.Cert.MultiStark.Verifier

/-! # What `ix verify` checks of a pinned batch (`Ix.Cert.MultiStark.ConsumerChecks`)

The field-balance statements of `Ix.Cert.MultiStark.PinnedSoundness`
(`soundness_verifyBatchBytes_pinned_keyed_field`, `_noFixed_field`) take runnable hypotheses on
the key beyond acceptance by `verifyBatchBytes`: `keyOk`, `keyedBaseOk`, `keyedPlainOk` and the
production parameters (`logBlowup = 2`, at least `128` queries, query proof of work `20`).
`ixVerifyAccepts` is the acceptance `ix verify` runs (`Ix.Cli.BatchVerifierLean`): the verifier
accepts and the key passes all of them (`fieldHypothesesOk`), so the statements apply to every
batch it accepts (`ixVerifyAccepts_spec`).

The generated-key statements also take fixed traces `T` of which the key's commitment is the
root. `ixVerifyAccepts` does not compute them; `ix verify` runs that check separately, on the
fixed traces of the key's program (`Ix.Cert.MultiStark.FixedTables.programFixedCheck_spec`).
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

end Ix.Cert.MultiStark.Pinned

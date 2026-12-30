import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.FixedTablesCore

/-! # What `ix verify` checks of a pinned batch (`Ix.Cert.MultiStark.ConsumerChecks`)

The field-balance statements of `Ix.Cert.MultiStark.PinnedSoundness`
(`soundness_verifyBatchBytes_pinned_keyed_field`, `_noFixed_field`) take runnable hypotheses on
the key beyond acceptance by `verifyBatchBytes`: `keyOk`, `keyedBaseOk`, `keyedPlainOk` and the
production parameters (`logBlowup = 2`, at least `128` queries, query proof of work `20`).
`ixVerifyAccepts` is the acceptance `ix verify` runs (`Ix.Cli.BatchVerifierLean`): the verifier
accepts and the key passes all of them (`fieldHypothesesOk`), so the statements apply to every
batch it accepts (`ixVerifyAccepts_spec`).

`ix verify` also runs CertiFRI's bundled key checker (`FixedTables.programKeyCheck`:
`Profile.keyChecksPinnedImported` on the fixed traces of the key's program, or
`keyChecksPinnedNoFixed`), whose `true` CertiFRI proves gives every hypothesis of its `_checked`
soundness theorems; `ixVerify_hypotheses` states that an accepted batch has that checker
return `true`.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Pinned

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire (Key KeyParams decodeKey)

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

/-- **What `ix verify` establishes**: when `ixVerifyAccepts` accepts and the key check of the
key's program passes (`FixedTables.programKeyCheck`), the key decodes with stage-1 pinning,
`verifyBatchBytes` accepts, and CertiFRI's bundled checker returns `true` under the key's Aiur
profile at the binary preset, with balance in the field and plain constraints: either
`keyChecksPinnedNoFixed` for a key without fixed traces, or `keyChecksPinnedImported` on the
bytes and the fixed traces `FixedTables.fixedTrace sys src.fixedTables` of the program's source
`src` on the key's pinned system `sys`. CertiFRI's `_checked` theorems
(`KeyChecked.verifyBytesPinned_soundness_v6_569_imported_plain_field_base_tight_checked`,
`_noFixed_plain_field_base_checked`) take exactly that checker, and
`verifyBatchBytes_pinnedOf` reduces acceptance by `verifyBatchBytes` to the byte-level verifier
they are about. -/
theorem ixVerify_hypotheses {vkBytes claimsBytes proofBytes sourceBytes : ByteArray}
    (h : ixVerifyAccepts vkBytes claimsBytes proofBytes = true)
    (hf : FixedTables.programKeyCheck vkBytes sourceBytes = true) :
    ∃ key, decodeKey vkBytes = some key ∧
      verifyBatchBytes vkBytes claimsBytes proofBytes = true ∧
      key.params.stage1Pinning = true ∧
      ((noFixedOk key = true ∧
          (aiurProfile key).keyChecksPinnedNoFixed .binary key false true = true) ∨
        (noFixedOk key = false ∧ ∃ sys src, FixedTables.Source.ofBytes sourceBytes = some src ∧
          key.toPinnedSystem = some sys ∧
          (aiurProfile key).keyChecksPinnedImported .binary vkBytes
            (FixedTables.fixedTrace sys src.fixedTables) false true = true)) := by
  obtain ⟨key, hk, hv, hkey, -⟩ := ixVerifyAccepts_spec h
  obtain ⟨hpin, -⟩ := keyOk_checks hkey
  refine ⟨key, hk, hv, hpin, ?_⟩
  have hcore := ((Bool.and_eq_true _ _).mp hf).1
  unfold FixedTables.programKeyCheckCore at hcore
  rw [hk] at hcore
  by_cases hnf : noFixedOk key = true
  · simp only [hnf, ↓reduceIte] at hcore
    exact Or.inl ⟨hnf, hcore⟩
  · simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hcore
    right
    refine ⟨by simpa using hnf, ?_⟩
    cases hs : key.toPinnedSystem with
    | none => simp [hs] at hcore
    | some sys =>
      cases hsrc : FixedTables.Source.ofBytes sourceBytes with
      | none => simp [hs, hsrc] at hcore
      | some src =>
        simp only [hs, hsrc] at hcore
        exact ⟨sys, src, rfl, rfl, hcore⟩

end Ix.Cert.MultiStark.Pinned

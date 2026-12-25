import Ix.Cert.MultiStark.PinnedVerifier

/-! # Fixed-IxVM Verifying-Key Admissibility Check (`Ix.Cert.MultiStark.FixedIxvmKeyCheck`)

Mathlib-free, executable keygen admissibility guard for a fixed-`kind = 0` `IxVM` verifying key,
shared between the CLI (`Ix.Cli.FormalAiur.checkFixedIxvmKeyAdmissible`, installed by
`Ix.Cli.BatchVerifierLean.install`) and the fixed-key aggregation soundness proof
(`Ix.Cert.Aggr.FixedIxvmKey`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.FixedIxvmKeyCheck

/-- Executable keygen admissibility guard for a fixed-`kind = 0` `IxVM` verifying key `kb`.
Decodes `kb` via `Cryptix.CertiFRI.P3.Wire.decodeKey` and requires both `Pinned.keyOk k` (stage-1 pinning,
inner proved security floor, CertiFRI key admission at `k`'s profile bounds, wire-width bounds, and
`!Pinned.keyHasForbiddenMemseg k`, delegated to `AdmissionSpec.systemHasForbiddenMemseg`) and
`!Pinned.keyHasUnsegmentedRom k` (no circuit flagged by
`AdmissionSpec.circuitHasUnsegmentedRomPull`). Returns `false` if `kb` fails to decode or fails
either check. -/
def fixedIxvmKeyAdmissible (kb : ByteArray) : Bool :=
  match Cryptix.CertiFRI.P3.Wire.decodeKey kb with
  | some k => Pinned.keyOk k && !Pinned.keyHasUnsegmentedRom k
  | none => false

/-- Exact characterization of `fixedIxvmKeyAdmissible kb = true`. -/
theorem fixedIxvmKeyAdmissible_iff (kb : ByteArray) :
    fixedIxvmKeyAdmissible kb = true ↔
      ∃ k, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k ∧
        Pinned.keyOk k = true ∧ Pinned.keyHasUnsegmentedRom k = false := by
  unfold fixedIxvmKeyAdmissible
  cases Cryptix.CertiFRI.P3.Wire.decodeKey kb with
  | none =>
    constructor
    · intro h
      cases h
    · intro ⟨_, h, _, _⟩
      cases h
  | some k =>
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro h
      exact ⟨k, rfl, h⟩
    · intro ⟨_, hk, h⟩
      cases hk
      exact h

/-- info: 'Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissible_iff

end Ix.Cert.MultiStark.FixedIxvmKeyCheck

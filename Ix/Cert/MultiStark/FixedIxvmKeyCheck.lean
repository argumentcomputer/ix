import Ix.Cert.MultiStark.PinnedVerifier
import Ix.Cert.MultiStark.StarkKey

/-! # Fixed-IxVM Verifying-Key Admissibility Check (`Ix.Cert.MultiStark.FixedIxvmKeyCheck`)

Mathlib-free, executable keygen admissibility guard for a fixed-`kind = 0` `IxVM` verifying key,
shared between the CLI (`Ix.Cli.FormalAiur.checkFixedIxvmKeyAdmissible`, installed by
`Ix.Cli.BatchVerifierLean.install`) and the fixed-key aggregation soundness proof
(`Ix.Cert.Aggr.FixedIxvmKey`). -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.FixedIxvmKeyCheck

/-- Pure Protocol `v7` (`layout 8`, `Fp^5` + `BLAKE2b-512`) executable keygen admissibility
guard for a fixed-`kind = 0` `IxVM` verifying key `kb`: validates full layout-8 decoding,
`CDHZ25` floor, `vkDigest64`, `quotientFits`, `Admissible.pinningOk`, `!systemHasForbiddenMemseg`,
and `!systemHasUnsegmentedRom`. -/
def fixedIxvmKeyAdmissibleV7 (kb : ByteArray) : Bool :=
  match Ix.Cert.MultiStark.StarkKey.validateV7WithSystem kb false with
  | .ok (sys, _) => !Ix.Cert.MultiStark.StarkKey.systemHasUnsegmentedRom sys
  | .error _ => false

/-- Legacy Protocol `v6` (`layout 7`) executable keygen admissibility guard (retained for
legacy fixture/proof checks; retired on Pure `v7` CLI paths). -/
def fixedIxvmKeyAdmissibleV6 (kb : ByteArray) : Bool :=
  match Cryptix.CertiFRI.P3.Wire.decodeKey kb with
  | some k => Pinned.keyOk k && !Pinned.keyHasUnsegmentedRom k
  | none => false

/-- Executable keygen admissibility guard for a fixed-`kind = 0` `IxVM` verifying key `kb`:
dispatches Pure Protocol `v7` (`layout 8`) keys to `fixedIxvmKeyAdmissibleV7` (full
`StarkKey.validateV7WithSystem && !systemHasUnsegmentedRom`) and legacy `v6` keys to
`fixedIxvmKeyAdmissibleV6` (while CLI entrypoints `checkFixedIxvmMemseg` reject `v6`
fail-closed before invoking this hook). -/
def fixedIxvmKeyAdmissible (kb : ByteArray) : Bool :=
  if kb.size ≥ 2 && kb.get! 0 == 8 && kb.get! 1 == 0 then
    fixedIxvmKeyAdmissibleV7 kb
  else
    fixedIxvmKeyAdmissibleV6 kb

/-- Alias preserved for callers explicitly selecting the `v7`-or-`v6` dispatcher. -/
abbrev fixedIxvmKeyAdmissibleV7OrV6 : ByteArray → Bool := fixedIxvmKeyAdmissible

/-- Exact characterization of `fixedIxvmKeyAdmissibleV6 kb = true`. -/
theorem fixedIxvmKeyAdmissibleV6_iff (kb : ByteArray) :
    fixedIxvmKeyAdmissibleV6 kb = true ↔
      ∃ k, Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k ∧
        Pinned.keyOk k = true ∧ Pinned.keyHasUnsegmentedRom k = false := by
  unfold fixedIxvmKeyAdmissibleV6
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

/-- Exact characterization of `fixedIxvmKeyAdmissibleV7 kb = true`. -/
theorem fixedIxvmKeyAdmissibleV7_iff (kb : ByteArray) :
    fixedIxvmKeyAdmissibleV7 kb = true ↔
      ∃ sys dig, Ix.Cert.MultiStark.StarkKey.validateV7WithSystem kb false = .ok (sys, dig) ∧
        Ix.Cert.MultiStark.StarkKey.systemHasUnsegmentedRom sys = false := by
  unfold fixedIxvmKeyAdmissibleV7
  cases Ix.Cert.MultiStark.StarkKey.validateV7WithSystem kb false with
  | error e =>
    constructor
    · intro h; cases h
    · intro ⟨_, _, h, _⟩; cases h
  | ok p =>
    rcases p with ⟨sys, dig⟩
    simp only [Bool.not_eq_true']
    constructor
    · intro h; exact ⟨sys, dig, rfl, h⟩
    · intro ⟨_, _, hEq, h⟩
      cases hEq
      exact h

/-- info: 'Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissibleV6_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissibleV6_iff

/-- info: 'Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissibleV7_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissibleV7_iff

end Ix.Cert.MultiStark.FixedIxvmKeyCheck

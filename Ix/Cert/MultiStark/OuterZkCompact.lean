import Ix.Cert.MultiStark.OuterCompact
import Cryptix.CertiFRI.P3.ZkKeyChecks

/-! # The key check of hiding outer keys (`Ix.Cert.MultiStark.OuterZkCompact`)

The hiding counterpart of `OuterCompact.outerKeyCheck`: CertiFRI's bundled checker of imported
hiding keys, `Profile.zkKeyChecksSingleImported`, on the outer key bytes and the outer system's
fixed traces from the Rust shrinker, under the hiding profile of the outer FRI preset. The checker
recomputes the hiding root of the traces (`KeygenZk.fixedRootZk`) and requires the key to commit
to it, so only the traces the key commits to pass; their content is the Rust shrinker's.
`outerKeyChecks` is the live-`fixed` key check `ix verify` runs on outer keys when fixed-trace
bytes are supplied; when `fixed` is empty for a pinned `LeanTiling2V1` outer VK, `ix verify` runs
`OuterCompact.outerKeyChecksPinnedVk` instead. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompact

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark

/-- The hiding preset of an outer FRI preset. -/
def outerHidingPreset : String → Option HidingPreset
  | "balanced" => some .balanced
  | "fast" => some .fast
  | "compact" => some .ultra
  | "balanced-lb5" => some .balancedLb5
  | "fast-lb5" => some .fastLb5
  | "compact-lb5" => some .ultraLb5
  | _ => none

/-- **The key check of a hiding outer key**: `Profile.zkKeyChecksSingleImported` under the hiding
profile of the named preset, with balance in the field and plain constraints, on the key bytes
and the outer system's fixed traces. -/
def outerZkKeyCheck (profile : String) (key fixed : ByteArray) : Bool :=
  match outerProfile true profile, outerHidingPreset profile, fixedTraceOfBytes fixed with
  | some P, some pre, some T => P.zkKeyChecksSingleImported pre key T false true
  | _, _, _ => false

/-- **The key check of an outer key** `ix verify` runs: `outerZkKeyCheck` for a hiding proof,
`outerKeyCheck` for a transparent one. -/
def outerKeyChecks (zk : Bool) (profile : String) (key fixed : ByteArray) : Bool :=
  if zk then outerZkKeyCheck profile key fixed else outerKeyCheck false profile key fixed

/-- **What `ix verify` establishes of a hiding outer proof**: when the Lean verifier accepts it
and the outer key passes `outerKeyChecks`, the profile is the hiding profile of a preset,
`Profile.verifyCompactZkBytes` accepts, and CertiFRI's `zkKeyChecksSingleImported` returns `true`
on the key and the fixed traces the Rust shrinker handed over. CertiFRI's
`zkKeyChecksSingleImported_sound` turns the checker into the hypotheses of its imported-key
theorems (`OuterZkChecks.outerVerify_zk_hypotheses`). -/
theorem outerVerify_zk_checker {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerKeyChecks true profile key fixed = true) :
    ∃ P pre T, outerProfile true profile = some P ∧ outerHidingPreset profile = some pre ∧
      fixedTraceOfBytes fixed = some T ∧ P.verifyCompactZkBytes key claims proof = true ∧
      P.zkKeyChecksSingleImported pre key T false true = true := by
  unfold outerAccepts at h
  unfold outerKeyChecks outerZkKeyCheck at hk
  simp only [↓reduceIte] at hk h
  cases hP : outerProfile true profile with
  | none => simp [hP] at h
  | some P =>
    simp only [hP] at h hk
    cases hpre : outerHidingPreset profile with
    | none => simp [hpre] at hk
    | some pre =>
      cases hT : fixedTraceOfBytes fixed with
      | none => simp [hpre, hT] at hk
      | some T =>
        simp only [hpre, hT] at hk
        exact ⟨P, pre, T, rfl, rfl, rfl, h, hk⟩

end Ix.Cert.MultiStark.OuterCompact

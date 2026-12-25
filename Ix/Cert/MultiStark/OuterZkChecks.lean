import Ix.Cert.MultiStark.OuterZkCompact
import CryptixProofs.CertiFRI.P3.ZkKeyChecks

/-! # What `ix verify` establishes of a hiding outer proof (`Ix.Cert.MultiStark.OuterZkChecks`)

`OuterCompact.outerVerify_zk_checker` reduces acceptance of a hiding outer proof by `ix verify`
to CertiFRI's `zkKeyChecksSingleImported` returning `true`; this file unfolds the checker, by
CertiFRI's `zkKeyChecksSingleImported_sound`, into `ZkImportedHyps`: the hypotheses on the key,
its system, the fixed traces and the profile of the hiding imported-key theorems, the compact
ones included (`verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq`, through
`ZkKeyChecksSound.zk_hfriP`, `zk_hB`, `zk_hG`, `zk_hC`, `zk_hZ`). As for transparent outer keys,
the fixed traces' content is taken from the Rust shrinker and bound to the key by the recomputed
root; the key bytes and claim words `0` and `1` are bound by pinned digests. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompact

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- **The hypotheses `ix verify` establishes of a hiding outer proof**: when the Lean verifier
accepts it and the outer key passes `outerKeyChecks`, `Profile.verifyCompactZkBytes` accepts under
the hiding profile `P` of the preset `pre`, and the key bytes decode to a hiding key `k` with
system `sys` such that `k`, `sys`, the fixed traces `T` from the Rust shrinker and `P` satisfy
`ZkImportedHyps P pre key k sys T false true`. -/
theorem outerVerify_zk_hypotheses {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerKeyChecks true profile key fixed = true) :
    ∃ P pre T k sys, outerProfile true profile = some P ∧ outerHidingPreset profile = some pre ∧
      fixedTraceOfBytes fixed = some T ∧ P.verifyCompactZkBytes key claims proof = true ∧
      ZkKeyChecksSound.ZkImportedHyps P pre key k sys T false true := by
  obtain ⟨P, pre, T, hP, hpre, hT, hv, hchk⟩ := outerVerify_zk_checker h hk
  obtain ⟨k, sys, H⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  exact ⟨P, pre, T, k, sys, hP, hpre, hT, hv, H⟩

end Ix.Cert.MultiStark.OuterCompact

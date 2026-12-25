import Ix.Cert.MultiStark.OuterCompact
import CryptixProofs.CertiFRI.P3.KeyChecks

/-! # What `ix verify` establishes of a transparent outer proof (`Ix.Cert.MultiStark.OuterChecks`)

`OuterCompact.outerVerify_hypotheses` reduces acceptance by `ix verify` to CertiFRI's bundled
checker returning `true`; this file unfolds the checker into the hypotheses on the key, its
system and the profile that CertiFRI's compact single-proof theorems take (those of
`verifyCompactSingleBytes_soundness_ep1{Balanced,Fast,UltraZk}_keyed_plain_field_base`): the
key's wire and key checks, a system without stage-1 pinning,
admissibility, the numeric check at the preset's list bound, plain constraints, one shard, the
preset's FRI parameters, and either no fixed traces or fixed traces of the right shape whose root
is the key's commitment.

This module unpacks those key hypotheses; `Ix.Cert.MultiStark.OuterSound` composes them with
CertiFRI's checked compact single-proof soundness theorems (`outerVerify_sound`,
`outerVerify_strict_sound`).

What is computed in Lean and what is taken from Rust:

* recomputed in Lean: the decoding and every check of the key, the shape check of the fixed
  traces, their root and its equality with the key's commitment, and the verifier's acceptance;
* taken from Rust: the key bytes, words 0 and 1 of the claim (its public arguments, words 2 to 17,
  are recomputed from the two digests `ix verify` computes via `OuterCompact.outerClaimOk` or, for
  pinned `1..=8`-hop `LeanTiling2V1` chains, `OuterCompact.outerClaimOkTiling2Checked`), and the
  CONTENT of the fixed traces. The checker
  binds the traces to the key by recomputing the root, so traces other than those the key commits
  to are rejected; that they are the fixed tables of the recursive verifier program is the Rust
  shrinker's computation, not a Lean one.

How the Rust inputs are bound to the deployment (`docs/aiur-stark-shrinker-migration.md`): the
outer package's BLAKE3 digest equals the `verifier` pin of `tools/formal-aiur.keys`, and the
shrinker key digest derived from it equals the envelope's and the `shrinker` pin; both are
equalities of pinned digests (collision resistance of BLAKE3), not recomputations in Lean. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompact

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- **The hypotheses `ix verify` establishes of a transparent outer proof**: when the Lean
verifier accepts it and the outer key passes `outerKeyCheck`, the key decodes to `k` with system
`sys` without stage-1 pinning, `k` passes the wire and key checks, the profile has the preset's
FRI parameters and one shard, `sys` is admissible, passes the numeric check at the preset's list
bound and has plain constraints, `Profile.verifyCompactSingleBytes` accepts, and either `sys` has
no fixed traces or the fixed traces from the Rust shrinker have the shape `sys` asks for and their
root is `k`'s commitment. -/
theorem outerVerify_compact_hypotheses {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts false profile key claims proof = true)
    (hk : outerKeyCheck false profile key fixed = true) :
    ∃ P pre k sys, outerProfile false profile = some P ∧ outerPreset profile = some pre ∧
      decodeKey key = some k ∧ k.toSystem = some sys ∧ k.wireOk = true ∧ k.check = true ∧
      P.verifyCompactSingleBytes key claims proof = true ∧
      pre.friOk P = true ∧ P.bounds.shards = 1 ∧ sys.admissible = true ∧
      Admissible.numericOk Goldilocks.order 3 pre.listBound P.bounds sys = true ∧
      Admissible.constraintsPlainOk sys = true ∧
      (sys.preprocessedIndices.all Option.isNone = true ∨
        ∃ T, fixedTraceOfBytes fixed = some T ∧ Exec.Stark.fixedTraceOk sys T = true ∧
          k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) := by
  obtain ⟨P, pre, k, hP, hpre, hd, hv, hcase⟩ := outerVerify_hypotheses h hk
  rcases hcase with hnf | ⟨T, hT, himp⟩
  · obtain ⟨sys, hks, hw, hck, hnone, hsys⟩ := KeyChecked.keyChecksOneShardNoFixed_spec hnf
    obtain ⟨hfri, hs, hadm, hnum, -, hpl⟩ := KeyChecked.oneShardSysOk_spec hsys
    exact ⟨P, pre, k, sys, hP, hpre, hd, hks, hw, hck, hv, hfri, hs, hadm, hnum, hpl rfl,
      Or.inl hnone⟩
  · obtain ⟨k', sys, hd', hks, hw, hck, hshape, hroot, hsys⟩ :=
      KeyChecked.keyChecksOneShardImported_spec himp
    rw [hd] at hd'
    cases hd'
    obtain ⟨hfri, hs, hadm, hnum, -, hpl⟩ := KeyChecked.oneShardSysOk_spec hsys
    refine ⟨P, pre, k, sys, hP, hpre, hd, hks, hw, hck, hv, hfri, hs, hadm, hnum, hpl rfl,
      Or.inr ⟨T, hT, ?_, hroot⟩⟩
    simpa [KeyChecked.fixedTraceOk_eq] using hshape

end Ix.Cert.MultiStark.OuterCompact

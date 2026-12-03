import Ix.Cert.MultiStark.OuterZkChecks
import CertiFriProofs.P3.ZkKeyChecksCompact

/-! # Soundness of the hiding outer STARK `ix verify` accepts (`Ix.Cert.MultiStark.OuterZkSound`)

The hiding counterpart of `OuterSound`: `ix verify` verifies a hiding outer proof natively with
CertiFRI's `Profile.verifyCompactZkBytes`, so CertiFRI's random-oracle theorem about that verifier
applies to it directly. `outerVerify_zk_sound` composes `OuterCompact.outerVerify_zk_checker` with
`ZkKeyChecksSound.verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked`.

The statement is about the outer system (the recursive verifier's circuit):
`OneShardStatementHoldsFieldPlainFixedBaseZk`. What the accepted outer proof says about the inner
aggregate proof is the in-circuit verification it encodes, covered only by the
recursive-composition heuristic (`docs/recursion-soundness.md`). The key bytes and the fixed
traces' content come from the Rust shrinker, as `OuterChecks` describes. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompact

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.P3.ZkKeyChecksSound VerifyBytesZkSingleImported
  VerifyBytesZkSingleKeyed VerifyBytesZkKeyed CompactZkTransfer
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid CertiFri.P3.Wire GoldilocksExt3

/-- **The statement of a hiding outer key** `k` with system `sys` and fixed traces `T`: the
conclusion of CertiFRI's
`verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked`. -/
def OuterZkSoundImported (P : Profile) (vkBytes : ByteArray) (k : ZkKey)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) : Prop :=
      ImportedKeyFactsZk k sys T ∧
      (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
        P.verifyCompactZkBytesOf G vkBytes claimsBytes compactBytes =
          P.verifyCompactZkBytesOf G (encodeZkKey k) claimsBytes compactBytes) ∧
      let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
      let NT := fixedRootQueriesZk starkModel sys T
      let SQ := shardQueriesPrunedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf P k sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T
                  Goldilocks.toZMod P.bounds
                  (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk k sys T adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
                3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                hybridLoss 12 (NT + N) (NT + Q)

/-- **Soundness of the hiding outer proofs `ix verify` accepts.** When the Lean verifier accepts a
hiding outer proof under the profile `P` of the named preset and the outer key passes the key
check on the fixed traces `T` from the Rust shrinker, then `P.verifyCompactZkBytes` accepts, the
key bytes decode to a hiding key `k` with system `sys`, and CertiFRI's statement holds of them
(`OuterZkSoundImported`): an adversary with at most `Q` queries makes, with probability at most
the stated bound, an accepted compact proof whose `OneShardStatementHoldsFieldPlainFixedBaseZk`
fails.

The statement is about the outer system. What the accepted outer proof says about the inner
aggregate proof is the in-circuit verification it encodes, which only the recursive-composition
heuristic covers. -/
theorem outerVerify_zk_sound {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts true profile key claims proof = true)
    (hk : outerKeyChecks true profile key fixed = true) :
    ∃ P T k sys, outerProfile true profile = some P ∧ fixedTraceOfBytes fixed = some T ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      decodeZkKey key = some k ∧ k.toSystem = some sys ∧ OuterZkSoundImported P key k sys T := by
  obtain ⟨P, pre, T, hP, -, hT, hv, hchk⟩ := outerVerify_zk_checker h hk
  obtain ⟨k, sys, hd, hs, hsound⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked pre hchk
  exact ⟨P, T, k, sys, hP, hT, hv, hd, hs, hsound⟩

end Ix.Cert.MultiStark.OuterCompact

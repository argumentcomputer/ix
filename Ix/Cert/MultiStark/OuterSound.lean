import Ix.Cert.MultiStark.OuterChecks
import CertiFriProofs.P3.KeyChecksCompactSingle

/-! # Soundness of the outer STARK `ix verify` accepts (`Ix.Cert.MultiStark.OuterSound`)

`ix verify` verifies the outer (`IXSTARK6`) proof natively: CertiFRI's
`Profile.verifyCompactSingleBytes` on the outer key, the claim and the compact proof bytes. The
random-oracle theorems of CertiFRI about that verifier therefore apply to it directly. This file
composes `OuterCompact.outerVerify_hypotheses` with CertiFRI's checked compact theorems
(`KeyChecked.verifyCompactSingleBytes_soundness_ep1{Balanced,UltraZk,Fast}_checked_plain_field_base_tight`
and the `noFixed` forms), so that one statement, `outerVerify_sound`, runs from "the Lean outer
verifier and the outer key check accepted" to the field-balance base statement of the outer
system with the bound `tightBound 1 N_T N SQ Q W`.

What the statement is about: the outer system, the circuit of the recursive verifier program.
`OneShardStatementHoldsFieldPlainBase` says that the outer trace satisfies that circuit. That the
recursive verifier's execution in turn means the inner aggregate proof verifies is an in-circuit
verification, covered only by the recursive-composition heuristic
(`docs/recursion-soundness.md`), not by this theorem. The key bytes and the fixed traces' content
come from the Rust shrinker and the claim's words `0` and `1` from the outer program, as
`OuterChecks` describes. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompact

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness CertiFri.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound

/-- **The tight statement of an outer key with fixed traces** `T`: the conclusion of CertiFRI's
`verifyCompactSingleBytes_soundness_ep1X_checked_plain_field_base_tight` for the key `k` with
system `sys` that `vkBytes` decodes to. -/
def OuterSoundImported (P : Profile) (vkBytes : ByteArray) (k : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) : Prop :=
    keyWith k (FixedKeygen.fixedRoot sys T) = k ∧
    (keygenBytes k sys T).run keyedDigest = encodeKey k ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary k sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith k out.1.1 = k) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P k sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary k sys T adv)
              fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W

/-- **The tight statement of an outer key without fixed traces**: the conclusion of CertiFRI's
`verifyCompactSingleBytes_soundness_ep1X_noFixed_checked_plain_field_base_tight` for the key `k`
with system `sys`. -/
def OuterSoundNoFixed (P : Profile) (vkBytes : ByteArray) (k : Key)
    (sys : System Goldilocks Digest) : Prop :=
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
      P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
        P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
    (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                  (output out.1).2 = true) ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys (emptyTrace sys)
                Goldilocks.toZMod P.bounds
                (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
            (byteExperiment verifyM (adv (encodeKey k))
              fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
            tightBound 1 0 N SQ Q W)

/-- The preset of an outer FRI preset is one CertiFRI proves the compact theorems at. -/
theorem outerPreset_cases {profile : String} {pre : Preset}
    (h : outerPreset profile = some pre) :
    pre = .balanced ∨ pre = .ultraZk ∨ pre = .fast := by
  unfold outerPreset at h
  split at h <;> cases h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

/-- CertiFRI's checked compact theorem for an imported key, at every outer preset. -/
theorem outerSoundImported_of_check {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks} (hpre : pre = .balanced ∨ pre = .ultraZk ∨ pre = .fast)
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
      OuterSoundImported P vkBytes k sys T := by
  rcases hpre with rfl | rfl | rfl
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_tight
      hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_checked_plain_field_base_tight
      hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_checked_plain_field_base_tight hchk

/-- CertiFRI's checked compact theorem for a key without fixed traces, at every outer preset. -/
theorem outerSoundNoFixed_of_check {P : Profile} {pre : Preset} {vkBytes : ByteArray} {k : Key}
    (hpre : pre = .balanced ∨ pre = .ultraZk ∨ pre = .fast)
    (hdec : decodeKey vkBytes = some k) (hchk : P.keyChecksOneShardNoFixed pre k true = true) :
    ∃ sys, k.toSystem = some sys ∧ OuterSoundNoFixed P vkBytes k sys := by
  rcases hpre with rfl | rfl | rfl
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_tight
      hdec hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1UltraZk_noFixed_checked_plain_field_base_tight
      hdec hchk
  · exact KeyChecked.verifyCompactSingleBytes_soundness_ep1Fast_noFixed_checked_plain_field_base_tight
      hdec hchk

/-- **Soundness of the transparent outer proofs `ix verify` accepts.** When the Lean outer
verifier accepts the proof bytes for the outer key and claim under the profile `P` of the named
preset (`outerAccepts`) and the outer key passes the key check on the fixed traces from the Rust
shrinker (`outerKeyCheck`), then `P.verifyCompactSingleBytes` accepts, the key bytes decode to a
key `k` with system `sys` without stage-1 pinning, and either (fixed traces `T`) or (none)
CertiFRI's tight random-oracle statement holds of them: an adversary with at most `Q` queries and
transcript load at most `W` produces, with probability at most `tightBound 1 N_T N SQ Q W`, an
accepted compact proof whose outer statement `OneShardStatementHoldsFieldPlainBase` fails.

The statement is about the outer system (the recursive verifier's circuit). What the accepted
outer proof says about the inner aggregate proof is the in-circuit verification it encodes, which
only the recursive-composition heuristic covers. -/
theorem outerVerify_sound {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts false profile key claims proof = true)
    (hk : outerKeyCheck false profile key fixed = true) :
    ∃ P, outerProfile false profile = some P ∧ P.verifyCompactSingleBytes key claims proof = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey key = some k ∧
          k.toSystem = some sys ∧ OuterSoundImported P key k sys T) ∨
        (∃ k sys, decodeKey key = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixed P key k sys)) := by
  obtain ⟨P, pre, k, hP, hpre, hd, hv, hcase⟩ := outerVerify_hypotheses h hk
  have hcases := outerPreset_cases hpre
  refine ⟨P, hP, hv, ?_⟩
  rcases hcase with hnf | ⟨T, hT, himp⟩
  · obtain ⟨sys, hks, hs⟩ := outerSoundNoFixed_of_check hcases hd hnf
    exact Or.inr ⟨k, sys, hd, hks, hs⟩
  · obtain ⟨k', sys, hd', hks, hs⟩ := outerSoundImported_of_check hcases himp
    exact Or.inl ⟨T, k', sys, hT, hd', hks, hs⟩

end Ix.Cert.MultiStark.OuterCompact

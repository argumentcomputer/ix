import Ix.Cert.MultiStark.OuterCompiled
import Ix.Cert.MultiStark.OuterSound
import CertiFriProofs.P3.VerifyBytesOneShardCompactBits

/-! # Certified 124-Bit Soundness of the Compiled EP1 Balanced Verifier (`Ix.Cert.MultiStark.OuterCompiledSound`)

Composes the Path 1A semantic equality theorem `OuterCompiled.verifyEp1BalancedCompiled_eq`
(`verifyEp1BalancedCompiled bs = verifyEp1BalancedSpec bs`) with:
- `OuterCompact.outerVerify_sound` (`Ix.Cert.MultiStark.OuterSound`), giving CertiFRI's tight
  random-oracle bound `tightBound 1 NT N SQ Q W`, and
- CertiFRI's 124-bit checked compact single-proof soundness theorems
  `CertiFri.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124`
  (imported key with fixed traces `T`) and
  `CertiFri.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_bits_124`
  (key without fixed traces).

This module deliberately lives separately from `Ix.Cert.MultiStark.OuterCompiled` so that
`OuterCompiled.lean` stays Mathlib-free for fast `ix compile` closure freezing while
`OuterCompiledSound.lean` provides the full `E_thm` soundness certificate for the compiled
Endpoint 1 transparent `"balanced"` verifier.

## Trust boundary & external consumer premises
The compiled standalone ELF binary (`verifyEp1BalancedCompiled : ByteArray → Bool`) executes
`decodeEp1Frame` followed by `OuterCompact.outerAccepts false "balanced"` on the framed
`(vkBytes, claimsBytes, compactBytes)` triple. Note that key validation (`outerKeyCheck`) and
claim-commitment validation (`outerClaimOk`) remain external consumer premises outside the
`ByteArray → Bool` binary: a consumer invoking the binary must independently verify that the
decoded `vkBytes` passes `outerKeyCheck false "balanced" vkBytes fixed` (binding the outer key
to the expected system and fixed trace `fixed`, if any) and that `claimsBytes` matches the
expected program claim commitment (`outerClaimOk`).

## Route D `Ep1Bridge` shape (`*_ep1`)
`IxCC.Correct.Ep1Bridge.endToEnd_bytes_of` / `endToEnd_bytes_of_decided` require a stored `E_thm`
theorem whose top-level Pi type is literally
`∀ (bs : ByteArray), @Eq.{1} Bool (verifyEp1BalancedCompiled bs) Bool.true → P` (no extra binders
preceding the equality hypothesis). `verifyEp1BalancedCompiled_sound_tight_ep1` and
`verifyEp1BalancedCompiled_sound_bits_124_ep1` package the exact Route D shape by existentially
quantifying the decoded `(vkBytes, claimsBytes, compactBytes)` triple and universally quantifying
`fixed` and `outerKeyCheck` inside the conclusion `P`.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness CertiFri.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Ix.Cert.MultiStark.OuterCompact

/-- **124-bit soundness statement for an imported outer key with fixed traces `T`**
(matching `CertiFri.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124`). -/
def OuterSoundImportedBits124 (P : Profile) (vkBytes : ByteArray) (k : Key)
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
          (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124

/-- **124-bit soundness statement for an outer key without fixed traces**
(matching `CertiFri.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_bits_124`). -/
def OuterSoundNoFixedBits124 (P : Profile) (vkBytes : ByteArray) (k : Key)
    (sys : System Goldilocks Digest) : Prop :=
  (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes compactBytes : ByteArray),
    P.verifyCompactSingleBytesOf G vkBytes claimsBytes compactBytes =
      P.verifyCompactSingleBytesOf G (encodeKey k) claimsBytes compactBytes) ∧
  (let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
          ((Q + N + W : ℕ) : ℝ) / 2 ^ 124)

/-- If the compiled verifier accepts a framed byte sequence `bs`, then `bs` decodes to a valid
`(vkBytes, claimsBytes, compactBytes)` triple accepted by `OuterCompact.outerAccepts false "balanced"`. -/
theorem verifyEp1BalancedCompiled_frame_accepts {bs : ByteArray}
    (h : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true := by
  rw [verifyEp1BalancedCompiled_eq] at h
  unfold verifyEp1BalancedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    simp only [hdec] at h
    exact ⟨vkBytes, claimsBytes, compactBytes, rfl, h⟩

/-- **Tight soundness of the compiled EP1 transparent `"balanced"` verifier**: when
`verifyEp1BalancedCompiled` accepts a frame `bs` whose decoded key `vkBytes` passes
`outerKeyCheck false "balanced" vkBytes fixed`, `OuterCompact.outerVerify_sound` applies directly
to the decoded `(vkBytes, claimsBytes, compactBytes)` triple with CertiFRI's tight random-oracle
bound `tightBound 1 NT N SQ Q W`. -/
theorem verifyEp1BalancedCompiled_sound_tight {bs vkBytes claimsBytes compactBytes fixed : ByteArray}
    (h : verifyEp1BalancedCompiled bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hk : outerKeyCheck false "balanced" vkBytes fixed = true) :
    ∃ P, outerProfile false "balanced" = some P ∧
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixed P vkBytes k sys)) := by
  rw [verifyEp1BalancedCompiled_eq] at h
  unfold verifyEp1BalancedSpec at h
  rw [hdec] at h
  exact outerVerify_sound h hk

/-- **124-bit soundness (`E_thm`) of the compiled EP1 transparent `"balanced"` verifier**:
when `verifyEp1BalancedCompiled` accepts a framed input `bs` decoding to
`(vkBytes, claimsBytes, compactBytes)` and the outer key passes
`outerKeyCheck false "balanced" vkBytes fixed`, then `P.verifyCompactSingleBytes` accepts under
`outerProfile false "balanced"` and CertiFRI's 124-bit random-oracle soundness bound
(`((NT + Q) + (NT + N) + W) / 2^124` with fixed traces `T`, or `(Q + N + W) / 2^124` without fixed
traces) holds for the outer STARK system. -/
theorem verifyEp1BalancedCompiled_sound_bits_124 {bs vkBytes claimsBytes compactBytes fixed : ByteArray}
    (h : verifyEp1BalancedCompiled bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hk : outerKeyCheck false "balanced" vkBytes fixed = true) :
    ∃ P, outerProfile false "balanced" = some P ∧
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  rw [verifyEp1BalancedCompiled_eq] at h
  unfold verifyEp1BalancedSpec at h
  rw [hdec] at h
  obtain ⟨P, pre, k, hP, hpre, hd, hv, hcase⟩ := outerVerify_hypotheses h hk
  have hpreEq : pre = .balanced := by
    unfold outerPreset at hpre
    cases hpre; rfl
  subst hpreEq
  refine ⟨P, hP, hv, ?_⟩
  rcases hcase with hnf | ⟨T, hT, himp⟩
  · obtain ⟨sys, hks, hs⟩ :=
      CertiFri.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_noFixed_checked_plain_field_base_bits_124
        hd hnf
    exact Or.inr ⟨k, sys, hd, hks, hs⟩
  · obtain ⟨k', sys, hd', hks, hs⟩ :=
      CertiFri.P3.OneShardCompactBits.verifyCompactSingleBytes_soundness_ep1Balanced_checked_plain_field_base_bits_124
        himp
    exact Or.inl ⟨T, k', sys, hT, hd', hks, hs⟩

/-- **Route D `Ep1Bridge`-shaped tight soundness (`E_thm`)** of the compiled EP1 transparent
`"balanced"` verifier: exact top-level Pi type
`∀ (bs : ByteArray), verifyEp1BalancedCompiled bs = true → P` required by
`IxCC.Correct.Ep1Bridge.endToEnd_bytes_of` / `endToEnd_bytes_of_decided`. -/
theorem verifyEp1BalancedCompiled_sound_tight_ep1
    (bs : ByteArray)
    (h : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfile false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixed P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hacc⟩ :=
    verifyEp1BalancedCompiled_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hacc,
    fun _ hk => verifyEp1BalancedCompiled_sound_tight h hdec hk⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`)** of the compiled EP1 transparent
`"balanced"` verifier: exact top-level Pi type
`∀ (bs : ByteArray), verifyEp1BalancedCompiled bs = true → P` required by
`IxCC.Correct.Ep1Bridge.endToEnd_bytes_of` / `endToEnd_bytes_of_decided`. Composed via Route D
with a verified standalone Linux x86-64 ELF (`verifySoundStdinA`), every run that prints `#1` and
exits `0` implies in every model of `E_thm` that `stdin` decodes to a valid triple accepted by
`outerAccepts false "balanced"` and satisfies CertiFRI's 124-bit random-oracle soundness bound
whenever the consumer's `outerKeyCheck` holds. -/
theorem verifyEp1BalancedCompiled_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfile false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hacc⟩ :=
    verifyEp1BalancedCompiled_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hacc,
    fun _ hk => verifyEp1BalancedCompiled_sound_bits_124 h hdec hk⟩

/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_frame_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyEp1BalancedCompiled_frame_accepts

/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyEp1BalancedCompiled_sound_tight

/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyEp1BalancedCompiled_sound_bits_124

/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_tight_ep1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyEp1BalancedCompiled_sound_tight_ep1

/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyEp1BalancedCompiled_sound_bits_124_ep1

end Ix.Cert.MultiStark.OuterCompiled

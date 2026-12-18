import Ix.Cert.MultiStark.OuterClaimPinned
import Ix.Cert.MultiStark.OuterCompiledPinnedSound
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.MultiStark.Blake3Parity

/-! # Certified 124-Bit Soundness of the Claim-Binding EP1 Verifiers (`Ix.Cert.MultiStark.OuterClaimPinnedSound`)

Composes the Mathlib-free claim-binding, key-pinning strict compiled Endpoint 1 verifiers in
`Ix.Cert.MultiStark.OuterClaimPinned` (`verifyEp1ClaimCompactPinned` for `"compact"` =
`ULTRA_COMPACT_400KB_ZK`, the CLI default, and `verifyEp1ClaimBalancedPinned` for `"balanced"` =
`COMPACT_400KB_BALANCED`) with:
- `OuterCompiled.blake3_pure_hash_eq_of_digest_eq` (`Ix.Cert.MultiStark.OuterCompiledPinnedSound`,
  lifting `CertiFri.P3.Blake3.hash` equality to exact `Blake3.Pure.hash` equality via
  `Ix.Cert.MultiStark.blake3_eq_pure`),
- `OuterCompact.outerVerify_strict_sound` (`Ix.Cert.MultiStark.OuterSound`, tight ROM bound), and
- `OuterCompiled.outerVerify_strict_sound_bits_124` (`Ix.Cert.MultiStark.OuterCompiledSound`,
  CertiFRI's 124-bit ROM soundness bound for both `"compact"` and `"balanced"`).

## Route D `Ep1Bridge` shape (`*_ep1`)
`IxCC.Correct.Ep1Bridge.verify` requires a stored theorem whose top-level Pi type is
literally `∀ (bs : ByteArray), @Eq.{1} Bool (verifyEp1Claim...Pinned bs) Bool.true → P` (with no
preceding implicit parameters, universe parameters, or hidden section `variable`s).
`verifyEp1ClaimCompactPinned_sound_bits_124_ep1` and
`verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` (together with their tight companions) satisfy
this exact shape and conclude:
1. `bs` decodes to `(vkBytes, claimBytes, compactBytes)`, where `claimBytes` are the raw claim
   bytes supplied in the middle frame field (never prover-supplied outer claims),
2. `Blake3.Pure.hash vkBytes = pinned...VkHash` (and
   `CertiFri.P3.Blake3.hash vkBytes = pinned...VkDigest`),
3. `OuterCompact.outerAcceptsStrict false profile vkBytes (Ep1Claim.ep1OuterClaims claimBytes) compactBytes = true`,
4. `Ep1Claim.ep1OuterClaims claimBytes` equals the direct 18-word encoding
   `serializeSingleClaimWords ([1, 0] ++ digestWords (digestBytes pinnedAggrCVkDigest) ++ digestWords (CertiFri.P3.blake3 (Ep1Claim.ep1Statement claimBytes)))`,
   and `Ep1Claim.ep1Statement claimBytes` equals
   `ep1StatementWith CertiFri.P3.blake3 Ep1Claim.ep1Allowed 0 claimBytes`, and
5. CertiFRI's tight or 124-bit random-oracle soundness bound holds for `ep1OuterClaims claimBytes`
   whenever `outerKeyCheck false profile vkBytes fixed = true`.

## Trust boundary & external premises
Outer-key pinning, strict preprocessed-circuit activation (`rejectInactivePreprocessed := true`),
and deterministic outer-claim computation from `claimBytes` (binding `pinnedIxvmCVkDigest`,
`pinnedAggrCVkDigest`, and their entry indices) all execute **inside** the compiled binary.
Remaining external items:
- `outerKeyCheck false profile vkBytes fixed = true` is a closed Boolean fact about the pinned
  outer key bytes and their fixed traces, discharged off-binary by `lake exe ep1-pinned-keys`
  (`Scripts/CheckEp1PinnedKeys.lean`).
- Consistency of `Ep1Claim`'s compiled-in `ixvm-c` / `aggregation-c` digests with
  `tools/formal-aiur.keys` is checked outside the binary.
- Claim-policy admission (for example inspecting `axioms`, `assumptions`, and validator tags in
  `claimBytes`) and decoding `claimBytes` as `Ix.Claim.ser` remain the caller's responsibility.
- Translating outer STARK soundness for `ep1OuterClaims claimBytes` into validity of the inner
  `ix_aggr` tree and root claim is proved separately and remains conditional on those downstream
  theorems' hypotheses. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.P3.Wire
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.OuterCompact

/-! ## Compact Profile (`ULTRA_COMPACT_400KB_ZK`, CLI Default) -/

/-- Negative control (`compact`, claim-binding, `Blake3.Pure.hash` form): any frame whose
`vkBytes` does not hash under `Blake3.Pure.hash` to `pinnedCompactVkHash` is rejected. -/
theorem verifyEp1ClaimCompactPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedCompactVkHash) :
    verifyEp1ClaimCompactPinned bs = false :=
  verifyEp1ClaimCompactPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-- If `verifyEp1ClaimCompactPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` whose `vkBytes` has exact `Blake3.Pure.hash` equal to
`pinnedCompactVkHash` and is accepted by `outerAcceptsStrict false "compact"` on
`ep1OuterClaims claimBytes`. -/
theorem verifyEp1ClaimCompactPinned_frame_accepts_pure {bs : ByteArray}
    (h : verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hdig, hacc⟩ :=
    verifyEp1ClaimCompactPinned_frame_accepts h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec,
    blake3_pure_hash_eq_of_digest_eq hdig, hdig, hacc⟩

/-- Tight soundness of `verifyEp1ClaimCompactPinned` under `outerProfileStrict false "compact"`
on the derived canonical outer claims `ep1OuterClaims claimBytes`. -/
theorem verifyEp1ClaimCompactPinned_sound_tight
    {bs vkBytes claimBytes compactBytes fixed : ByteArray}
    (h : verifyEp1ClaimCompactPinned bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hk : outerKeyCheck false "compact" vkBytes fixed = true) :
    Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
    ∃ P, outerProfileStrict false "compact" = some P ∧
      P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixed P vkBytes k sys)) := by
  rw [verifyEp1ClaimCompactPinned_eq] at h
  unfold verifyEp1ClaimCompactPinnedSpec at h
  rw [hdec] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨blake3_pure_hash_eq_of_digest_eq h.1, outerVerify_strict_sound h.2 hk⟩

/-- 124-bit soundness of `verifyEp1ClaimCompactPinned` under `outerProfileStrict false "compact"`
on the derived canonical outer claims `ep1OuterClaims claimBytes`. -/
theorem verifyEp1ClaimCompactPinned_sound_bits_124
    {bs vkBytes claimBytes compactBytes fixed : ByteArray}
    (h : verifyEp1ClaimCompactPinned bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hk : outerKeyCheck false "compact" vkBytes fixed = true) :
    Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
    ∃ P, outerProfileStrict false "compact" = some P ∧
      P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  rw [verifyEp1ClaimCompactPinned_eq] at h
  unfold verifyEp1ClaimCompactPinnedSpec at h
  rw [hdec] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨blake3_pure_hash_eq_of_digest_eq h.1, outerVerify_strict_sound_bits_124 h.2 hk⟩

/-- **Route D `Ep1Bridge`-shaped tight soundness (`E_thm`)** of `verifyEp1ClaimCompactPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1ClaimCompactPinned bs = true → P`.
Acceptance is bound directly to the canonical `ep1OuterClaims claimBytes` derived from the frame's
`claimBytes` via `ep1Statement claimBytes` (no prover-supplied outer claims are accepted). -/
theorem verifyEp1ClaimCompactPinned_sound_tight_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0]
          ++ digestWords (digestBytes pinnedAggrCVkDigest)
          ++ digestWords (CertiFri.P3.blake3 (ep1Statement claimBytes))) ∧
      ep1Statement claimBytes =
        ep1StatementWith CertiFri.P3.blake3 ep1Allowed 0 claimBytes ∧
      ∀ fixed : ByteArray, outerKeyCheck false "compact" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "compact" = some P ∧
          P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixed P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimCompactPinned_frame_accepts_pure h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, rfl, rfl,
    fun _ hk => outerVerify_strict_sound hacc hk⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`)** of `verifyEp1ClaimCompactPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1ClaimCompactPinned bs = true → P`.
Composed via Route D with a verified standalone Linux x86-64 ELF, every modeled accepting run
implies that `stdin` decodes to `(vkBytes, claimBytes, compactBytes)` whose `vkBytes` hashes under
`Blake3.Pure.hash` to `pinnedCompactVkHash`, `outerAcceptsStrict false "compact"` accepts the
canonical outer claims `ep1OuterClaims claimBytes` derived from `ep1Statement claimBytes`, and
CertiFRI's 124-bit ROM soundness bound holds whenever `outerKeyCheck` holds. -/
theorem verifyEp1ClaimCompactPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0]
          ++ digestWords (digestBytes pinnedAggrCVkDigest)
          ++ digestWords (CertiFri.P3.blake3 (ep1Statement claimBytes))) ∧
      ep1Statement claimBytes =
        ep1StatementWith CertiFri.P3.blake3 ep1Allowed 0 claimBytes ∧
      ∀ fixed : ByteArray, outerKeyCheck false "compact" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "compact" = some P ∧
          P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimCompactPinned_frame_accepts_pure h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, rfl, rfl,
    fun _ hk => outerVerify_strict_sound_bits_124 hacc hk⟩

/-! ## Balanced Profile (`COMPACT_400KB_BALANCED`) -/

/-- Negative control (`balanced`, claim-binding, `Blake3.Pure.hash` form): any frame whose
`vkBytes` does not hash under `Blake3.Pure.hash` to `pinnedBalancedVkHash` is rejected. -/
theorem verifyEp1ClaimBalancedPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedBalancedVkHash) :
    verifyEp1ClaimBalancedPinned bs = false :=
  verifyEp1ClaimBalancedPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-- If `verifyEp1ClaimBalancedPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` whose `vkBytes` has exact `Blake3.Pure.hash` equal to
`pinnedBalancedVkHash` and is accepted by `outerAcceptsStrict false "balanced"` on
`ep1OuterClaims claimBytes`. -/
theorem verifyEp1ClaimBalancedPinned_frame_accepts_pure {bs : ByteArray}
    (h : verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hdig, hacc⟩ :=
    verifyEp1ClaimBalancedPinned_frame_accepts h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec,
    blake3_pure_hash_eq_of_digest_eq hdig, hdig, hacc⟩

/-- Tight soundness of `verifyEp1ClaimBalancedPinned` under `outerProfileStrict false "balanced"`
on the derived canonical outer claims `ep1OuterClaims claimBytes`. -/
theorem verifyEp1ClaimBalancedPinned_sound_tight
    {bs vkBytes claimBytes compactBytes fixed : ByteArray}
    (h : verifyEp1ClaimBalancedPinned bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hk : outerKeyCheck false "balanced" vkBytes fixed = true) :
    Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
    ∃ P, outerProfileStrict false "balanced" = some P ∧
      P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixed P vkBytes k sys)) := by
  rw [verifyEp1ClaimBalancedPinned_eq] at h
  unfold verifyEp1ClaimBalancedPinnedSpec at h
  rw [hdec] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨blake3_pure_hash_eq_of_digest_eq h.1, outerVerify_strict_sound h.2 hk⟩

/-- 124-bit soundness of `verifyEp1ClaimBalancedPinned` under `outerProfileStrict false "balanced"`
on the derived canonical outer claims `ep1OuterClaims claimBytes`. -/
theorem verifyEp1ClaimBalancedPinned_sound_bits_124
    {bs vkBytes claimBytes compactBytes fixed : ByteArray}
    (h : verifyEp1ClaimBalancedPinned bs = true)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hk : outerKeyCheck false "balanced" vkBytes fixed = true) :
    Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
    ∃ P, outerProfileStrict false "balanced" = some P ∧
      P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  rw [verifyEp1ClaimBalancedPinned_eq] at h
  unfold verifyEp1ClaimBalancedPinnedSpec at h
  rw [hdec] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨blake3_pure_hash_eq_of_digest_eq h.1, outerVerify_strict_sound_bits_124 h.2 hk⟩

/-- **Route D `Ep1Bridge`-shaped tight soundness (`E_thm`)** of `verifyEp1ClaimBalancedPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1ClaimBalancedPinned bs = true → P`.
Acceptance is bound directly to the canonical `ep1OuterClaims claimBytes` derived from the frame's
`claimBytes` via `ep1Statement claimBytes` (no prover-supplied outer claims are accepted). -/
theorem verifyEp1ClaimBalancedPinned_sound_tight_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0]
          ++ digestWords (digestBytes pinnedAggrCVkDigest)
          ++ digestWords (CertiFri.P3.blake3 (ep1Statement claimBytes))) ∧
      ep1Statement claimBytes =
        ep1StatementWith CertiFri.P3.blake3 ep1Allowed 0 claimBytes ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixed P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimBalancedPinned_frame_accepts_pure h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, rfl, rfl,
    fun _ hk => outerVerify_strict_sound hacc hk⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`)** of `verifyEp1ClaimBalancedPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1ClaimBalancedPinned bs = true → P`.
Composed via Route D with a verified standalone Linux x86-64 ELF, every modeled accepting run
implies that `stdin` decodes to `(vkBytes, claimBytes, compactBytes)` whose `vkBytes` hashes under
`Blake3.Pure.hash` to `pinnedBalancedVkHash`, `outerAcceptsStrict false "balanced"` accepts the
canonical outer claims `ep1OuterClaims claimBytes` derived from `ep1Statement claimBytes`, and
CertiFRI's 124-bit ROM soundness bound holds whenever `outerKeyCheck` holds. -/
theorem verifyEp1ClaimBalancedPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0]
          ++ digestWords (digestBytes pinnedAggrCVkDigest)
          ++ digestWords (CertiFri.P3.blake3 (ep1Statement claimBytes))) ∧
      ep1Statement claimBytes =
        ep1StatementWith CertiFri.P3.blake3 ep1Allowed 0 claimBytes ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimBalancedPinned_frame_accepts_pure h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, rfl, rfl,
    fun _ hk => outerVerify_strict_sound_bits_124 hacc hk⟩

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_frame_accepts_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_frame_accepts_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_sound_tight

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_sound_bits_124

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_tight_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_sound_tight_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_frame_accepts_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_frame_accepts_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_sound_tight

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_sound_bits_124

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_tight_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_sound_tight_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_sound_bits_124_ep1

end Ix.Cert.MultiStark.OuterCompiled

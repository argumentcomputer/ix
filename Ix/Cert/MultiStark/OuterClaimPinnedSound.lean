import Ix.Cert.MultiStark.OuterClaimPinned
import Ix.Cert.MultiStark.OuterCompiledPinnedSound

/-! # Certified 124-Bit Soundness of Claim-Pinning 1-Hop EP1 Verifiers (`Ix.Cert.MultiStark.OuterClaimPinnedSound`)

Composes the Mathlib-free claim- and key-pinning strict compiled Endpoint 1 verifiers in
`Ix.Cert.MultiStark.OuterClaimPinned` (`verifyEp1ClaimCompactPinned`, `verifyEp1ClaimBalancedPinned`)
with:
- `Ix.Cert.MultiStark.Blake3Parity.blake3_eq_pure` (exact `Blake3.Pure.hash` parity),
- `OuterCompact.outerVerify_strict_sound` (tight ROM bound), and
- `OuterCompiled.outerVerify_strict_sound_bits_124` (CertiFRI's 124-bit ROM soundness bound).

## Route D `Ep1Bridge` shape (`*_ep1`)
`verifyEp1ClaimCompactPinned_sound_bits_124_ep1` and
`verifyEp1ClaimBalancedPinned_sound_bits_124_ep1` (and their tight companions) have the exact
top-level Pi type `∀ (bs : ByteArray), verifyEp1Claim...Pinned bs = true → P` required by
`IxCC.Correct.Ep1Bridge.verify` / `verify_sound`, concluding:
1. `bs` decodes to `(vkBytes, claimBytes, compactBytes)`,
2. `Blake3.Pure.hash vkBytes = pinned...VkHash` and `Blake3.hash vkBytes = pinned...VkDigest`,
3. `outerAcceptsStrict false profile vkBytes (ep1OuterClaims claimBytes) compactBytes = true`,
4. `ep1OuterClaims claimBytes` equals the explicit 18-word outer claim binding
   `pinnedAggrCVkDigest` and `blake3 (ep1StatementWith blake3 ep1Allowed 0 claimBytes)`, and
5. CertiFRI's 124-bit (or tight) ROM soundness bound holds for `ep1OuterClaims claimBytes`
   whenever `outerKeyCheck false profile vkBytes fixed = true`.

Because both outer-key pinning and inner-VK + claim-bytes binding happen **inside** the compiled
Lean verifier, H1 is closed for the 1-hop standalone EP1 verifier once Phase D2 builds and pins the
ELF on the unified IxCC certificate mode. `ClaimPolicy` remains a pure relying-party check on
`claimBytes` outside the ELF. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim

/-! ## Pinned Inner-Key `Blake3.Pure.hash` Constants -/

/-- Pinned `Blake3.Pure.hash` of the `ixvm-c` verifying key (`tools/formal-aiur.keys`). -/
def pinnedIxvmCVkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedIxvmCVkDigest

/-- Pinned `Blake3.Pure.hash` of the `aggregation-c` verifying key (`tools/formal-aiur.keys`). -/
def pinnedAggrCVkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedAggrCVkDigest

/-- Negative control (`balanced`, `Blake3.Pure.hash` form). -/
theorem verifyEp1ClaimBalancedPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedBalancedVkHash) :
    verifyEp1ClaimBalancedPinned bs = false :=
  verifyEp1ClaimBalancedPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-- Negative control (`compact`, `Blake3.Pure.hash` form). -/
theorem verifyEp1ClaimCompactPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedCompactVkHash) :
    verifyEp1ClaimCompactPinned bs = false :=
  verifyEp1ClaimCompactPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-! ## Balanced Profile (`COMPACT_400KB_BALANCED`): Frame Acceptance & Soundness -/

/-- If `verifyEp1ClaimBalancedPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `Blake3.Pure.hash vkBytes = pinnedBalancedVkHash` and
`outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimBalancedPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimBalancedPinned_eq] at h
  unfold verifyEp1ClaimBalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- Tight soundness of `verifyEp1ClaimBalancedPinned` under `outerProfileStrict false "balanced"`. -/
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

/-- 124-bit soundness of `verifyEp1ClaimBalancedPinned` under `outerProfileStrict false "balanced"`. -/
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
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1ClaimBalancedPinned bs = true → P`. -/
theorem verifyEp1ClaimBalancedPinned_sound_tight_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0] ++ digestWords pinnedAggrCVkDigest.toBytes ++
          digestWords (Cryptix.CertiFRI.P3.blake3
            (ep1StatementWith (fun bs => (Cryptix.B2M16.root bs).toBytes) ep1Allowed 0 claimBytes))) ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixed P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimBalancedPinned_frame_accepts h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, rfl,
    fun _ hk => (verifyEp1ClaimBalancedPinned_sound_tight h hdec hk).2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`)** of `verifyEp1ClaimBalancedPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1ClaimBalancedPinned bs = true → P`. -/
theorem verifyEp1ClaimBalancedPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0] ++ digestWords pinnedAggrCVkDigest.toBytes ++
          digestWords (Cryptix.CertiFRI.P3.blake3
            (ep1StatementWith (fun bs => (Cryptix.B2M16.root bs).toBytes) ep1Allowed 0 claimBytes))) ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimBalancedPinned_frame_accepts h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, rfl,
    fun _ hk => (verifyEp1ClaimBalancedPinned_sound_bits_124 h hdec hk).2⟩

/-! ## Compact Profile (`ULTRA_COMPACT_400KB_ZK`, CLI Default): Frame Acceptance & Soundness -/

/-- If `verifyEp1ClaimCompactPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `Blake3.Pure.hash vkBytes = pinnedCompactVkHash` and
`outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimCompactPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimCompactPinned_eq] at h
  unfold verifyEp1ClaimCompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- Tight soundness of `verifyEp1ClaimCompactPinned` under `outerProfileStrict false "compact"`. -/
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

/-- 124-bit soundness of `verifyEp1ClaimCompactPinned` under `outerProfileStrict false "compact"`. -/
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
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1ClaimCompactPinned bs = true → P`. -/
theorem verifyEp1ClaimCompactPinned_sound_tight_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0] ++ digestWords pinnedAggrCVkDigest.toBytes ++
          digestWords (Cryptix.CertiFRI.P3.blake3
            (ep1StatementWith (fun bs => (Cryptix.B2M16.root bs).toBytes) ep1Allowed 0 claimBytes))) ∧
      ∀ fixed : ByteArray, outerKeyCheck false "compact" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "compact" = some P ∧
          P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImported P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixed P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimCompactPinned_frame_accepts h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, rfl,
    fun _ hk => (verifyEp1ClaimCompactPinned_sound_tight h hdec hk).2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`)** of `verifyEp1ClaimCompactPinned`:
exact top-level Pi type `∀ (bs : ByteArray), verifyEp1ClaimCompactPinned bs = true → P`. -/
theorem verifyEp1ClaimCompactPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0] ++ digestWords pinnedAggrCVkDigest.toBytes ++
          digestWords (Cryptix.CertiFRI.P3.blake3
            (ep1StatementWith (fun bs => (Cryptix.B2M16.root bs).toBytes) ep1Allowed 0 claimBytes))) ∧
      ∀ fixed : ByteArray, outerKeyCheck false "compact" vkBytes fixed = true →
        ∃ P, outerProfileStrict false "compact" = some P ∧
          P.verifyCompactSingleBytes vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
            (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimCompactPinned_frame_accepts h
  exact ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, rfl,
    fun _ hk => (verifyEp1ClaimCompactPinned_sound_bits_124 h hdec hk).2⟩

/-- Compatibility alias for `verifyEp1ClaimBalancedPinned_frame_accepts`. -/
theorem verifyEp1ClaimBalancedPinned_frame_accepts_pure {bs : ByteArray}
    (h : verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true :=
  verifyEp1ClaimBalancedPinned_frame_accepts h

/-- Compatibility alias for `verifyEp1ClaimCompactPinned_frame_accepts`. -/
theorem verifyEp1ClaimCompactPinned_frame_accepts_pure {bs : ByteArray}
    (h : verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true :=
  verifyEp1ClaimCompactPinned_frame_accepts h

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_tight_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_sound_tight_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_tight_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_sound_tight_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_sound_bits_124_ep1

end Ix.Cert.MultiStark.OuterCompiled

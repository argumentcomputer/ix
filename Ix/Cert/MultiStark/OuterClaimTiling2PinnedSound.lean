import Ix.Cert.MultiStark.OuterClaimTiling2Pinned
import Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound

/-! # Certified 124-Bit Soundness of Claim-Pinning 4-Hop EP1 Verifiers (`Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound`)

The claim-binding 4-hop counterpart of `Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound`. For
each claim- and key-pinning verifier of `Ix.Cert.MultiStark.OuterClaimTiling2Pinned`, proves the
exact Route D `Ep1Bridge`-shaped theorem (`∀ (bs : ByteArray), verifier bs = true → P`):

| verifier | theorem | bound |
|---|---|---|
| `verifyEp1ClaimTiling2CompactPinned` | `verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1` | `2^-124` |
| `verifyEp1ClaimTiling2BalancedPinned` | `verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` | `2^-124` |
| `verifyEp1ClaimTiling2ZkCompactPinnedSpec` | `verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1` | `2^-123.7` |
| `verifyEp1ClaimTiling2ZkBalancedPinnedSpec` | `verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1` | `2^-123.7` |

Every theorem exposes:
1. the decoded `(vkBytes, claimBytes, compactBytes)` frame,
2. exact outer-VK pinning (`Blake3.Pure.hash vkBytes = pinnedTiling2...VkHash`),
3. exact claim-chain derivation `ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes)`
   binding `(pinnedAggrCVkDigest, blake3 (ep1StatementWith blake3 ep1Allowed 0 claimBytes))`
   through the 3 compiled-in `hop_pins` (`836727cf... -> dc10d7b3... -> 7e092b27...`),
4. `outerAcceptsStrict` on `ep1Tiling2OuterClaims claimBytes`, and
5. `TerminalOuterSoundBits124` / `TerminalOuterZkSoundBits123_7` on `ep1Tiling2OuterClaims claimBytes`.

Committed-key restatements live in `Ix.Cert.MultiStark.OuterClaimTiling2PinnedRoot`, and the
connection to `OuterTiling2MixedLink` / `OuterTiling2SingleLink` (including the shipped hop-1 key
`836727cf...`) lives in `Ix.Cert.ProgramBridge.OuterTiling2ShippedLink`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.P3.Wire
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim

/-! ### Transparent `compact-lb5` -/

/-- If `verifyEp1ClaimTiling2CompactPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash`
and `outerAcceptsStrict false "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimTiling2CompactPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2CompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      outerAcceptsStrict false "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimTiling2CompactPinned_eq] at h
  unfold verifyEp1ClaimTiling2CompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`) of
`verifyEp1ClaimTiling2CompactPinned`**: top-level type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2CompactPinned bs = true → P`. -/
theorem verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerAcceptsStrict false "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      TerminalOuterSoundBits124 "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2CompactPinned_frame_accepts h
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ?_, hacc,
    terminalOuterSoundBits124_of_accepts hacc⟩
  rw [← ep1Tiling2OuterClaims32_eq]
  exact ep1Tiling2OuterClaims?_eq_some claimBytes

/-- Negative control (`compact-lb5`, 4-hop, `Blake3.Pure.hash` form). -/
theorem verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedTiling2CompactVkHash) :
    verifyEp1ClaimTiling2CompactPinned bs = false :=
  verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-! ### Transparent `balanced-lb5` -/

/-- If `verifyEp1ClaimTiling2BalancedPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash`
and `outerAcceptsStrict false "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimTiling2BalancedPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimTiling2BalancedPinned_eq] at h
  unfold verifyEp1ClaimTiling2BalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`) of
`verifyEp1ClaimTiling2BalancedPinned`**: top-level type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2BalancedPinned bs = true → P`. -/
theorem verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      TerminalOuterSoundBits124 "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_frame_accepts h
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ?_, hacc,
    terminalOuterSoundBits124_of_accepts hacc⟩
  rw [← ep1Tiling2OuterClaims32_eq]
  exact ep1Tiling2OuterClaims?_eq_some claimBytes

/-- Negative control (`balanced-lb5`, 4-hop, `Blake3.Pure.hash` form). -/
theorem verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedTiling2BalancedVkHash) :
    verifyEp1ClaimTiling2BalancedPinned bs = false :=
  verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-! ### Hiding `compact-lb5` and `balanced-lb5` (Reference Verifiers Only) -/

/-- Frame acceptance of `verifyEp1ClaimTiling2ZkCompactPinnedSpec`. -/
theorem verifyEp1ClaimTiling2ZkCompactPinnedSpec_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2ZkCompactPinnedSpec bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkCompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkCompactVkDigest ∧
      outerAcceptsStrict true "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  unfold verifyEp1ClaimTiling2ZkCompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- 123.7-bit soundness of `verifyEp1ClaimTiling2ZkCompactPinnedSpec` (reference hiding verifier;
soundness only, no hiding property proved). -/
theorem verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkCompactPinnedSpec bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkCompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkCompactVkDigest ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerAcceptsStrict true "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      TerminalOuterZkSoundBits123_7 "compact-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2ZkCompactPinnedSpec_frame_accepts h
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ?_, hacc,
    terminalOuterZkSoundBits123_7_of_accepts hacc⟩
  rw [← ep1Tiling2OuterClaims32_eq]
  exact ep1Tiling2OuterClaims?_eq_some claimBytes

/-- Frame acceptance of `verifyEp1ClaimTiling2ZkBalancedPinnedSpec`. -/
theorem verifyEp1ClaimTiling2ZkBalancedPinnedSpec_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimTiling2ZkBalancedPinnedSpec bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkBalancedVkDigest ∧
      outerAcceptsStrict true "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
  unfold verifyEp1ClaimTiling2ZkBalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- 123.7-bit soundness of `verifyEp1ClaimTiling2ZkBalancedPinnedSpec` (reference hiding verifier;
soundness only, no hiding property proved). -/
theorem verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkBalancedPinnedSpec bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkBalancedVkDigest ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      outerAcceptsStrict true "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      TerminalOuterZkSoundBits123_7 "balanced-lb5" vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimTiling2ZkBalancedPinnedSpec_frame_accepts h
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ?_, hacc,
    terminalOuterZkSoundBits123_7_of_accepts hacc⟩
  rw [← ep1Tiling2OuterClaims32_eq]
  exact ep1Tiling2OuterClaims?_eq_some claimBytes

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1

end Ix.Cert.MultiStark.OuterCompiled

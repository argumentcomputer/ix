import Ix.Cert.MultiStark.Ep1Claim
import Ix.Cert.MultiStark.OuterCompiledPinned

/-! # Claim-Binding Standalone Endpoint 1 Verifiers (`Ix.Cert.MultiStark.OuterClaimPinned`)

Self-contained, Mathlib-free, IxCC-compilable **claim-binding and key-pinning** strict outer
verifiers for the shipped 1-hop `compiled-trace-v1` transparent Endpoint 1 presets:
- `"compact"` (`OuterFriParams::ULTRA_COMPACT_400KB_ZK`: `lb=4, q=55, qpow=30, mla=3, lfp=8`,
  CLI default),
- `"balanced"` (`OuterFriParams::COMPACT_400KB_BALANCED`: `lb=4, q=58, qpow=28, mla=3, lfp=8`).

Unlike `verifyEp1CompactPinned` and `verifyEp1BalancedPinned` in
`Ix.Cert.MultiStark.OuterCompiledPinned` (which accept prover-supplied outer claim bytes in the
middle frame field), every entry point here (`verifyEp1ClaimCompactPinned`,
`verifyEp1ClaimBalancedPinned`):
1. Decodes the length-prefixed `(vkBytes, claimBytes, compactBytes)` frame via
   `OuterCompiled.decodeEp1Frame` (exact EOF), where `claimBytes` are the raw `Ix.Claim.ser`
   bytes rather than prover-supplied outer claims.
2. Computes `blake3KeyDigest32 vkBytes` and rejects any frame whose outer verifying key does not
   match the pinned digest (`pinnedCompactVkDigest` / `pinnedBalancedVkDigest`).
3. Deterministically computes the canonical 160-byte 1-hop outer claims
   `Ep1Claim.ep1OuterClaims32 claimBytes` from `claimBytes` and the compiled-in `ixvm-c` and
   `aggregation-c` key pins (direct `[1, 0] ++ aggrVk ++ stmtDigest` layout only; no alternative
   outer-claim encoding is accepted and no outer claims are read from the prover).
4. Runs the monomorphized strict outer STARK verifier (`verifyCompactCompact32Strict` /
   `verifyCompactBalanced32Strict`), enforcing `rejectInactivePreprocessed := true`.

## Grounded-compile discipline
This module stays strictly Mathlib-free (importing only `Ix.Cert.MultiStark.Ep1Claim` and
`Ix.Cert.MultiStark.OuterCompiledPinned`). The two executable entries add only straight-line
calls to `decodeEp1Frame`, `digestBeq`, `blake3KeyDigest32`, `Ep1Claim.ep1OuterClaims32`, and
`verifyCompact{Compact,Balanced}32Strict` — zero `String` literals, zero closures, zero
`List.map`, zero typeclass dictionaries, zero `Id.run`, and zero `Nat ≥ 2^63` in heap values.
Claim-policy checks (`ClaimPolicy.refusal`) remain outside these entries; callers inspect the
exact `claimBytes` passed in the middle frame field. Full Route D 124-bit soundness certificates
live in `Ix.Cert.MultiStark.OuterClaimPinnedSound`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open CertiFri.P3
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.OuterCompact

/-! ## Section 1: Claim-Binding Key-Pinning Entry Points & Reference Specifications -/

/-- **Claim-binding, key-pinning compiled Endpoint 1 transparent `"compact"`
(`ULTRA_COMPACT_400KB_ZK`, CLI default) strict outer verifier**: decodes the length-prefixed
`(vkBytes, claimBytes, compactBytes)` frame, verifies
`blake3KeyDigest32 vkBytes == pinnedCompactVkDigest`, computes the canonical 1-hop outer claims
`ep1OuterClaims32 claimBytes`, and runs `verifyCompactCompact32Strict`. -/
def verifyEp1ClaimCompactPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedCompactVkDigest then false
    else
      verifyCompactCompact32Strict vkBytes (ep1OuterClaims32 claimBytes) compactBytes

/-- **Claim-binding, key-pinning compiled Endpoint 1 transparent `"balanced"`
(`COMPACT_400KB_BALANCED`) strict outer verifier**: decodes the length-prefixed
`(vkBytes, claimBytes, compactBytes)` frame, verifies
`blake3KeyDigest32 vkBytes == pinnedBalancedVkDigest`, computes the canonical 1-hop outer claims
`ep1OuterClaims32 claimBytes`, and runs `verifyCompactBalanced32Strict`. -/
def verifyEp1ClaimBalancedPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedBalancedVkDigest then false
    else
      verifyCompactBalanced32Strict vkBytes (ep1OuterClaims32 claimBytes) compactBytes

/-- Reference specification for `verifyEp1ClaimCompactPinned`. -/
def verifyEp1ClaimCompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedCompactVkDigest) &&
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes

/-- Reference specification for `verifyEp1ClaimBalancedPinned`. -/
def verifyEp1ClaimBalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedBalancedVkDigest) &&
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes

/-! ## Section 2: Exact Semantic Equality, Frame Acceptance & Negative Controls -/

/-- **Exact semantic equality (`compact`, claim-binding, key-pinned & strict)**:
`verifyEp1ClaimCompactPinned` accepts `bs` iff `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `CertiFri.P3.Blake3.hash vkBytes = pinnedCompactVkDigest`
and `OuterCompact.outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimCompactPinned_eq :
    ∀ bs : ByteArray, verifyEp1ClaimCompactPinned bs = verifyEp1ClaimCompactPinnedSpec bs := by
  intro bs
  unfold verifyEp1ClaimCompactPinned verifyEp1ClaimCompactPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, ep1OuterClaims32_eq, verifyCompactCompact32Strict_eq]
    cases (Blake3.hash vkBytes == pinnedCompactVkDigest) <;> rfl

/-- **Exact semantic equality (`balanced`, claim-binding, key-pinned & strict)**:
`verifyEp1ClaimBalancedPinned` accepts `bs` iff `bs` decodes to
`(vkBytes, claimBytes, compactBytes)` with `CertiFri.P3.Blake3.hash vkBytes = pinnedBalancedVkDigest`
and `OuterCompact.outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true`. -/
theorem verifyEp1ClaimBalancedPinned_eq :
    ∀ bs : ByteArray, verifyEp1ClaimBalancedPinned bs = verifyEp1ClaimBalancedPinnedSpec bs := by
  intro bs
  unfold verifyEp1ClaimBalancedPinned verifyEp1ClaimBalancedPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, ep1OuterClaims32_eq, verifyCompactBalanced32Strict_eq]
    cases (Blake3.hash vkBytes == pinnedBalancedVkDigest) <;> rfl

/-- **Frame acceptance (`compact`)**: if `verifyEp1ClaimCompactPinned` accepts `bs`, then `bs`
decodes to `(vkBytes, claimBytes, compactBytes)` with `Blake3.hash vkBytes = pinnedCompactVkDigest`
and `outerAcceptsStrict false "compact"` accepting `ep1OuterClaims claimBytes`. -/
theorem verifyEp1ClaimCompactPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimCompactPinned_eq] at h
  unfold verifyEp1ClaimCompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl, h.1, h.2⟩

/-- **Frame acceptance (`balanced`)**: if `verifyEp1ClaimBalancedPinned` accepts `bs`, then `bs`
decodes to `(vkBytes, claimBytes, compactBytes)` with `Blake3.hash vkBytes = pinnedBalancedVkDigest`
and `outerAcceptsStrict false "balanced"` accepting `ep1OuterClaims claimBytes`. -/
theorem verifyEp1ClaimBalancedPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true := by
  rw [verifyEp1ClaimBalancedPinned_eq] at h
  unfold verifyEp1ClaimBalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimBytes, compactBytes, rfl, h.1, h.2⟩

/-- **Negative control (`compact`)**: any frame whose `vkBytes` has a BLAKE3 digest other than
`pinnedCompactVkDigest` is unconditionally rejected by `verifyEp1ClaimCompactPinned`. -/
theorem verifyEp1ClaimCompactPinned_rejects_wrong_vk
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedCompactVkDigest) :
    verifyEp1ClaimCompactPinned bs = false := by
  rw [verifyEp1ClaimCompactPinned_eq]
  unfold verifyEp1ClaimCompactPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedCompactVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Negative control (`compact`, byte-digest form)**: any frame whose
`CertiFri.P3.blake3 vkBytes` differs from `pinnedCompactVkDigest.toBytes` is rejected by
`verifyEp1ClaimCompactPinned`. -/
theorem verifyEp1ClaimCompactPinned_rejects_wrong_vk_bytes
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : CertiFri.P3.blake3 vkBytes ≠ pinnedCompactVkDigest.toBytes) :
    verifyEp1ClaimCompactPinned bs = false :=
  verifyEp1ClaimCompactPinned_rejects_wrong_vk hdec fun heq => hne (congrArg Digest.toBytes heq)

/-- **Negative control (`balanced`)**: any frame whose `vkBytes` has a BLAKE3 digest other than
`pinnedBalancedVkDigest` is unconditionally rejected by `verifyEp1ClaimBalancedPinned`. -/
theorem verifyEp1ClaimBalancedPinned_rejects_wrong_vk
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedBalancedVkDigest) :
    verifyEp1ClaimBalancedPinned bs = false := by
  rw [verifyEp1ClaimBalancedPinned_eq]
  unfold verifyEp1ClaimBalancedPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedBalancedVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- **Negative control (`balanced`, byte-digest form)**: any frame whose
`CertiFri.P3.blake3 vkBytes` differs from `pinnedBalancedVkDigest.toBytes` is rejected by
`verifyEp1ClaimBalancedPinned`. -/
theorem verifyEp1ClaimBalancedPinned_rejects_wrong_vk_bytes
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : CertiFri.P3.blake3 vkBytes ≠ pinnedBalancedVkDigest.toBytes) :
    verifyEp1ClaimBalancedPinned bs = false :=
  verifyEp1ClaimBalancedPinned_rejects_wrong_vk hdec fun heq => hne (congrArg Digest.toBytes heq)

/-- **Negative control (`compact`, malformed frame)**: any input that `decodeEp1Frame` rejects is
rejected by `verifyEp1ClaimCompactPinned`. -/
theorem verifyEp1ClaimCompactPinned_rejects_malformed_frame {bs : ByteArray}
    (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimCompactPinned bs = false := by
  unfold verifyEp1ClaimCompactPinned
  rw [hdec]

/-- **Negative control (`balanced`, malformed frame)**: any input that `decodeEp1Frame` rejects is
rejected by `verifyEp1ClaimBalancedPinned`. -/
theorem verifyEp1ClaimBalancedPinned_rejects_malformed_frame {bs : ByteArray}
    (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimBalancedPinned bs = false := by
  unfold verifyEp1ClaimBalancedPinned
  rw [hdec]

/-- **Negative control (`compact`, unaccepted claim)**: any frame for which
`outerAcceptsStrict false "compact"` rejects the derived `ep1OuterClaims claimBytes` is rejected
by `verifyEp1ClaimCompactPinned`. -/
theorem verifyEp1ClaimCompactPinned_rejects_wrong_claim
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hrej : outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = false) :
    verifyEp1ClaimCompactPinned bs = false := by
  rw [verifyEp1ClaimCompactPinned_eq]
  unfold verifyEp1ClaimCompactPinnedSpec
  simp [hdec, hrej]

/-- **Negative control (`balanced`, unaccepted claim)**: any frame for which
`outerAcceptsStrict false "balanced"` rejects the derived `ep1OuterClaims claimBytes` is rejected
by `verifyEp1ClaimBalancedPinned`. -/
theorem verifyEp1ClaimBalancedPinned_rejects_wrong_claim
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hrej : outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = false) :
    verifyEp1ClaimBalancedPinned bs = false := by
  rw [verifyEp1ClaimBalancedPinned_eq]
  unfold verifyEp1ClaimBalancedPinnedSpec
  simp [hdec, hrej]

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_rejects_wrong_vk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_rejects_wrong_vk_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_rejects_wrong_vk_bytes

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_rejects_wrong_vk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_rejects_wrong_vk_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_rejects_wrong_vk_bytes

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_rejects_malformed_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_rejects_malformed_frame

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_rejects_malformed_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_rejects_malformed_frame

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_rejects_wrong_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_rejects_wrong_claim

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_rejects_wrong_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_rejects_wrong_claim

end Ix.Cert.MultiStark.OuterCompiled

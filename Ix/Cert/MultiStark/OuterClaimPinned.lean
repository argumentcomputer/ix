import Ix.Cert.MultiStark.Ep1Claim

/-! # Claim- and Key-Pinning 1-Hop Standalone EP1 Verifiers (`Ix.Cert.MultiStark.OuterClaimPinned`)

Self-contained, Mathlib-free, IxCC-compilable **claim- and key-pinning** strict outer verifiers for
the shipped 1-hop `compiled-trace-v1` transparent Endpoint 1 presets (`"compact"` and `"balanced"`).

Unlike `OuterCompiledPinned.verifyEp1{Compact,Balanced}Pinned` (which accept prover-supplied outer
claims bytes in the middle frame field), every entry point here takes the length-prefixed frame
`vkBytes ‖ claimBytes ‖ compactBytes`, where `claimBytes` are the exact `Ix.Claim.ser` bytes:
1. Decodes `decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes)`.
2. Verifies `blake3KeyDigest32 vkBytes == pinned{Compact,Balanced}VkDigest`.
3. Computes `Ep1Claim.ep1OuterClaims32 claimBytes` **inside the verified Lean function** from the
   four compiled-in inner key pins (`ixvm-c` and `aggregation-c` verifying-key digests and entry
   indices). The prover never supplies outer claims, eliminating the CompressWrap encoding
   disjunction and closing H1 inside the verifier itself.
4. Runs the monomorphized strict outer STARK verifier (`verifyCompact{Compact,Balanced}32Strict`,
   enforcing `rejectInactivePreprocessed := true`).

`OuterCompiledPinned.lean` is kept untouched so existing Route D pins and ELFs do not move until
Phase D2 ELF rotation. Full Route D 124-bit soundness capstones live in
`Ix.Cert.MultiStark.OuterClaimPinnedSound`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.Ep1Claim

/-! ## Section 1: Claim-Pinning 1-Hop Verifiers & Reference Specifications -/

/-- **Claim- and key-pinning compiled Endpoint 1 transparent `"balanced"` strict outer verifier**:
decodes `(vkBytes, claimBytes, compactBytes)` where `claimBytes` are raw `Ix.Claim.ser` bytes,
checks `blake3KeyDigest32 vkBytes == pinnedBalancedVkDigest`, computes the canonical 1-hop outer
claims `ep1OuterClaims32 claimBytes` from the compiled-in `ixvm-c` / `aggregation-c` pins, and
runs `verifyCompactBalanced32Strict`. -/
def verifyEp1ClaimBalancedPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedBalancedVkDigest then false
    else verifyCompactBalanced32Strict vkBytes (ep1OuterClaims32 claimBytes) compactBytes

/-- **Claim- and key-pinning compiled Endpoint 1 transparent `"compact"` (`ULTRA_COMPACT_400KB_ZK`,
CLI default) strict outer verifier**: decodes `(vkBytes, claimBytes, compactBytes)` where
`claimBytes` are raw `Ix.Claim.ser` bytes, checks `blake3KeyDigest32 vkBytes == pinnedCompactVkDigest`,
computes `ep1OuterClaims32 claimBytes` inside the verified function, and runs
`verifyCompactCompact32Strict`. -/
def verifyEp1ClaimCompactPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedCompactVkDigest then false
    else verifyCompactCompact32Strict vkBytes (ep1OuterClaims32 claimBytes) compactBytes

/-- Reference specification for `verifyEp1ClaimBalancedPinned` (callable directly from `ix verify`). -/
def verifyEp1ClaimBalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedBalancedVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "balanced"
        vkBytes (ep1OuterClaims claimBytes) compactBytes

/-- Reference specification for `verifyEp1ClaimCompactPinned` (callable directly from `ix verify`). -/
def verifyEp1ClaimCompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedCompactVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "compact"
        vkBytes (ep1OuterClaims claimBytes) compactBytes

/-! ## Section 2: Exact Semantic Equality & Negative Controls -/

/-- **Exact semantic equality (`balanced`, claim- and key-pinned, strict)**:
`verifyEp1ClaimBalancedPinned` accepts `bs` iff `bs` decodes to `(vkBytes, claimBytes, compactBytes)`
with `Blake3.hash vkBytes = pinnedBalancedVkDigest` AND
`outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true`. -/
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

/-- **Exact semantic equality (`compact`, claim- and key-pinned, strict)**:
`verifyEp1ClaimCompactPinned` accepts `bs` iff `bs` decodes to `(vkBytes, claimBytes, compactBytes)`
with `Blake3.hash vkBytes = pinnedCompactVkDigest` AND
`outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true`. -/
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

/-- Negative control (`balanced`): malformed frame is unconditionally rejected. -/
theorem verifyEp1ClaimBalancedPinned_rejects_malformed {bs : ByteArray}
    (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimBalancedPinned bs = false := by
  unfold verifyEp1ClaimBalancedPinned
  rw [hdec]

/-- Negative control (`compact`): malformed frame is unconditionally rejected. -/
theorem verifyEp1ClaimCompactPinned_rejects_malformed {bs : ByteArray}
    (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimCompactPinned bs = false := by
  unfold verifyEp1ClaimCompactPinned
  rw [hdec]

/-- Negative control (`balanced`): any frame whose `vkBytes` has a BLAKE3 digest other than
`pinnedBalancedVkDigest` is unconditionally rejected. -/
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

/-- Negative control (`compact`): any frame whose `vkBytes` has a BLAKE3 digest other than
`pinnedCompactVkDigest` is unconditionally rejected. -/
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

/-- Negative control (`balanced`): if `outerAcceptsStrict` rejects the computed outer claims for
`claimBytes`, then `verifyEp1ClaimBalancedPinned` rejects the frame. -/
theorem verifyEp1ClaimBalancedPinned_rejects_unaccepted_claim
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hrej : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "balanced"
      vkBytes (ep1OuterClaims claimBytes) compactBytes = false) :
    verifyEp1ClaimBalancedPinned bs = false := by
  rw [verifyEp1ClaimBalancedPinned_eq]
  unfold verifyEp1ClaimBalancedPinnedSpec
  rw [hdec]
  dsimp only
  rw [hrej, Bool.and_false]

/-- Negative control (`compact`): if `outerAcceptsStrict` rejects the computed outer claims for
`claimBytes`, then `verifyEp1ClaimCompactPinned` rejects the frame. -/
theorem verifyEp1ClaimCompactPinned_rejects_unaccepted_claim
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hrej : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "compact"
      vkBytes (ep1OuterClaims claimBytes) compactBytes = false) :
    verifyEp1ClaimCompactPinned bs = false := by
  rw [verifyEp1ClaimCompactPinned_eq]
  unfold verifyEp1ClaimCompactPinnedSpec
  rw [hdec]
  dsimp only
  rw [hrej, Bool.and_false]

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_rejects_wrong_vk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_rejects_wrong_vk

end Ix.Cert.MultiStark.OuterCompiled

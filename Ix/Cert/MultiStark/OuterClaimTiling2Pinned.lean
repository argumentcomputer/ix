import Ix.Cert.MultiStark.OuterTiling2CompiledPinned
import Ix.Cert.MultiStark.Ep1Claim

/-! # Claim- and Key-Pinning 4-Hop `lean-tiling2-v1` EP1 Verifiers (`Ix.Cert.MultiStark.OuterClaimTiling2Pinned`)

The 4-hop counterpart of `Ix.Cert.MultiStark.OuterClaimPinned`: self-contained, Mathlib-free,
IxCC-compilable claim- and key-pinning strict verifiers for the shipped 4-hop `lean-tiling2-v1`
transparent presets (`compact-lb5`, `balanced-lb5`), plus reference specifications for the hiding
(`--stark-zk`) presets.

Every entry point takes `vkBytes ‖ claimBytes ‖ compactBytes` (where `claimBytes` are the exact
`Ix.Claim.ser` bytes):
1. Decodes `decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes)`.
2. Checks `blake3KeyDigest32 vkBytes == pinnedTiling2{Compact,Balanced}VkDigest`.
3. Computes `Ep1Claim.ep1Tiling2OuterClaims32 claimBytes` **inside the verified Lean function**,
   chaining `(pinnedAggrCVkDigest, blake3 (ep1Statement claimBytes))` through the three compiled-in
   hop pins (`836727cf... -> dc10d7b3... -> 7e092b27...`) to the terminal width-20 claim row.
4. Runs `verifyCompact{Compact,Balanced}Lb532Strict` (`rejectInactivePreprocessed := true`).

`OuterTiling2CompiledPinned.lean` is kept untouched so existing Route D pins do not move. Full
Route D 124-bit soundness capstones live in `Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.Ep1Claim

export Ix.Cert.MultiStark.Ep1Claim
  (ep1Tiling2Hop1VkDigest ep1Tiling2Hop2VkDigest ep1Tiling2Hop3VkDigest
   ep1Tiling2Chunk0Channel ep1Tiling2Chunk1Channel ep1Tiling2IntermediateSpec
   ep1Tiling2HopPins ep1Tiling2TerminalSpec ep1Tiling2OuterClaims?
   ep1Tiling2OuterClaims ep1Tiling2OuterClaims32 ep1Tiling2OuterClaims_spec)

/-! ## Section 1: Transparent Claim-Pinning 4-Hop Entry Points (IxCC-Compilable) -/

/-- **Claim- and key-pinning compiled Endpoint 1 transparent `"compact-lb5"` verifier for 4-hop
`lean-tiling2-v1` frames**: decodes `(vkBytes, claimBytes, compactBytes)`, checks
`blake3KeyDigest32 vkBytes == pinnedTiling2CompactVkDigest`, computes
`ep1Tiling2OuterClaims32 claimBytes` from the compiled-in `ixvm-c`, `aggregation-c`, and 3 hop
pins, and runs `verifyCompactCompactLb532Strict`. -/
def verifyEp1ClaimTiling2CompactPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2CompactVkDigest then false
    else verifyCompactCompactLb532Strict vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- **Claim- and key-pinning compiled Endpoint 1 transparent `"balanced-lb5"` verifier for 4-hop
`lean-tiling2-v1` frames**. -/
def verifyEp1ClaimTiling2BalancedPinned (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    if !digestBeq (blake3KeyDigest32 vkBytes) pinnedTiling2BalancedVkDigest then false
    else verifyCompactBalancedLb532Strict vkBytes (ep1Tiling2OuterClaims32 claimBytes) compactBytes

/-- Reference specification for `verifyEp1ClaimTiling2CompactPinned` (callable from `ix verify`). -/
def verifyEp1ClaimTiling2CompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "compact-lb5"
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes

/-- Reference specification for `verifyEp1ClaimTiling2BalancedPinned` (callable from `ix verify`). -/
def verifyEp1ClaimTiling2BalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "balanced-lb5"
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes

/-! ## Section 2: Hiding Claim-Pinning 4-Hop Verifiers (Reference Specifications Only) -/

/-- Reference specification for hiding (`--stark-zk`) 4-hop `"compact-lb5"` claim-pinning
verification (no compiled IxCC twin exists yet; soundness only, no hiding claim). -/
def verifyEp1ClaimTiling2ZkCompactPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2ZkCompactVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true "compact-lb5"
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes

/-- Reference specification for hiding (`--stark-zk`) 4-hop `"balanced-lb5"` claim-pinning
verification. -/
def verifyEp1ClaimTiling2ZkBalancedPinnedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimBytes, compactBytes) =>
    (Blake3.hash vkBytes == pinnedTiling2ZkBalancedVkDigest) &&
      Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict true "balanced-lb5"
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes

/-! ## Section 3: Exact Semantic Equality & Negative Controls -/

/-- **Exact semantic equality (`compact-lb5`, 4-hop claim- and key-pinned, strict)**. -/
theorem verifyEp1ClaimTiling2CompactPinned_eq :
    ∀ bs : ByteArray,
      verifyEp1ClaimTiling2CompactPinned bs = verifyEp1ClaimTiling2CompactPinnedSpec bs := by
  intro bs
  unfold verifyEp1ClaimTiling2CompactPinned verifyEp1ClaimTiling2CompactPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, ep1Tiling2OuterClaims32_eq,
      verifyCompactCompactLb532Strict_eq]
    cases (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) <;> rfl

/-- **Exact semantic equality (`balanced-lb5`, 4-hop claim- and key-pinned, strict)**. -/
theorem verifyEp1ClaimTiling2BalancedPinned_eq :
    ∀ bs : ByteArray,
      verifyEp1ClaimTiling2BalancedPinned bs = verifyEp1ClaimTiling2BalancedPinnedSpec bs := by
  intro bs
  unfold verifyEp1ClaimTiling2BalancedPinned verifyEp1ClaimTiling2BalancedPinnedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimBytes, compactBytes⟩
    dsimp only
    rw [digestBeq_eq, blake3KeyDigest32_eq, ep1Tiling2OuterClaims32_eq,
      verifyCompactBalancedLb532Strict_eq]
    cases (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) <;> rfl

/-- Negative control (`compact-lb5`, 4-hop): malformed frame is unconditionally rejected. -/
theorem verifyEp1ClaimTiling2CompactPinned_rejects_malformed {bs : ByteArray}
    (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimTiling2CompactPinned bs = false := by
  unfold verifyEp1ClaimTiling2CompactPinned
  rw [hdec]

/-- Negative control (`balanced-lb5`, 4-hop): malformed frame is unconditionally rejected. -/
theorem verifyEp1ClaimTiling2BalancedPinned_rejects_malformed {bs : ByteArray}
    (hdec : decodeEp1Frame bs = none) :
    verifyEp1ClaimTiling2BalancedPinned bs = false := by
  unfold verifyEp1ClaimTiling2BalancedPinned
  rw [hdec]

/-- Negative control (`compact-lb5`, 4-hop): wrong outer VK is rejected. -/
theorem verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedTiling2CompactVkDigest) :
    verifyEp1ClaimTiling2CompactPinned bs = false := by
  rw [verifyEp1ClaimTiling2CompactPinned_eq]
  unfold verifyEp1ClaimTiling2CompactPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedTiling2CompactVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Negative control (`balanced-lb5`, 4-hop): wrong outer VK is rejected. -/
theorem verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hne : Blake3.hash vkBytes ≠ pinnedTiling2BalancedVkDigest) :
    verifyEp1ClaimTiling2BalancedPinned bs = false := by
  rw [verifyEp1ClaimTiling2BalancedPinned_eq]
  unfold verifyEp1ClaimTiling2BalancedPinnedSpec
  rw [hdec]
  have hbeq : (Blake3.hash vkBytes == pinnedTiling2BalancedVkDigest) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Negative control (`compact-lb5`, 4-hop): unaccepted claim bytes are rejected. -/
theorem verifyEp1ClaimTiling2CompactPinned_rejects_unaccepted_claim
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hrej : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "compact-lb5"
      vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = false) :
    verifyEp1ClaimTiling2CompactPinned bs = false := by
  rw [verifyEp1ClaimTiling2CompactPinned_eq]
  unfold verifyEp1ClaimTiling2CompactPinnedSpec
  rw [hdec]
  dsimp only
  rw [hrej, Bool.and_false]

/-- Negative control (`balanced-lb5`, 4-hop): unaccepted claim bytes are rejected. -/
theorem verifyEp1ClaimTiling2BalancedPinned_rejects_unaccepted_claim
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hrej : Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict false "balanced-lb5"
      vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = false) :
    verifyEp1ClaimTiling2BalancedPinned bs = false := by
  rw [verifyEp1ClaimTiling2BalancedPinned_eq]
  unfold verifyEp1ClaimTiling2BalancedPinnedSpec
  rw [hdec]
  dsimp only
  rw [hrej, Bool.and_false]

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_eq

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_rejects_wrong_vk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_rejects_wrong_vk

end Ix.Cert.MultiStark.OuterCompiled

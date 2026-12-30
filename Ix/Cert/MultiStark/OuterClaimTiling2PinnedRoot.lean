import Ix.Cert.MultiStark.OuterClaimTiling2PinnedSound
import Ix.Cert.MultiStark.OuterTiling2CompiledPinnedRoot

/-! # Committed-Key Soundness of Claim-Pinning 4-Hop EP1 Verifiers (`Ix.Cert.MultiStark.OuterClaimTiling2PinnedRoot`)

The claim-binding counterpart of `Ix.Cert.MultiStark.OuterTiling2CompiledPinnedRoot`: restates
`verifyEp1ClaimTiling2{Compact,Balanced}Pinned_sound_bits_124_ep1` (and the hiding reference specs)
with every key hypothesis on the committed key file `key₀`, exposing the BLAKE3 collision disjunct
explicitly. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.ZkKeyChecksSound
  VerifyBytesZkSingleImported VerifyBytesZkSingleKeyed VerifyBytesZkKeyed CompactZkTransfer
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim

/-- **`verifyEp1ClaimTiling2CompactPinned`, with every key hypothesis on the committed key `key₀`**. -/
theorem verifyEp1ClaimTiling2CompactPinned_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hk : outerKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hframe, -, hdig, hcl, -, hsound⟩ :=
    verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimBytes, compactBytes, hframe, hcl,
    terminalOuterSoundBits124_of_committedKey hsound (hdig.trans hpin.symm) hk hdec hsys hT hRoot⟩

/-- **`verifyEp1ClaimTiling2BalancedPinned`, with every key hypothesis on the committed key `key₀`**. -/
theorem verifyEp1ClaimTiling2BalancedPinned_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hk : outerKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hframe, -, hdig, hcl, -, hsound⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimBytes, compactBytes, hframe, hcl,
    terminalOuterSoundBits124_of_committedKey hsound (hdig.trans hpin.symm) hk hdec hsys hT hRoot⟩

/-- **`verifyEp1ClaimTiling2ZkCompactPinnedSpec`, with every key hypothesis on the committed key `key₀`**. -/
theorem verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkCompactPinnedSpec bs = true)
    {key₀ : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2ZkCompactVkDigest)
    (hk : outerZkKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeZkKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict true "compact-lb5" = some P ∧
          P.verifyCompactZkBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hframe, -, hdig, hcl, -, hsound⟩ :=
    verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1 bs h
  exact ⟨vkBytes, claimBytes, compactBytes, hframe, hcl,
    terminalOuterZkSoundBits123_7_of_committedKey hsound (hdig.trans hpin.symm) hk hdec hsys hT hRoot⟩

/-- **`verifyEp1ClaimTiling2ZkBalancedPinnedSpec`, with every key hypothesis on the committed key `key₀`**. -/
theorem verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1ClaimTiling2ZkBalancedPinnedSpec bs = true)
    {key₀ : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2ZkBalancedVkDigest)
    (hk : outerZkKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeZkKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict true "balanced-lb5" = some P ∧
          P.verifyCompactZkBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hframe, -, hdig, hcl, -, hsound⟩ :=
    verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1 bs h
  exact ⟨vkBytes, claimBytes, compactBytes, hframe, hcl,
    terminalOuterZkSoundBits123_7_of_committedKey hsound (hdig.trans hpin.symm) hk hdec hsys hT hRoot⟩

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_sound_of_committedKey

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_sound_of_committedKey

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkCompactPinnedSpec_sound_of_committedKey

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2ZkBalancedPinnedSpec_sound_of_committedKey

end Ix.Cert.MultiStark.OuterCompiled

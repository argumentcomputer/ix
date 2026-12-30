import Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound

/-! # The 4-hop key-pinning verifiers with every key hypothesis on the committed key (`Ix.Cert.MultiStark.OuterTiling2CompiledPinnedRoot`)

The theorems of `Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound` state CertiFRI's bound for the
terminal outer circuit of an accepted frame under hypotheses on the **frame's** key bytes: the
pinned-VK key check and the fixed-root hypothesis. Runs evaluate Booleans on the **committed** key
file. This module restates the theorems with every key hypothesis on the committed bytes `key₀`,
in the shapes in which the runs and the root lane deliver them:

1. `hpin : Blake3.hash key₀ = pin`, evaluated by `ep1-tiling2-pinned-keys`;
2. `hk : outerKeyCheckPinnedVk profile key₀ = true` (hiding: `outerZkKeyCheckPinnedVk`), evaluated
   by the same run. (`Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk_false_eq`: it is the
   Boolean `outerTiling2KeyCheckPinnedVk false true` of the multi-hop packages.)
3. `hdec`, `hsys`: the key decodes to `k` and describes the system `sys`, evaluated;
4. the fixed-root hypothesis, `hT : KeyChecks.fixedTraceOk sys T = true` and
   `hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]` (hiding: `fixedTraceOkZk`,
   `k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]`). For transparent keys these are
   the conclusions of `tiling2FixedRootB_fixedTraceOk` and `tiling2FixedRootB_root`
   (`Ix.Cert.ProgramBridge.OuterTiling2FixedRoot`) at `commit := k.preprocessedCommit` and
   `T := tiling2FixedTraceOfSpecs specs`. `Ix.Cert.ProgramBridge.OuterTiling2PinnedRootRun` composes
   the two modules, so that one evaluation of that Boolean on a pinned key supplies both. Neither
   is imported here.

## What follows (`verifyEp1Tiling2*_sound_of_committedKey`)
For a frame the pinned verifier accepts: either the frame's key bytes are `key₀` and CertiFRI's
bound holds for `key₀`, `sys`, `T`, or the frame's key bytes differ from `key₀` and have the same
BLAKE3 digest. The second case is a BLAKE3 collision with the committed key. That there is none is
an assumption (collision resistance of the concrete hash); it is a disjunct of the conclusion
rather than a silent identification. The 1-hop pinned theorems rest on the same reading of "hashes
to the pin" as "is the pinned key".

## What this module does not do
It evaluates nothing, and it does not prove the fixed-root hypothesis: `hT` and `hRoot` are
hypotheses here (item 4 says where the transparent ones come from; the hiding keys have no root
Boolean). It says nothing new about the meaning of the terminal circuit, the hops below it, the
claims, the envelope header or hiding (see `OuterTiling2CompiledPinnedSound`).

Axioms: `[propext, Classical.choice, Quot.sound]`, fenced at the end of the file. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

/-! ## Section 1: Transparent keys -/

section Transparent

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Ix.Cert.MultiStark.OuterCompact

/-- **From checks on the committed key to the key of an accepted frame (transparent).** The key
hypotheses of `TerminalOuterSoundBits124` are given for the committed key bytes `key₀`; the frame
carries key bytes `vkBytes` with the same BLAKE3 digest. Either they are `key₀`, and CertiFRI's
124-bit bound holds for `key₀`, or they are a BLAKE3 collision with `key₀`. -/
theorem terminalOuterSoundBits124_of_committedKey {profile : String}
    {vkBytes claimsBytes compactBytes key₀ : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsound : TerminalOuterSoundBits124 profile vkBytes claimsBytes compactBytes)
    (hhash : Blake3.hash vkBytes = Blake3.hash key₀)
    (hk : outerKeyCheckPinnedVk profile key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    (vkBytes = key₀ ∧ ∃ P, outerProfileStrict false profile = some P ∧
        P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
        OuterSoundImportedBits124 P key₀ k sys T) ∨
      (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀) := by
  by_cases heq : vkBytes = key₀
  · subst heq
    exact Or.inl ⟨rfl, hsound.1 hk k sys T hdec hsys hT hRoot⟩
  · exact Or.inr ⟨heq, hhash⟩

/-- **`verifyEp1Tiling2CompactPinned`, with every key hypothesis on the committed key.** If the
verifier accepts `bs`, and the committed key bytes `key₀` hash to the pin (`hpin`), pass the
pinned-VK key check (`hk`), decode to `k` and `sys` (`hdec`, `hsys`), and satisfy the fixed-root
hypothesis for traces `T` (`hT`, `hRoot`), then `bs` decodes to a frame whose key bytes are `key₀`,
with CertiFRI's 124-bit bound for the terminal outer circuit, or whose key bytes are a BLAKE3
collision with `key₀`.

`hpin`, `hk`, `hdec`, `hsys` are evaluations on the committed file
(`Scripts/CheckEp1Tiling2PinnedKeys.lean`). `hT` and `hRoot` are hypotheses here; the root Boolean
of `Ix.Cert.ProgramBridge.OuterTiling2FixedRoot` concludes them (module docstring, item 4). Not
covered: the meaning of the terminal circuit, hops 1 to 3, the claims, the envelope header. -/
theorem verifyEp1Tiling2CompactPinned_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1Tiling2CompactPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hk : outerKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2CompactPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    terminalOuterSoundBits124_of_committedKey hsound (hdig.trans hpin.symm) hk hdec hsys hT hRoot⟩

/-- **`verifyEp1Tiling2BalancedPinned`, with every key hypothesis on the committed key.** As
`verifyEp1Tiling2CompactPinned_sound_of_committedKey`, at `"balanced-lb5"`. -/
theorem verifyEp1Tiling2BalancedPinned_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1Tiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hk : outerKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    terminalOuterSoundBits124_of_committedKey hsound (hdig.trans hpin.symm) hk hdec hsys hT hRoot⟩

end Transparent

/-! ## Section 2: Hiding keys (reference verifiers) -/

section Hiding

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.ZkKeyChecksSound VerifyBytesZkSingleImported
  VerifyBytesZkSingleKeyed VerifyBytesZkKeyed CompactZkTransfer
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open Ix.Cert.MultiStark.OuterCompact

/-- **From checks on the committed key to the key of an accepted frame (hiding).** The counterpart
of `terminalOuterSoundBits124_of_committedKey` for `TerminalOuterZkSoundBits123_7`, with the salted
root `KeygenZk.fixedRootZk`. -/
theorem terminalOuterZkSoundBits123_7_of_committedKey {profile : String}
    {vkBytes claimsBytes compactBytes key₀ : ByteArray}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsound : TerminalOuterZkSoundBits123_7 profile vkBytes claimsBytes compactBytes)
    (hhash : Blake3.hash vkBytes = Blake3.hash key₀)
    (hk : outerZkKeyCheckPinnedVk profile key₀ = true)
    (hdec : decodeZkKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    (vkBytes = key₀ ∧ ∃ P, outerProfileStrict true profile = some P ∧
        P.verifyCompactZkBytes key₀ claimsBytes compactBytes = true ∧
        OuterZkSoundImportedBits (123.7 : ℝ) P key₀ k sys T) ∨
      (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀) := by
  by_cases heq : vkBytes = key₀
  · subst heq
    exact Or.inl ⟨rfl, hsound.1 hk k sys T hdec hsys hT hRoot⟩
  · exact Or.inr ⟨heq, hhash⟩

/-- **`verifyEp1Tiling2ZkCompactPinnedSpec` (reference hiding verifier), with every key hypothesis
on the committed key.** The hiding counterpart of
`verifyEp1Tiling2CompactPinned_sound_of_committedKey`, at CertiFRI's `2^-123.7` bound. A soundness
statement only: no hiding property. -/
theorem verifyEp1Tiling2ZkCompactPinnedSpec_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1Tiling2ZkCompactPinnedSpec bs = true)
    {key₀ : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2ZkCompactVkDigest)
    (hk : outerZkKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeZkKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict true "compact-lb5" = some P ∧
          P.verifyCompactZkBytes key₀ claimsBytes compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    terminalOuterZkSoundBits123_7_of_committedKey hsound (hdig.trans hpin.symm) hk hdec hsys hT
      hRoot⟩

/-- **`verifyEp1Tiling2ZkBalancedPinnedSpec` (reference hiding verifier), with every key hypothesis
on the committed key.** As `verifyEp1Tiling2ZkCompactPinnedSpec_sound_of_committedKey`, at
`"balanced-lb5"`. -/
theorem verifyEp1Tiling2ZkBalancedPinnedSpec_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1Tiling2ZkBalancedPinnedSpec bs = true)
    {key₀ : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2ZkBalancedVkDigest)
    (hk : outerZkKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeZkKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict true "balanced-lb5" = some P ∧
          P.verifyCompactZkBytes key₀ claimsBytes compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    terminalOuterZkSoundBits123_7_of_committedKey hsound (hdig.trans hpin.symm) hk hdec hsys hT
      hRoot⟩

end Hiding

/-! ## Axiom fences -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.terminalOuterSoundBits124_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalOuterSoundBits124_of_committedKey

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.terminalOuterZkSoundBits123_7_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalOuterZkSoundBits123_7_of_committedKey

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_sound_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_sound_of_committedKey

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_sound_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_sound_of_committedKey

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2ZkCompactPinnedSpec_sound_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2ZkCompactPinnedSpec_sound_of_committedKey

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2ZkBalancedPinnedSpec_sound_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2ZkBalancedPinnedSpec_sound_of_committedKey

end Ix.Cert.MultiStark.OuterCompiled

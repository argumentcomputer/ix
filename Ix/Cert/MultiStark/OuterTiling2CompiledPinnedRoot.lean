import Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound

/-! # Discharging the fixed-root hypothesis of the 4-hop key-pinning verifiers by one run (`Ix.Cert.MultiStark.OuterTiling2CompiledPinnedRoot`)

The theorems of `Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound` give CertiFRI's bound for the
terminal outer circuit of an accepted frame under the pinned-VK key check and the **fixed-root
hypothesis**: fixed traces `T` of the key's system with `KeyChecks.fixedTraceOk sys T = true` and
`k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`. `FixedKeygen.fixedRoot` cannot be
evaluated as written on a terminal `lean-tiling2-v1` key (hundreds of gigabytes), so the root is to
be computed by another function, proved equal to it (lane `t2fixed`: a streamed root).

This module states what such a run has to evaluate and what then follows, without naming the
function that computes the root: the root enters as a digest `root` with the equation
`root = FixedKeygen.fixedRoot sys T`.

## The Boolean a root run evaluates
`outerKeyRootCheck profile key₀ root` (hiding: `outerZkKeyRootCheck`), on the **committed** key
bytes `key₀` and the digest `root` the run computed: the pinned-VK key check of `key₀` holds and the
key commits to the single fixed-trace root `root`.

## What follows (`verifyEp1Tiling2*_sound_of_committedKey`)
For a frame the pinned verifier accepts, given
1. `Blake3.hash key₀ = pin` (evaluated by `ep1-tiling2-pinned-keys` on the committed file),
2. `outerKeyRootCheck profile key₀ root = true` (evaluated by the root run),
3. `decodeKey key₀ = some k`, `k.toSystem = some sys` (evaluated),
4. `KeyChecks.fixedTraceOk sys T = true` and `root = FixedKeygen.fixedRoot sys T` (**theorems owed
   by whoever computes `root`**: the shape of the constructed trace and the equality of the
   evaluated root function with `fixedRoot`),

either the frame's key bytes are `key₀` and CertiFRI's bound holds for `key₀`, `sys`, `T` with no
key hypothesis left, or the frame's key bytes differ from `key₀` and have the same BLAKE3 digest.
The second case is a BLAKE3 collision with the committed key; that there is none is an assumption
(collision resistance of the concrete hash), stated here as a disjunct rather than hidden. The
1-hop pinned theorems rest on the same identification of "hashes to the pin" with "is the pinned
key".

## What this module does not do
It evaluates nothing and proves no root equal to `fixedRoot`: items 4 are hypotheses here, open in
lane `t2fixed` when this was written. It says nothing new about the meaning of the terminal
circuit, the hops below it, the claims, the envelope header or hiding (see
`OuterTiling2CompiledPinnedSound`).

Axioms: `[propext, Classical.choice, Quot.sound]`, fenced at the end of the file. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

/-! ## Section 1: Transparent keys -/

section Transparent

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness CertiFri.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Ix.Cert.MultiStark.OuterCompact

/-- **The Boolean a root run evaluates on a transparent terminal key.** The pinned-VK key check of
the key bytes holds, and the key commits to the single fixed-trace root `root`. `root` is whatever
digest the run computed for the fixed traces; that it is `FixedKeygen.fixedRoot sys T` is a
theorem about the function that computed it, not part of this Boolean. -/
def outerKeyRootCheck (profile : String) (vkBytes : ByteArray) (root : Digest) : Bool :=
  outerKeyCheckPinnedVk profile vkBytes &&
    match decodeKey vkBytes with
    | some k => decide (k.preprocessedCommit = some #[root])
    | none => false

/-- Specification of `outerKeyRootCheck`. -/
theorem outerKeyRootCheck_spec {profile : String} {vkBytes : ByteArray} {root : Digest} {k : Key}
    (h : outerKeyRootCheck profile vkBytes root = true) (hdec : decodeKey vkBytes = some k) :
    outerKeyCheckPinnedVk profile vkBytes = true ∧ k.preprocessedCommit = some #[root] := by
  unfold outerKeyRootCheck at h
  simp only [hdec, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **The fixed-root hypothesis from the root check.** For key bytes that pass
`outerKeyRootCheck` with a digest `root` equal to `FixedKeygen.fixedRoot sys T`, the terminal
statement `TerminalOuterSoundBits124` gives CertiFRI's 124-bit bound with no key hypothesis left
but the shape of `T`. -/
theorem terminalOuterSoundBits124_of_rootCheck {profile : String}
    {vkBytes claimsBytes compactBytes : ByteArray} {root : Digest}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsound : TerminalOuterSoundBits124 profile vkBytes claimsBytes compactBytes)
    (hchk : outerKeyRootCheck profile vkBytes root = true)
    (hdec : decodeKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hroot : root = FixedKeygen.fixedRoot sys T) :
    ∃ P, outerProfileStrict false profile = some P ∧
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      OuterSoundImportedBits124 P vkBytes k sys T := by
  obtain ⟨hk, hcommit⟩ := outerKeyRootCheck_spec hchk hdec
  exact hsound.1 hk k sys T hdec hsys hT (by rw [hcommit, hroot])

/-- **From a run on the committed key to the key of an accepted frame.** The root check is
evaluated on the committed key bytes `key₀`; an accepted frame carries key bytes `vkBytes` with the
same BLAKE3 digest. Either they are `key₀`, and the bound holds for `key₀`, or they are a BLAKE3
collision with `key₀`. -/
theorem terminalOuterSoundBits124_of_committedKey {profile : String}
    {vkBytes claimsBytes compactBytes key₀ : ByteArray} {root : Digest}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsound : TerminalOuterSoundBits124 profile vkBytes claimsBytes compactBytes)
    (hhash : Blake3.hash vkBytes = Blake3.hash key₀)
    (hchk : outerKeyRootCheck profile key₀ root = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hroot : root = FixedKeygen.fixedRoot sys T) :
    (vkBytes = key₀ ∧ ∃ P, outerProfileStrict false profile = some P ∧
        P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
        OuterSoundImportedBits124 P key₀ k sys T) ∨
      (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀) := by
  by_cases heq : vkBytes = key₀
  · subst heq
    exact Or.inl ⟨rfl, terminalOuterSoundBits124_of_rootCheck hsound hchk hdec hsys hT hroot⟩
  · exact Or.inr ⟨heq, hhash⟩

end Transparent

/-! ## Section 2: Hiding keys -/

section Hiding

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.P3.ZkKeyChecksSound VerifyBytesZkSingleImported
  VerifyBytesZkSingleKeyed VerifyBytesZkKeyed CompactZkTransfer
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid CertiFri.P3.Wire GoldilocksExt3
open Ix.Cert.MultiStark.OuterCompact

/-- **The Boolean a root run evaluates on a hiding terminal key.** The pinned-VK key check of the
key bytes holds, and the key commits to the single salted fixed-trace root `root`. -/
def outerZkKeyRootCheck (profile : String) (vkBytes : ByteArray) (root : Digest) : Bool :=
  outerZkKeyCheckPinnedVk profile vkBytes &&
    match decodeZkKey vkBytes with
    | some k => decide (k.key.preprocessedCommit = some #[root])
    | none => false

/-- Specification of `outerZkKeyRootCheck`. -/
theorem outerZkKeyRootCheck_spec {profile : String} {vkBytes : ByteArray} {root : Digest}
    {k : ZkKey} (h : outerZkKeyRootCheck profile vkBytes root = true)
    (hdec : decodeZkKey vkBytes = some k) :
    outerZkKeyCheckPinnedVk profile vkBytes = true ∧ k.key.preprocessedCommit = some #[root] := by
  unfold outerZkKeyRootCheck at h
  simp only [hdec, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **The fixed-root hypothesis from the root check, hiding keys.** The counterpart of
`terminalOuterSoundBits124_of_rootCheck` for `TerminalOuterZkSoundBits123_7`, with `root` equal to
the salted root `KeygenZk.fixedRootZk sys T`. -/
theorem terminalOuterZkSoundBits123_7_of_rootCheck {profile : String}
    {vkBytes claimsBytes compactBytes : ByteArray} {root : Digest}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsound : TerminalOuterZkSoundBits123_7 profile vkBytes claimsBytes compactBytes)
    (hchk : outerZkKeyRootCheck profile vkBytes root = true)
    (hdec : decodeZkKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hroot : root = KeygenZk.fixedRootZk sys T) :
    ∃ P, outerProfileStrict true profile = some P ∧
      P.verifyCompactZkBytes vkBytes claimsBytes compactBytes = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P vkBytes k sys T := by
  obtain ⟨hk, hcommit⟩ := outerZkKeyRootCheck_spec hchk hdec
  exact hsound.1 hk k sys T hdec hsys hT (by rw [hcommit, hroot])

/-- **From a run on the committed hiding key to the key of an accepted frame.** As
`terminalOuterSoundBits124_of_committedKey`. -/
theorem terminalOuterZkSoundBits123_7_of_committedKey {profile : String}
    {vkBytes claimsBytes compactBytes key₀ : ByteArray} {root : Digest}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsound : TerminalOuterZkSoundBits123_7 profile vkBytes claimsBytes compactBytes)
    (hhash : Blake3.hash vkBytes = Blake3.hash key₀)
    (hchk : outerZkKeyRootCheck profile key₀ root = true)
    (hdec : decodeZkKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hroot : root = KeygenZk.fixedRootZk sys T) :
    (vkBytes = key₀ ∧ ∃ P, outerProfileStrict true profile = some P ∧
        P.verifyCompactZkBytes key₀ claimsBytes compactBytes = true ∧
        OuterZkSoundImportedBits (123.7 : ℝ) P key₀ k sys T) ∨
      (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀) := by
  by_cases heq : vkBytes = key₀
  · subst heq
    exact Or.inl ⟨rfl, terminalOuterZkSoundBits123_7_of_rootCheck hsound hchk hdec hsys hT hroot⟩
  · exact Or.inr ⟨heq, hhash⟩

end Hiding

/-! ## Section 3: The four pinned verifiers -/

section PinnedTransparent

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness CertiFri.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Ix.Cert.MultiStark.OuterCompact

/-- **`verifyEp1Tiling2CompactPinned`, with the key hypotheses discharged by runs on the committed
key.** If the verifier accepts `bs`, the committed key bytes `key₀` hash to the pin (`hpin`), pass
the root check with a digest `root` (`hchk`), decode to `k` and `sys` (`hdec`, `hsys`), and `root`
is the fixed-trace root of traces `T` of the right shape (`hT`, `hroot`), then `bs` decodes to a
frame whose key bytes are `key₀`, with CertiFRI's 124-bit bound for the terminal outer circuit, or
whose key bytes are a BLAKE3 collision with `key₀`.

`hpin`, `hchk`, `hdec`, `hsys` are evaluations on the committed file. `hT` and `hroot` are theorems
about the trace and the function that computed `root`, owed by the root run's lane. Not covered:
the meaning of the terminal circuit, hops 1 to 3, the claims, the envelope header. -/
theorem verifyEp1Tiling2CompactPinned_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1Tiling2CompactPinned bs = true)
    {key₀ : ByteArray} {root : Digest}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hchk : outerKeyRootCheck "compact" key₀ root = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hroot : root = FixedKeygen.fixedRoot sys T) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "compact" = some P ∧
          P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2CompactPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    terminalOuterSoundBits124_of_committedKey hsound (hdig.trans hpin.symm) hchk hdec hsys hT
      hroot⟩

/-- **`verifyEp1Tiling2BalancedPinned`, with the key hypotheses discharged by runs on the committed
key.** As `verifyEp1Tiling2CompactPinned_sound_of_committedKey`, at `"balanced"`. -/
theorem verifyEp1Tiling2BalancedPinned_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1Tiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {root : Digest}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hchk : outerKeyRootCheck "balanced" key₀ root = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hroot : root = FixedKeygen.fixedRoot sys T) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "balanced" = some P ∧
          P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    terminalOuterSoundBits124_of_committedKey hsound (hdig.trans hpin.symm) hchk hdec hsys hT
      hroot⟩

end PinnedTransparent

section PinnedHiding

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.P3.ZkKeyChecksSound VerifyBytesZkSingleImported
  VerifyBytesZkSingleKeyed VerifyBytesZkKeyed CompactZkTransfer
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid CertiFri.P3.Wire GoldilocksExt3
open Ix.Cert.MultiStark.OuterCompact

/-- **`verifyEp1Tiling2ZkCompactPinnedSpec` (reference hiding verifier), with the key hypotheses
discharged by runs on the committed key.** The hiding counterpart, at CertiFRI's `2^-123.7` bound;
`root` is the salted root `KeygenZk.fixedRootZk sys T`. A soundness statement only. -/
theorem verifyEp1Tiling2ZkCompactPinnedSpec_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1Tiling2ZkCompactPinnedSpec bs = true)
    {key₀ : ByteArray} {root : Digest}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2ZkCompactVkDigest)
    (hchk : outerZkKeyRootCheck "compact" key₀ root = true)
    (hdec : decodeZkKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hroot : root = KeygenZk.fixedRootZk sys T) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict true "compact" = some P ∧
          P.verifyCompactZkBytes key₀ claimsBytes compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    terminalOuterZkSoundBits123_7_of_committedKey hsound (hdig.trans hpin.symm) hchk hdec hsys hT
      hroot⟩

/-- **`verifyEp1Tiling2ZkBalancedPinnedSpec` (reference hiding verifier), with the key hypotheses
discharged by runs on the committed key.** As
`verifyEp1Tiling2ZkCompactPinnedSpec_sound_of_committedKey`, at `"balanced"`. -/
theorem verifyEp1Tiling2ZkBalancedPinnedSpec_sound_of_committedKey (bs : ByteArray)
    (h : verifyEp1Tiling2ZkBalancedPinnedSpec bs = true)
    {key₀ : ByteArray} {root : Digest}
    {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2ZkBalancedVkDigest)
    (hchk : outerZkKeyRootCheck "balanced" key₀ root = true)
    (hdec : decodeZkKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hroot : root = KeygenZk.fixedRootZk sys T) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict true "balanced" = some P ∧
          P.verifyCompactZkBytes key₀ claimsBytes compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P key₀ k sys T) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    terminalOuterZkSoundBits123_7_of_committedKey hsound (hdig.trans hpin.symm) hchk hdec hsys hT
      hroot⟩

end PinnedHiding

/-! ## Axiom fences -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.terminalOuterSoundBits124_of_rootCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalOuterSoundBits124_of_rootCheck

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.terminalOuterSoundBits124_of_committedKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalOuterSoundBits124_of_committedKey

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.terminalOuterZkSoundBits123_7_of_rootCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalOuterZkSoundBits123_7_of_rootCheck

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

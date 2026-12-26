import Ix.Cert.MultiStark.OuterTiling2CompiledPinned
import Ix.Cert.MultiStark.OuterCompiledPinnedSound
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.MultiStark.OuterZkSound
import CryptixProofs.CertiFRI.P3.WireRoundTrip
import CryptixProofs.CertiFRI.P3.WireZkRoundTrip

/-! # Soundness of the Key-Pinning EP1 Verifiers for 4-Hop `lean-tiling2-v1` Frames (`Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound`)

The 4-hop counterpart of `Ix.Cert.MultiStark.OuterCompiledPinnedSound`. For each pinned verifier
of `Ix.Cert.MultiStark.OuterTiling2CompiledPinned` there is one theorem of the shape Route D reads
(`∀ (bs : ByteArray), verifier bs = true → P`):

| verifier | theorem | bound |
|---|---|---|
| `verifyEp1Tiling2CompactPinned` | `verifyEp1Tiling2CompactPinned_sound_bits_124_ep1` | `2^-124` per unit of work |
| `verifyEp1Tiling2BalancedPinned` | `verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1` | `2^-124` |
| `verifyEp1Tiling2ZkCompactPinnedSpec` | `verifyEp1Tiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1` | `2^-123.7` |
| `verifyEp1Tiling2ZkBalancedPinnedSpec` | `verifyEp1Tiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1` | `2^-123.7` |

## What an accepted frame gives
Unconditionally: the frame decodes to `(vkBytes, claimsBytes, compactBytes)`, `vkBytes` hashes
(BLAKE3) to the pin of the committed `tools/ep1-tiling2/outer-<mode>-<profile>.vk`, and CertiFRI's
strict reference verifier accepts (`outerAcceptsStrict`).

Conditionally on the key checks (`TerminalOuterSoundBits124`, `TerminalOuterZkSoundBits123_7`):
CertiFRI's random-oracle bound for the **terminal outer circuit** of that key: an adversary with
`Q` oracle queries has an accepted proof whose claims violate
`OneShardStatementHoldsFieldPlainBase` (hiding: `OneShardStatementHoldsFieldPlainFixedBaseZk`) of
the key's system with probability at most `((NT + Q) + (NT + N) + W) / 2^124` (hiding:
`((NT + Q) + (NT + N)) / 2^123.7`).

## The key checks, and which of them a run evaluates
The bound is stated twice, under two forms of the same key hypothesis.

1. **Split form.** `outerKeyCheckPinnedVk profile vkBytes = true` (hiding:
   `outerZkKeyCheckPinnedVk`), a Boolean on the key bytes alone, and for some fixed traces `T` of
   the key's system `sys`:
   `KeyChecks.fixedTraceOk sys T = true` and
   `k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]` (hiding: `fixedTraceOkZk` and
   `KeygenZk.fixedRootZk`).
   The first is what `ix verify` evaluates on every pinned-VK proof and what
   `lake exe ep1-tiling2-pinned-keys` (`Scripts/CheckEp1Tiling2PinnedKeys.lean`) evaluates on the
   committed key bytes. **The second (the fixed-root hypothesis) is evaluated by no run today**:
   it says that the root the key commits to is the root of the fixed traces of the terminal
   circuit. The fixed traces are not committed (`FIXED.bin` of the key generation), and
   `FixedKeygen.fixedRoot` on them (the main circuit has `2^24` rows of 105 fixed columns, at
   blowup 32, `lb=5`) has not been run in Lean. It is the Rust key generation that computed the root.
2. **Single Boolean.** `outerKeyCheck false profile vkBytes fixed = true` (hiding:
   `outerZkKeyCheck profile vkBytes fixed`), for `fixed` the fixed traces in the layout of
   `stark_shrinker::fixed_trace_bytes`. This is the hypothesis of the 1-hop theorems, where
   `lake exe ep1-pinned-keys` evaluates it. It contains the fixed-root hypothesis, so for the
   terminal tiling2 keys it is evaluated by no run either; `ep1-tiling2-pinned-keys --fixed`
   evaluates it for whoever has the fixed traces and the machine.

## What these theorems do not cover
- **The fixed root** (above). Until it is evaluated, the bound is a statement about whatever
  fixed traces the pinned root commits to.
- **The meaning of the terminal circuit.** The conclusion is the STARK statement of the terminal
  system `sys` on the claims. That this system is the `FixedHop::verify_root` verifier, and what
  its acceptance says of the proof it checks, is the semantic link
  (`Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T`), not proved for any hop.
- **Hops 1 to 3.** Nothing is claimed of the proofs below the terminal one, nor of the IxVM
  statement at the bottom; composing the hops needs the links and a composition argument.
- **The claims.** `claimsBytes` is whatever the frame carries. The relying party recomputes it from
  the statement, the hop pins and the inner key (`OuterCompact.outerClaimOkTiling2Checked` against
  `tools/ep1-tiling2/outer-meta.json`) and compares.
- **The envelope.** The frame is not the `IXSTARK6\0` envelope; its header (hop count, lowering,
  `shrinker_vk_digest`, key policy) is not read by these verifiers.
- **Hiding.** The two `--stark-zk` theorems are soundness statements. No zero-knowledge property
  is proved, and they are about the reference verifier: no compiled twin exists, so no ELF.
- **`fast`.** No pinned verifier.

Axioms: `[propext, Classical.choice, Quot.sound]`, fenced at the end of the file. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

/-! ## Section 1: Transparent outer keys under the pinned-VK check -/

section Transparent

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Ix.Cert.MultiStark.OuterCompact

/-- **124-bit soundness of strict transparent outer acceptance under the pinned-VK key check.**
When `outerAcceptsStrict false profile` accepts, the key bytes pass the structural check
`outerKeyCheckPinnedVk profile` (no fixed-root recomputation), and fixed traces `T` of the key's
system have the right shape (`hT`) and the root the key commits to (`hRoot`), CertiFRI's 124-bit
bound `OuterSoundImportedBits124` holds under `outerProfileStrict false profile`.

`hk` is a Boolean on the key bytes. `hT` and `hRoot` are the fixed-root hypothesis; with `hk` they
give CertiFRI's bundled `Profile.keyChecksOneShardImported`, which `outerKeyCheck` evaluates from
the fixed-trace bytes. (`Ix.Cert.ProgramBridge.keyChecksOneShardImported_of_outerKeyCheckPinnedVk`
is the same reduction; it is repeated here so that this file does not import the tiling2 circuit.) -/
theorem outerVerify_strict_sound_pinnedVk_bits_124 {profile : String}
    {key claims proof : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (h : outerAcceptsStrict false profile key claims proof = true)
    (hk : outerKeyCheckPinnedVk profile key = true)
    (hdec : decodeKey key = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P, outerProfileStrict false profile = some P ∧
      P.verifyCompactSingleBytes key claims proof = true ∧
      OuterSoundImportedBits124 P key k sys T := by
  obtain ⟨P0, pre, k', sys', hP0, hpre, hdec', hsys', hw, hck, -, hsysOk, hgate⟩ :=
    outerKeyCheckPinnedVk_spec hk
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hchk0 : P0.keyChecksOneShardImported pre key T false true = true := by
    unfold Profile.keyChecksOneShardImported
    simp only [hdec, hsys, hw, hck, hT, hRoot, decide_true, hsysOk, hgate, Bool.and_true]
  have hchk : ({ P0 with rejectInactivePreprocessed := true } : Profile).keyChecksOneShardImported
      pre key T false true = true :=
    (keyChecksOneShardImported_rejectInactive P0 true pre key T false true).trans hchk0
  refine ⟨{ P0 with rejectInactivePreprocessed := true }, ?_, ?_, ?_⟩
  · simp [outerProfileStrict, hP0]
  · unfold outerAcceptsStrict outerProfileStrict at h
    simpa [hP0] using h
  · obtain ⟨k', sys', hd', hs', hbits⟩ :=
      outerSoundImportedBits124_of_check (outerPreset_cases hpre) hchk
    rw [hdec] at hd'; cases hd'
    rw [hsys] at hs'; cases hs'
    exact hbits

/-- **What an accepted transparent terminal proof is worth, given the key checks.** Two forms of
the same conditional statement about the key bytes `vkBytes` of an accepted frame:

1. if `outerKeyCheckPinnedVk profile vkBytes = true` (evaluated by `ix verify` and by
   `ep1-tiling2-pinned-keys` on the committed key), then for every fixed trace `T` of the key's
   system with the right shape and the root the key commits to, CertiFRI's 124-bit bound
   `OuterSoundImportedBits124` holds. The hypotheses on `T` are the fixed-root hypothesis, which no
   run evaluates today for the terminal tiling2 keys;
2. if `outerKeyCheck false profile vkBytes fixed = true` for fixed-trace bytes `fixed` (the single
   Boolean of the 1-hop theorems, which recomputes the root), then the bound holds for the traces
   `fixed` encodes.

Neither says what the terminal circuit means, nor anything of the hops below it (module
docstring). -/
def TerminalOuterSoundBits124 (profile : String) (vkBytes claimsBytes compactBytes : ByteArray) :
    Prop :=
  (outerKeyCheckPinnedVk profile vkBytes = true →
    ∀ (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks),
      decodeKey vkBytes = some k → k.toSystem = some sys →
      KeyChecks.fixedTraceOk sys T = true →
      k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] →
      ∃ P, outerProfileStrict false profile = some P ∧
        P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
        OuterSoundImportedBits124 P vkBytes k sys T) ∧
  (∀ fixed : ByteArray, outerKeyCheck false profile vkBytes fixed = true →
    ∃ P, outerProfileStrict false profile = some P ∧
      P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
          k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T) ∨
        (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
          OuterSoundNoFixedBits124 P vkBytes k sys)))

/-- Strict transparent outer acceptance gives `TerminalOuterSoundBits124`, at every profile. -/
theorem terminalOuterSoundBits124_of_accepts {profile : String}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (h : outerAcceptsStrict false profile vkBytes claimsBytes compactBytes = true) :
    TerminalOuterSoundBits124 profile vkBytes claimsBytes compactBytes :=
  ⟨fun hk _ _ _ hdec hsys hT hRoot =>
      outerVerify_strict_sound_pinnedVk_bits_124 h hk hdec hsys hT hRoot,
    fun _ hk => outerVerify_strict_sound_bits_124 h hk⟩

/-- **Parameterized fixed-root witness for a committed transparent 4-hop terminal key:**
bundles the committed key bytes `key₀` matching `pinnedVkDigest`, the pinned-VK structural check
`outerKeyCheckPinnedVk profile key₀ = true`, decoding to `(k, sys)`, and the fixed-root discharge
`KeyChecks.fixedTraceOk sys T = true` ∧ `k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`.

Constructed either:
1. directly from a single `outerKeyCheck false profile key₀ fixed = true` evaluation via
   `TerminalFixedRootWitness.of_outerKeyCheck` (`ep1-tiling2-pinned-keys --fixed`), or
2. from a fast streamed root run (`tiling2FixedRootB` + `Tiling2FastColumns`) and `--also`
   shared-root congruence transfer via `Ix.Cert.ProgramBridge.OuterTiling2PinnedRootRun`. -/
structure TerminalFixedRootWitness (profile : String) (pinnedVkDigest : Digest) where
  key₀ : ByteArray
  k : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  hpin : Blake3.hash key₀ = pinnedVkDigest
  hk : outerKeyCheckPinnedVk profile key₀ = true
  hdec : decodeKey key₀ = some k
  hsys : k.toSystem = some sys
  hT : KeyChecks.fixedTraceOk sys T = true
  hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]

/-- Construct a `TerminalFixedRootWitness` directly from the two Booleans evaluated by
`ep1-tiling2-pinned-keys --fixed` when `FIXED.bin` is supplied: `outerKeyCheckPinnedVk` (step 4)
and `outerKeyCheck false` on `fixed` (step 6). -/
def TerminalFixedRootWitness.of_outerKeyCheck {profile : String} {pinnedVkDigest : Digest}
    {key₀ fixed : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedVkDigest)
    (hkPin : outerKeyCheckPinnedVk profile key₀ = true)
    (hkFixed : outerKeyCheck false profile key₀ fixed = true)
    (hdec : decodeKey key₀ = some k)
    (hsys : k.toSystem = some sys)
    (hfixed : fixedTraceOfBytes fixed = some T)
    (hhas : k.preprocessedCommit.isSome = true) :
    TerminalFixedRootWitness profile pinnedVkDigest := by
  have hnotNone : k.preprocessedCommit.isNone = false := by
    cases hc : k.preprocessedCommit with
    | none => simp [hc] at hhas
    | some _ => rfl
  have hunpack :
      KeyChecks.fixedTraceOk sys T = true ∧
      k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] := by
    unfold outerKeyCheck at hkFixed
    cases hP0 : outerProfile false profile with
    | none => simp [hP0] at hkFixed
    | some P0 =>
      cases hpre : outerPreset profile with
      | none => simp [hP0, hpre] at hkFixed
      | some pre =>
        simp only [Bool.not_false, Bool.true_and, hP0, hpre, hdec, hnotNone, Bool.false_eq_true,
          ↓reduceIte, hfixed] at hkFixed
        obtain ⟨k', sys', hdec', hsys', -, -, hT', hroot', -⟩ :=
          KeyChecked.keyChecksOneShardImported_spec hkFixed
        rw [hdec] at hdec'; cases hdec'
        rw [hsys] at hsys'; cases hsys'
        exact ⟨hT', hroot'⟩
  exact ⟨key₀, k, sys, T, hpin, hkPin, hdec, hsys, hunpack.1, hunpack.2⟩

/-- Discharge the fixed-root hypotheses of `TerminalOuterSoundBits124` from a
`TerminalFixedRootWitness`, exposing either CertiFRI's 124-bit bound on `w.key₀` or a concrete
BLAKE3 collision `vkBytes ≠ w.key₀ ∧ Blake3.hash vkBytes = Blake3.hash w.key₀`. -/
theorem TerminalOuterSoundBits124.discharge_of_witness {profile : String} {pinnedVkDigest : Digest}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (hsound : TerminalOuterSoundBits124 profile vkBytes claimsBytes compactBytes)
    (hdig : Blake3.hash vkBytes = pinnedVkDigest)
    (w : TerminalFixedRootWitness profile pinnedVkDigest) :
    (vkBytes = w.key₀ ∧ ∃ P, outerProfileStrict false profile = some P ∧
        P.verifyCompactSingleBytes w.key₀ claimsBytes compactBytes = true ∧
        OuterSoundImportedBits124 P w.key₀ w.k w.sys w.T) ∨
      (vkBytes ≠ w.key₀ ∧ Blake3.hash vkBytes = Blake3.hash w.key₀) := by
  by_cases heq : vkBytes = w.key₀
  · subst heq
    exact Or.inl ⟨rfl, hsound.1 w.hk w.k w.sys w.T w.hdec w.hsys w.hT w.hRoot⟩
  · exact Or.inr ⟨heq, hdig.trans w.hpin.symm⟩

end Transparent

/-! ## Section 2: Hiding outer keys -/

section Hiding

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.ZkKeyChecksSound VerifyBytesZkSingleImported
  VerifyBytesZkSingleKeyed VerifyBytesZkKeyed CompactZkTransfer
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open Ix.Cert.MultiStark.OuterCompact

/-- **123.7-bit soundness of strict hiding outer acceptance under the key check on fixed-trace
bytes.** The strict form of `OuterCompact.outerVerify_zk_sound_bits_123_7`: when
`outerAcceptsStrict true profile` accepts and `outerZkKeyCheck profile key fixed = true` (CertiFRI's
`Profile.zkKeyChecksSingleImported` on the key bytes and the fixed traces `fixed` encodes, which
recomputes the salted root), `OuterZkSoundImportedBits 123.7` holds under
`outerProfileStrict true profile`. -/
theorem outerVerify_zk_strict_sound_fixedBytes_bits_123_7 {profile : String}
    {key claims proof fixed : ByteArray}
    (h : outerAcceptsStrict true profile key claims proof = true)
    (hk : outerZkKeyCheck profile key fixed = true) :
    ∃ P T k sys, outerProfileStrict true profile = some P ∧ fixedTraceOfBytes fixed = some T ∧
      P.verifyCompactZkBytes key claims proof = true ∧
      decodeZkKey key = some k ∧ k.toSystem = some sys ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P key k sys T := by
  unfold outerZkKeyCheck at hk
  cases hP0 : outerProfile true profile with
  | none => simp [hP0] at hk
  | some P0 =>
    cases hpre : outerHidingPreset profile with
    | none => simp [hP0, hpre] at hk
    | some pre =>
      cases hT : fixedTraceOfBytes fixed with
      | none => simp [hP0, hpre, hT] at hk
      | some T =>
        simp only [hP0, hpre, hT] at hk
        have hP : outerProfileStrict true profile =
            some { P0 with rejectInactivePreprocessed := true } := by
          simp [outerProfileStrict, hP0]
        have hv : ({ P0 with rejectInactivePreprocessed := true } : Profile).verifyCompactZkBytes
            key claims proof = true := by
          unfold outerAcceptsStrict at h
          simpa [hP] using h
        have hchk :
            ({ P0 with rejectInactivePreprocessed := true } : Profile).zkKeyChecksSingleImported
              pre key T false true = true :=
          (zkKeyChecksSingleImported_withRejectInactive P0 pre key T false true true).trans hk
        obtain ⟨k, sys, hdec, hks, hbits⟩ :=
          outerZkSoundImportedBits_123_7_of_check (outerProfileStrict_shards_eq_one hP) hchk
        exact ⟨_, T, k, sys, hP, rfl, hv, hdec, hks, hbits⟩

/-- **What an accepted hiding terminal proof is worth, given the key checks.** The hiding
counterpart of `TerminalOuterSoundBits124`, at CertiFRI's `2^-123.7` bound
(`OuterZkSoundImportedBits 123.7`, statement `OneShardStatementHoldsFieldPlainFixedBaseZk`):

1. if `outerZkKeyCheckPinnedVk profile vkBytes = true` (evaluated by `ix verify` and by
   `ep1-tiling2-pinned-keys` on the committed key), then for every fixed trace `T` of the key's
   system with the right shape (`fixedTraceOkZk`) and the salted root the key commits to
   (`KeygenZk.fixedRootZk`), the bound holds. The hypotheses on `T` are the fixed-root hypothesis,
   which no run evaluates today for the terminal tiling2 keys;
2. if `outerZkKeyCheck profile vkBytes fixed = true` for fixed-trace bytes `fixed`, the bound holds
   for the traces `fixed` encodes.

A soundness statement only: no hiding property, nothing of the terminal circuit's meaning or of
the hops below it (module docstring). -/
def TerminalOuterZkSoundBits123_7 (profile : String)
    (vkBytes claimsBytes compactBytes : ByteArray) : Prop :=
  (outerZkKeyCheckPinnedVk profile vkBytes = true →
    ∀ (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks),
      decodeZkKey vkBytes = some k → k.toSystem = some sys →
      fixedTraceOkZk sys T = true →
      k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T] →
      ∃ P, outerProfileStrict true profile = some P ∧
        P.verifyCompactZkBytes vkBytes claimsBytes compactBytes = true ∧
        OuterZkSoundImportedBits (123.7 : ℝ) P vkBytes k sys T) ∧
  (∀ fixed : ByteArray, outerZkKeyCheck profile vkBytes fixed = true →
    ∃ P T k sys, outerProfileStrict true profile = some P ∧ fixedTraceOfBytes fixed = some T ∧
      P.verifyCompactZkBytes vkBytes claimsBytes compactBytes = true ∧
      decodeZkKey vkBytes = some k ∧ k.toSystem = some sys ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P vkBytes k sys T)

/-- Strict hiding outer acceptance gives `TerminalOuterZkSoundBits123_7`, at every profile. -/
theorem terminalOuterZkSoundBits123_7_of_accepts {profile : String}
    {vkBytes claimsBytes compactBytes : ByteArray}
    (h : outerAcceptsStrict true profile vkBytes claimsBytes compactBytes = true) :
    TerminalOuterZkSoundBits123_7 profile vkBytes claimsBytes compactBytes :=
  ⟨fun hk _ _ _ hdec hsys hT hRoot =>
      outerVerify_zk_strict_sound_pinnedVk_bits_123_7 h hk hdec hsys hT hRoot,
    fun _ hk => outerVerify_zk_strict_sound_fixedBytes_bits_123_7 h hk⟩

end Hiding

/-! ## Section 3: The four pinned verifiers -/

section Pinned

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.OuterCompact

/-- Pinned `Blake3.Pure.hash` of `tools/ep1-tiling2/outer-stark-compact-lb5.vk`
(`2245346c41dcf7d72ce86edafa79f85e2990f27075f7362790e23a60505f9b73`). -/
def pinnedTiling2CompactVkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedTiling2CompactVkDigest

/-- Pinned `Blake3.Pure.hash` of `tools/ep1-tiling2/outer-stark-balanced-lb5.vk`
(`8bf3019fe9db372188ff8fab3ede04ef48e6c29ca535dc3961ef94acb62ebcd9`). -/
def pinnedTiling2BalancedVkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedTiling2BalancedVkDigest

/-- Pinned `Blake3.Pure.hash` of `tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk`
(`b65c0c1ea322c7cc38b16c543db0b12021e7dc8557b606c55396ee359e4c2dfa`). -/
def pinnedTiling2ZkCompactVkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedTiling2ZkCompactVkDigest

/-- Pinned `Blake3.Pure.hash` of `tools/ep1-tiling2/outer-stark-zk-balanced-lb5.vk`
(`ccac27312d30ca30aa2d034d160aa1a3771d6729c86192f6d56e20787e7c503e`). -/
def pinnedTiling2ZkBalancedVkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedTiling2ZkBalancedVkDigest

/-! ### Transparent `compact` -/

/-- If `verifyEp1Tiling2CompactPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimsBytes, compactBytes)` whose `vkBytes` has `Blake3.Pure.hash` equal to
`pinnedTiling2CompactVkHash` and is accepted by `outerAcceptsStrict false "compact-lb5"`. -/
theorem verifyEp1Tiling2CompactPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1Tiling2CompactPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      outerAcceptsStrict false "compact-lb5" vkBytes claimsBytes compactBytes = true := by
  rw [verifyEp1Tiling2CompactPinned_eq] at h
  unfold verifyEp1Tiling2CompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimsBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`) of `verifyEp1Tiling2CompactPinned`**:
top-level type `∀ (bs : ByteArray), verifyEp1Tiling2CompactPinned bs = true → P`.

An accepted input decodes to a frame whose key bytes hash to the pin of the committed
`tools/ep1-tiling2/outer-stark-compact-lb5.vk`, CertiFRI's strict reference verifier accepts it at
`"compact-lb5"`, and `TerminalOuterSoundBits124 "compact-lb5"` holds: CertiFRI's 124-bit random-oracle
bound for the terminal outer circuit, conditional on the key checks.

Not covered: the fixed-root hypothesis inside `TerminalOuterSoundBits124` (evaluated by no run
today), the meaning of the terminal circuit, hops 1 to 3, the claims (`claimsBytes` is the
frame's; the relying party recomputes it), the envelope header. See the module docstring. -/
theorem verifyEp1Tiling2CompactPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1Tiling2CompactPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      outerAcceptsStrict false "compact-lb5" vkBytes claimsBytes compactBytes = true ∧
      TerminalOuterSoundBits124 "compact-lb5" vkBytes claimsBytes compactBytes := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1Tiling2CompactPinned_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc,
    terminalOuterSoundBits124_of_accepts hacc⟩

/-- Parameterized fixed-root discharge for `verifyEp1Tiling2CompactPinned`: given any
`TerminalFixedRootWitness "compact-lb5" pinnedTiling2CompactVkDigest` (discharged once per key
rotation via `ep1-tiling2-pinned-keys --fixed` or `tiling2-fixed-root-check`), an accepted frame
either uses `w.key₀` with CertiFRI's 124-bit bound or exhibits a concrete BLAKE3 collision. -/
theorem verifyEp1Tiling2CompactPinned_sound_of_fixedRootWitness (bs : ByteArray)
    (h : verifyEp1Tiling2CompactPinned bs = true)
    (w : TerminalFixedRootWitness "compact-lb5" pinnedTiling2CompactVkDigest) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = w.key₀ ∧ ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes w.key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P w.key₀ w.k w.sys w.T) ∨
        (vkBytes ≠ w.key₀ ∧ Blake3.hash vkBytes = Blake3.hash w.key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2CompactPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe, hsound.discharge_of_witness hdig w⟩

/-- Negative control (`compact`, 4-hop, `Blake3.Pure.hash` form): a frame whose `vkBytes` does not
hash under `Blake3.Pure.hash` to `pinnedTiling2CompactVkHash` is rejected. -/
theorem verifyEp1Tiling2CompactPinned_rejects_wrong_vk_pure
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedTiling2CompactVkHash) :
    verifyEp1Tiling2CompactPinned bs = false :=
  verifyEp1Tiling2CompactPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-! ### Transparent `balanced` -/

/-- If `verifyEp1Tiling2BalancedPinned` accepts `bs`, then `bs` decodes to
`(vkBytes, claimsBytes, compactBytes)` whose `vkBytes` has `Blake3.Pure.hash` equal to
`pinnedTiling2BalancedVkHash` and is accepted by `outerAcceptsStrict false "balanced-lb5"`. -/
theorem verifyEp1Tiling2BalancedPinned_frame_accepts {bs : ByteArray}
    (h : verifyEp1Tiling2BalancedPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes claimsBytes compactBytes = true := by
  rw [verifyEp1Tiling2BalancedPinned_eq] at h
  unfold verifyEp1Tiling2BalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimsBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- **Route D `Ep1Bridge`-shaped 124-bit soundness (`E_thm`) of `verifyEp1Tiling2BalancedPinned`**:
top-level type `∀ (bs : ByteArray), verifyEp1Tiling2BalancedPinned bs = true → P`.

An accepted input decodes to a frame whose key bytes hash to the pin of the committed
`tools/ep1-tiling2/outer-stark-balanced-lb5.vk`, CertiFRI's strict reference verifier accepts it at
`"balanced-lb5"`, and `TerminalOuterSoundBits124 "balanced-lb5"` holds.

Not covered: the fixed-root hypothesis inside `TerminalOuterSoundBits124` (evaluated by no run
today), the meaning of the terminal circuit, hops 1 to 3, the claims, the envelope header. See
the module docstring. -/
theorem verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1
    (bs : ByteArray)
    (h : verifyEp1Tiling2BalancedPinned bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes claimsBytes compactBytes = true ∧
      TerminalOuterSoundBits124 "balanced-lb5" vkBytes claimsBytes compactBytes := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1Tiling2BalancedPinned_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc,
    terminalOuterSoundBits124_of_accepts hacc⟩

/-- Parameterized fixed-root discharge for `verifyEp1Tiling2BalancedPinned`: given any
`TerminalFixedRootWitness "balanced-lb5" pinnedTiling2BalancedVkDigest`, an accepted frame either
uses `w.key₀` with CertiFRI's 124-bit bound or exhibits a concrete BLAKE3 collision. -/
theorem verifyEp1Tiling2BalancedPinned_sound_of_fixedRootWitness (bs : ByteArray)
    (h : verifyEp1Tiling2BalancedPinned bs = true)
    (w : TerminalFixedRootWitness "balanced-lb5" pinnedTiling2BalancedVkDigest) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = w.key₀ ∧ ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes w.key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P w.key₀ w.k w.sys w.T) ∨
        (vkBytes ≠ w.key₀ ∧ Blake3.hash vkBytes = Blake3.hash w.key₀)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, -, hsound⟩ :=
    verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1 bs h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe, hsound.discharge_of_witness hdig w⟩

/-- Negative control (`balanced`, 4-hop, `Blake3.Pure.hash` form): a frame whose `vkBytes` does
not hash under `Blake3.Pure.hash` to `pinnedTiling2BalancedVkHash` is rejected. -/
theorem verifyEp1Tiling2BalancedPinned_rejects_wrong_vk_pure
    {bs vkBytes claimsBytes compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes))
    (hne : Blake3.Pure.hash vkBytes ≠ pinnedTiling2BalancedVkHash) :
    verifyEp1Tiling2BalancedPinned bs = false :=
  verifyEp1Tiling2BalancedPinned_rejects_wrong_vk hdec fun heq =>
    hne (blake3_pure_hash_eq_of_digest_eq heq)

/-! ### Hiding `compact` (reference verifier) -/

/-- If `verifyEp1Tiling2ZkCompactPinnedSpec` accepts `bs`, then `bs` decodes to
`(vkBytes, claimsBytes, compactBytes)` whose `vkBytes` has `Blake3.Pure.hash` equal to
`pinnedTiling2ZkCompactVkHash` and is accepted by `outerAcceptsStrict true "compact-lb5"`. -/
theorem verifyEp1Tiling2ZkCompactPinnedSpec_frame_accepts {bs : ByteArray}
    (h : verifyEp1Tiling2ZkCompactPinnedSpec bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkCompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkCompactVkDigest ∧
      outerAcceptsStrict true "compact-lb5" vkBytes claimsBytes compactBytes = true := by
  unfold verifyEp1Tiling2ZkCompactPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimsBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- **123.7-bit soundness of the reference hiding verifier `verifyEp1Tiling2ZkCompactPinnedSpec`**,
in the shape Route D reads (`∀ (bs : ByteArray), verifier bs = true → P`).

An accepted input decodes to a frame whose key bytes hash to the pin of the committed
`tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk`, CertiFRI's strict hiding verifier accepts it at
`"compact-lb5"`, and `TerminalOuterZkSoundBits123_7 "compact-lb5"` holds.

Not covered: the fixed-root hypothesis inside `TerminalOuterZkSoundBits123_7` (evaluated by no run
today), any hiding property, the meaning of the terminal circuit, hops 1 to 3, the claims, the
envelope header. The verifier is the reference one: no compiled twin exists, so Route D has no ELF
to tie this theorem to. See the module docstring. -/
theorem verifyEp1Tiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1
    (bs : ByteArray)
    (h : verifyEp1Tiling2ZkCompactPinnedSpec bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkCompactVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkCompactVkDigest ∧
      outerAcceptsStrict true "compact-lb5" vkBytes claimsBytes compactBytes = true ∧
      TerminalOuterZkSoundBits123_7 "compact-lb5" vkBytes claimsBytes compactBytes := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1Tiling2ZkCompactPinnedSpec_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc,
    terminalOuterZkSoundBits123_7_of_accepts hacc⟩

/-! ### Hiding `balanced` (reference verifier) -/

/-- If `verifyEp1Tiling2ZkBalancedPinnedSpec` accepts `bs`, then `bs` decodes to
`(vkBytes, claimsBytes, compactBytes)` whose `vkBytes` has `Blake3.Pure.hash` equal to
`pinnedTiling2ZkBalancedVkHash` and is accepted by `outerAcceptsStrict true "balanced-lb5"`. -/
theorem verifyEp1Tiling2ZkBalancedPinnedSpec_frame_accepts {bs : ByteArray}
    (h : verifyEp1Tiling2ZkBalancedPinnedSpec bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkBalancedVkDigest ∧
      outerAcceptsStrict true "balanced-lb5" vkBytes claimsBytes compactBytes = true := by
  unfold verifyEp1Tiling2ZkBalancedPinnedSpec at h
  cases hdec : decodeEp1Frame bs with
  | none => simp [hdec] at h
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨vkBytes, claimsBytes, compactBytes, rfl,
      blake3_pure_hash_eq_of_digest_eq h.1, h.1, h.2⟩

/-- **123.7-bit soundness of the reference hiding verifier
`verifyEp1Tiling2ZkBalancedPinnedSpec`**, in the shape Route D reads
(`∀ (bs : ByteArray), verifier bs = true → P`).

An accepted input decodes to a frame whose key bytes hash to the pin of the committed
`tools/ep1-tiling2/outer-stark-zk-balanced-lb5.vk`, CertiFRI's strict hiding verifier accepts it at
`"balanced-lb5"`, and `TerminalOuterZkSoundBits123_7 "balanced-lb5"` holds.

Not covered: the fixed-root hypothesis inside `TerminalOuterZkSoundBits123_7` (evaluated by no run
today), any hiding property, the meaning of the terminal circuit, hops 1 to 3, the claims, the
envelope header. The verifier is the reference one: no compiled twin exists. See the module
docstring. -/
theorem verifyEp1Tiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1
    (bs : ByteArray)
    (h : verifyEp1Tiling2ZkBalancedPinnedSpec bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2ZkBalancedVkHash ∧
      Blake3.hash vkBytes = pinnedTiling2ZkBalancedVkDigest ∧
      outerAcceptsStrict true "balanced-lb5" vkBytes claimsBytes compactBytes = true ∧
      TerminalOuterZkSoundBits123_7 "balanced-lb5" vkBytes claimsBytes compactBytes := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1Tiling2ZkBalancedPinnedSpec_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hdec, hpure, hdig, hacc,
    terminalOuterZkSoundBits123_7_of_accepts hacc⟩

end Pinned

/-! ## Section 4: In-Kernel Discharges for All 6 Committed 4-Hop `tools/ep1-tiling2/outer-*.vk` Keys

For all 6 committed 4-hop `lean-tiling2-v1` outer verifying keys
(`outer-stark-{compact,balanced,fast}-lb5.vk` and `outer-stark-zk-{compact,balanced,fast}-lb5.vk`),
this section proves **100% in-kernel** (`decide +kernel` + structural proofs, ZERO `native_decide`,
ZERO `sorry`, ZERO custom axioms):
1. `Blake3.hash` equals the committed `manifest.json` `vk_blake3` digest (and `Blake3.Pure.hash`
   equals the corresponding `Blake3.Blake3Hash`);
2. `decodeKey` / `decodeZkKey` recovers the exact `Key` / `ZkKey` and `toSystem` produces the
   exact `System Goldilocks Digest`;
3. `outerKeyCheckPinnedVk` (transparent) / `outerZkKeyCheckPinnedVk` (hiding) returns `true`
   on the committed key bytes (including `vkDigestOf` / `vkDigestOfZk`, `KeyCircuit.validate`,
   `Graph.quotientFits`, `Admissible.numericOk` / `numericOkZk`, and `oneShardGateOk` /
   `ZkKeyChecks.gateOk`).

Composing these with Sections 1–3 discharges `outerKeyCheckPinnedVk`, `outerZkKeyCheckPinnedVk`,
`decodeKey`/`decodeZkKey`, `toSystem`, and `Blake3.hash` on all 6 committed keys, leaving ONLY
the fixed-trace shape/root obligation `(T, hT, hRoot)` (for `2^24 × 105` @ `lb=5` = `2^29` LDE
leaves) and the concrete BLAKE3 collision disjunct. -/

section PinnedKeysInKernel

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported
open FixedKeygen (FixedTrace)
open Cryptix.CertiFRI.Exec.Stark (fixedTraceOkZk)
open Ix.Cert.MultiStark.OuterCompact

/-! ## Engine 1: Self-Contained 4-Chunk & 7-Chunk Flat-`Nat` BLAKE3 -/

section FlatNatBlake3

private abbrev M32 : Nat := 4294967296

private structure NatCV where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  deriving DecidableEq, Repr

private structure NatBlock where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat
  m5 : Nat
  m6 : Nat
  m7 : Nat
  m8 : Nat
  m9 : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m13 : Nat
  m14 : Nat
  m15 : Nat
  deriving DecidableEq, Repr

private def NatCV.isU32 (cv : NatCV) : Prop :=
  cv.w0 < M32 ∧ cv.w1 < M32 ∧ cv.w2 < M32 ∧ cv.w3 < M32 ∧
  cv.w4 < M32 ∧ cv.w5 < M32 ∧ cv.w6 < M32 ∧ cv.w7 < M32

private def NatBlock.isU32 (m : NatBlock) : Prop :=
  m.m0 < M32 ∧ m.m1 < M32 ∧ m.m2 < M32 ∧ m.m3 < M32 ∧
  m.m4 < M32 ∧ m.m5 < M32 ∧ m.m6 < M32 ∧ m.m7 < M32 ∧
  m.m8 < M32 ∧ m.m9 < M32 ∧ m.m10 < M32 ∧ m.m11 < M32 ∧
  m.m12 < M32 ∧ m.m13 < M32 ∧ m.m14 < M32 ∧ m.m15 < M32

private def NatCV.toDigest (cv : NatCV) : Digest :=
  ⟨UInt32.ofNat cv.w0, UInt32.ofNat cv.w1, UInt32.ofNat cv.w2, UInt32.ofNat cv.w3,
   UInt32.ofNat cv.w4, UInt32.ofNat cv.w5, UInt32.ofNat cv.w6, UInt32.ofNat cv.w7⟩

private def NatBlock.toCertiFri (m : NatBlock) : Blake3.Block :=
  ⟨UInt32.ofNat m.m0, UInt32.ofNat m.m1, UInt32.ofNat m.m2, UInt32.ofNat m.m3,
   UInt32.ofNat m.m4, UInt32.ofNat m.m5, UInt32.ofNat m.m6, UInt32.ofNat m.m7,
   UInt32.ofNat m.m8, UInt32.ofNat m.m9, UInt32.ofNat m.m10, UInt32.ofNat m.m11,
   UInt32.ofNat m.m12, UInt32.ofNat m.m13, UInt32.ofNat m.m14, UInt32.ofNat m.m15⟩

private def NatBlock.pair (a b : NatCV) : NatBlock :=
  ⟨a.w0, a.w1, a.w2, a.w3, a.w4, a.w5, a.w6, a.w7,
   b.w0, b.w1, b.w2, b.w3, b.w4, b.w5, b.w6, b.w7⟩

private def ivNat : NatCV :=
  ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
   0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩

private def v6VkNat : NatCV :=
  ⟨0xD7089665, 0x2D51B3C7, 0x1E371C33, 0x324E12A1,
   0xB355FBFF, 0x402B8A4A, 0xD8256C89, 0xB1F439C2⟩

private def v6ZkVkNat : NatCV :=
  ⟨0x486C73BD, 0x64F0F532, 0xF4D92A23, 0xAE0C2406,
   0x097D11FF, 0x4783BEC5, 0x55B051EF, 0x118424A1⟩

@[inline] private def gNatK {α : Type} (a b c d mx my : Nat)
    (k : Nat → Nat → Nat → Nat → α) : α :=
  let a := (a + b + mx) % 4294967296
  let x := d ^^^ a
  let d := (x / 65536) + (x % 65536) * 65536
  let c := (c + d) % 4294967296
  let x := b ^^^ c
  let b := (x / 4096) + (x % 4096) * 1048576
  let a := (a + b + my) % 4294967296
  let x := d ^^^ a
  let d := (x / 256) + (x % 256) * 16777216
  let c := (c + d) % 4294967296
  let x := b ^^^ c
  let b := (x / 128) + (x % 128) * 33554432
  k a b c d

@[inline] private def roundNatK {α : Type}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Nat)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
         Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  gNatK v0 v4 v8  v12 m0  m1  fun v0 v4 v8  v12 =>
  gNatK v1 v5 v9  v13 m2  m3  fun v1 v5 v9  v13 =>
  gNatK v2 v6 v10 v14 m4  m5  fun v2 v6 v10 v14 =>
  gNatK v3 v7 v11 v15 m6  m7  fun v3 v7 v11 v15 =>
  gNatK v0 v5 v10 v15 m8  m9  fun v0 v5 v10 v15 =>
  gNatK v1 v6 v11 v12 m10 m11 fun v1 v6 v11 v12 =>
  gNatK v2 v7 v8  v13 m12 m13 fun v2 v7 v8  v13 =>
  gNatK v3 v4 v9  v14 m14 m15 fun v3 v4 v9  v14 =>
  k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private def compressNat (cv : NatCV) (m : NatBlock) (counter blockLen flags : Nat) : NatCV :=
  roundNatK cv.w0 cv.w1 cv.w2 cv.w3 cv.w4 cv.w5 cv.w6 cv.w7
    0x6A09E667 0xBB67AE85 0x3C6EF372 0xA54FF53A
    (counter % 4294967296) ((counter / 4294967296) % 4294967296) blockLen flags
    m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m2 m.m6 m.m3 m.m10 m.m7 m.m0 m.m4 m.m13 m.m1 m.m11 m.m12 m.m5 m.m9 m.m14 m.m15 m.m8
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m3 m.m4 m.m10 m.m12 m.m13 m.m2 m.m7 m.m14 m.m6 m.m5 m.m9 m.m0 m.m11 m.m15 m.m8 m.m1
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m10 m.m7 m.m12 m.m9 m.m14 m.m3 m.m13 m.m15 m.m4 m.m0 m.m11 m.m2 m.m5 m.m8 m.m1 m.m6
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m12 m.m13 m.m9 m.m11 m.m15 m.m10 m.m14 m.m8 m.m7 m.m2 m.m5 m.m3 m.m0 m.m1 m.m6 m.m4
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m9 m.m14 m.m11 m.m5 m.m8 m.m12 m.m15 m.m1 m.m13 m.m3 m.m0 m.m10 m.m2 m.m6 m.m4 m.m7
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  roundNatK v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m.m11 m.m15 m.m5 m.m0 m.m1 m.m9 m.m8 m.m6 m.m14 m.m10 m.m2 m.m12 m.m3 m.m4 m.m7 m.m13
    fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  ⟨v0 ^^^ v8, v1 ^^^ v9, v2 ^^^ v10, v3 ^^^ v11,
   v4 ^^^ v12, v5 ^^^ v13, v6 ^^^ v14, v7 ^^^ v15⟩

@[inline] private def readWordK {α : Type} (bs : List UInt8)
    (k : Nat → Nat → List UInt8 → α) : α :=
  match bs with
  | [] => k 0 0 []
  | [b0] => k b0.toNat 1 []
  | [b0, b1] => k (b0.toNat + b1.toNat * 256) 2 []
  | [b0, b1, b2] => k (b0.toNat + b1.toNat * 256 + b2.toNat * 65536) 3 []
  | b0 :: b1 :: b2 :: b3 :: rest =>
    k (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) 4 rest

@[inline] private def readBlockK {α : Type} (bs : List UInt8)
    (k : NatBlock → Nat → List UInt8 → α) : α :=
  readWordK bs fun m0 n0 r => readWordK r fun m1 n1 r => readWordK r fun m2 n2 r => readWordK r fun m3 n3 r =>
  readWordK r  fun m4 n4 r => readWordK r fun m5 n5 r => readWordK r fun m6 n6 r => readWordK r fun m7 n7 r =>
  readWordK r  fun m8 n8 r => readWordK r fun m9 n9 r => readWordK r fun m10 n10 r => readWordK r fun m11 n11 r =>
  readWordK r  fun m12 n12 r => readWordK r fun m13 n13 r => readWordK r fun m14 n14 r => readWordK r fun m15 n15 r =>
  k ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
    (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 + n15) r

private def chainNatAux (dfl counter : Nat) :
    Nat → Nat → NatCV → List UInt8 → Option (NatCV × List UInt8)
  | 0, _, cv, bs => some (cv, bs)
  | count + 1, j, cv, bs =>
    readBlockK bs fun blk blen rest =>
      if blen == 64 then
        let fl := dfl ||| (if j == 0 then 1 else 0)
        chainNatAux dfl counter count (j + 1) (compressNat cv blk counter 64 fl) rest
      else none

private def readFullChunk (keyCV : NatCV) (dfl counter : Nat) (bs : List UInt8) :
    Option (NatCV × List UInt8) := do
  let (cv, bs1) ← chainNatAux dfl counter 15 0 keyCV bs
  readBlockK bs1 fun blk blen rest =>
    if blen == 64 then
      some (compressNat cv blk counter 64 (dfl ||| 2), rest)
    else none

private def readLastChunkAux (dfl counter : Nat) :
    Nat → Nat → NatCV → List UInt8 → Option (NatCV × Nat)
  | 0, _, _, _ => none
  | fuel + 1, j, cv, bs =>
    readBlockK bs fun blk blen rest =>
      match rest with
      | [] =>
        if blen == 0 then none
        else
          let fl := dfl ||| (if j == 0 then 3 else 2)
          some (compressNat cv blk counter blen fl, 64 * j + blen)
      | _ :: _ =>
        if blen == 64 then
          let fl := dfl ||| (if j == 0 then 1 else 0)
          readLastChunkAux dfl counter fuel (j + 1) (compressNat cv blk counter 64 fl) rest
        else none

private def parentCV (keyCV : NatCV) (dfl : Nat) (l r : NatCV) (isRoot : Bool) : NatCV :=
  compressNat keyCV (NatBlock.pair l r) 0 64 (if isRoot then (dfl ||| 4) ||| 8 else dfl ||| 4)

private def hash4Chunks (keyCV : NatCV) (dfl : Nat) (bs : List UInt8) : Option Digest := do
  let (c0, r0) ← readFullChunk keyCV dfl 0 bs
  let (c1, r1) ← readFullChunk keyCV dfl 1 r0
  let (c2, r2) ← readFullChunk keyCV dfl 2 r1
  let (c3, _) ← readLastChunkAux dfl 3 16 0 keyCV r2
  let p01 := parentCV keyCV dfl c0 c1 false
  let p23 := parentCV keyCV dfl c2 c3 false
  some (parentCV keyCV dfl p01 p23 true).toDigest

private def hash7Chunks (keyCV : NatCV) (dfl : Nat) (bs : List UInt8) : Option Digest := do
  let (c0, r0) ← readFullChunk keyCV dfl 0 bs
  let (c1, r1) ← readFullChunk keyCV dfl 1 r0
  let (c2, r2) ← readFullChunk keyCV dfl 2 r1
  let (c3, r3) ← readFullChunk keyCV dfl 3 r2
  let (c4, r4) ← readFullChunk keyCV dfl 4 r3
  let (c5, r5) ← readFullChunk keyCV dfl 5 r4
  let (c6, _) ← readLastChunkAux dfl 6 16 0 keyCV r5
  let p01 := parentCV keyCV dfl c0 c1 false
  let p23 := parentCV keyCV dfl c2 c3 false
  let p0123 := parentCV keyCV dfl p01 p23 false
  let p45 := parentCV keyCV dfl c4 c5 false
  let p456 := parentCV keyCV dfl p45 c6 false
  some (parentCV keyCV dfl p0123 p456 true).toDigest

/-! ### Equivalence proofs for Engine 1 -/

private theorem nat_xor_lt_M32 {a b : Nat} (ha : a < M32) (hb : b < M32) : a ^^^ b < M32 :=
  Nat.xor_lt_two_pow (n := 32) ha hb

private theorem nat_or_lt_M32 {a b : Nat} (ha : a < M32) (hb : b < M32) : a ||| b < M32 :=
  Nat.or_lt_two_pow (n := 32) ha hb

private theorem ui32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem ui32_toNat_ofNat_lt {a : Nat} (ha : a < M32) : (UInt32.ofNat a).toNat = a := by
  change a % M32 = a
  exact Nat.mod_eq_of_lt ha

private theorem ui32_ofNat_xor {a b : Nat} (ha : a < M32) (hb : b < M32) :
    UInt32.ofNat (a ^^^ b) = UInt32.ofNat a ^^^ UInt32.ofNat b := by
  apply ui32_eq_of_toNat
  rw [ui32_toNat_ofNat_lt (nat_xor_lt_M32 ha hb), UInt32.toNat_xor,
      ui32_toNat_ofNat_lt ha, ui32_toNat_ofNat_lt hb]

private theorem ui32_ofNat_or {a b : Nat} (ha : a < M32) (hb : b < M32) :
    UInt32.ofNat (a ||| b) = UInt32.ofNat a ||| UInt32.ofNat b := by
  apply ui32_eq_of_toNat
  rw [ui32_toNat_ofNat_lt (nat_or_lt_M32 ha hb), UInt32.toNat_or,
      ui32_toNat_ofNat_lt ha, ui32_toNat_ofNat_lt hb]

private theorem testBit_false_of_lt {n k : Nat} (h : n < 2 ^ k) : n.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

private theorem ui32_ofNat_add3 (a b c : Nat) :
    UInt32.ofNat ((a + b + c) % M32) =
      UInt32.ofNat a + UInt32.ofNat b + UInt32.ofNat c := by
  apply ui32_eq_of_toNat
  simp only [UInt32.toNat_add, M32]
  change ((a + b + c) % 2 ^ 32) % 2 ^ 32 =
    ((a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 + c % 2 ^ 32) % 2 ^ 32
  simp [Nat.add_mod]

private theorem ui32_ofNat_add2 (a b : Nat) :
    UInt32.ofNat ((a + b) % M32) = UInt32.ofNat a + UInt32.ofNat b := by
  apply ui32_eq_of_toNat
  simp only [UInt32.toNat_add, M32]
  change ((a + b) % 2 ^ 32) % 2 ^ 32 = (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32
  simp [Nat.add_mod]

private theorem rotr_lt_M32 {x k : Nat} (hx : x < M32) (hk : 1 ≤ k) (hk32 : k < 32) :
    x / 2 ^ k + x % 2 ^ k * 2 ^ (32 - k) < M32 := by
  have hpow : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv : x / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm, hpow]
    exact hx
  have hmod : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hmul : (x % 2 ^ k + 1) * 2 ^ (32 - k) ≤ 2 ^ k * 2 ^ (32 - k) :=
    Nat.mul_le_mul_right _ hmod
  rw [Nat.add_mul, Nat.one_mul, hpow] at hmul
  change x / 2 ^ k + x % 2 ^ k * 2 ^ (32 - k) < 2 ^ 32
  omega

private theorem ui32_ofNat_rotr {x k : Nat} (hx : x < M32) (hk : 1 ≤ k) (hk32 : k < 32) :
    UInt32.ofNat (x / 2 ^ k + x % 2 ^ k * 2 ^ (32 - k)) =
      (UInt32.ofNat x >>> UInt32.ofNat k) ||| (UInt32.ofNat x <<< UInt32.ofNat (32 - k)) := by
  have hpow : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv : x / 2 ^ k < 2 ^ (32 - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), Nat.mul_comm, hpow]
    exact hx
  have hlt := rotr_lt_M32 hx hk hk32
  apply ui32_eq_of_toNat
  rw [ui32_toNat_ofNat_lt hlt, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
      ui32_toNat_ofNat_lt hx, ui32_toNat_ofNat_lt (by unfold M32; omega : k < M32),
      ui32_toNat_ofNat_lt (by unfold M32; omega : 32 - k < M32)]
  rw [Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt (by omega : 32 - k < 32)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  rw [Nat.add_comm, Nat.mul_comm (x % 2 ^ k), Nat.testBit_two_pow_mul_add _ hdiv]
  rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  have hx32 : x < 2 ^ 32 := hx
  by_cases hi32 : i < 32
  · simp only [hi32, decide_true, Bool.true_and]
    by_cases hilt : i < 32 - k
    · have hnot : ¬ (32 - k ≤ i) := by omega
      simp [hilt, hnot, Nat.add_comm]
    · have hge : 32 - k ≤ i := by omega
      have hki : 32 ≤ k + i := by omega
      have hxki : x.testBit (k + i) = false :=
        testBit_false_of_lt (Nat.lt_of_lt_of_le hx32 (Nat.pow_le_pow_right (by omega) hki))
      have hsublt : i - (32 - k) < k := by omega
      simp [hilt, hge, hxki, hsublt]
  · simp only [hi32, decide_false, Bool.false_and, Bool.or_false]
    have hnotlt : ¬ (i < 32 - k) := by omega
    have hge : ¬ (i - (32 - k) < k) := by omega
    have hki : 32 ≤ k + i := by omega
    have hxki : x.testBit (k + i) = false :=
      testBit_false_of_lt (Nat.lt_of_lt_of_le hx32 (Nat.pow_le_pow_right (by omega) hki))
    simp [hnotlt, hge, hxki]

private def gNatTuple (a b c d mx my : Nat) : Nat × Nat × Nat × Nat :=
  gNatK a b c d mx my fun a b c d => (a, b, c, d)

private theorem gNatK_eq_tuple {α : Type} (a b c d mx my : Nat) (k : Nat → Nat → Nat → Nat → α) :
    gNatK a b c d mx my k =
      let r := gNatTuple a b c d mx my
      k r.1 r.2.1 r.2.2.1 r.2.2.2 := rfl

private theorem gNatTuple_spec {a b c d mx my : Nat}
    (_ha : a < M32) (hb : b < M32) (_hc : c < M32) (hd : d < M32)
    (_hmx : mx < M32) (_hmy : my < M32) :
    let r := gNatTuple a b c d mx my
    r.1 < M32 ∧ r.2.1 < M32 ∧ r.2.2.1 < M32 ∧ r.2.2.2 < M32 ∧
    (UInt32.ofNat r.1, UInt32.ofNat r.2.1, UInt32.ofNat r.2.2.1, UInt32.ofNat r.2.2.2) =
      Blake3.quarter (UInt32.ofNat a) (UInt32.ofNat b)
        (UInt32.ofNat c) (UInt32.ofNat d) (UInt32.ofNat mx) (UInt32.ofNat my) := by
  unfold gNatTuple gNatK Blake3.quarter
  dsimp only
  let a1 := (a + b + mx) % M32
  let x1 := d ^^^ a1
  let d1 := x1 / 65536 + x1 % 65536 * 65536
  let c1 := (c + d1) % M32
  let x2 := b ^^^ c1
  let b1 := x2 / 4096 + x2 % 4096 * 1048576
  let a2 := (a1 + b1 + my) % M32
  let x3 := d1 ^^^ a2
  let d2 := x3 / 256 + x3 % 256 * 16777216
  let c2 := (c1 + d2) % M32
  let x4 := b1 ^^^ c2
  let b2 := x4 / 128 + x4 % 128 * 33554432
  have ha1 : a1 < M32 := Nat.mod_lt _ (by decide)
  have hx1 : x1 < M32 := nat_xor_lt_M32 hd ha1
  have hd1 : d1 < M32 := rotr_lt_M32 (k := 16) hx1 (by omega) (by omega)
  have hc1 : c1 < M32 := Nat.mod_lt _ (by decide)
  have hx2 : x2 < M32 := nat_xor_lt_M32 hb hc1
  have hb1 : b1 < M32 := rotr_lt_M32 (k := 12) hx2 (by omega) (by omega)
  have ha2 : a2 < M32 := Nat.mod_lt _ (by decide)
  have hx3 : x3 < M32 := nat_xor_lt_M32 hd1 ha2
  have hd2 : d2 < M32 := rotr_lt_M32 (k := 8) hx3 (by omega) (by omega)
  have hc2 : c2 < M32 := Nat.mod_lt _ (by decide)
  have hx4 : x4 < M32 := nat_xor_lt_M32 hb1 hc2
  have hb2 : b2 < M32 := rotr_lt_M32 (k := 7) hx4 (by omega) (by omega)
  refine ⟨ha2, hb2, hc2, hd2, ?_⟩
  have eA1 : UInt32.ofNat a1 = UInt32.ofNat a + UInt32.ofNat b + UInt32.ofNat mx :=
    ui32_ofNat_add3 a b mx
  have eD1 : UInt32.ofNat d1 =
      ((UInt32.ofNat d ^^^ UInt32.ofNat a1) >>> 16) |||
      ((UInt32.ofNat d ^^^ UInt32.ofNat a1) <<< 16) := by
    change UInt32.ofNat (x1 / 2 ^ 16 + x1 % 2 ^ 16 * 2 ^ (32 - 16)) = _
    rw [ui32_ofNat_rotr (k := 16) hx1 (by omega) (by omega), ui32_ofNat_xor hd ha1]; rfl
  have eC1 : UInt32.ofNat c1 = UInt32.ofNat c + UInt32.ofNat d1 := ui32_ofNat_add2 c d1
  have eB1 : UInt32.ofNat b1 =
      ((UInt32.ofNat b ^^^ UInt32.ofNat c1) >>> 12) |||
      ((UInt32.ofNat b ^^^ UInt32.ofNat c1) <<< 20) := by
    change UInt32.ofNat (x2 / 2 ^ 12 + x2 % 2 ^ 12 * 2 ^ (32 - 12)) = _
    rw [ui32_ofNat_rotr (k := 12) hx2 (by omega) (by omega), ui32_ofNat_xor hb hc1]; rfl
  have eA2 : UInt32.ofNat a2 = UInt32.ofNat a1 + UInt32.ofNat b1 + UInt32.ofNat my :=
    ui32_ofNat_add3 a1 b1 my
  have eD2 : UInt32.ofNat d2 =
      ((UInt32.ofNat d1 ^^^ UInt32.ofNat a2) >>> 8) |||
      ((UInt32.ofNat d1 ^^^ UInt32.ofNat a2) <<< 24) := by
    change UInt32.ofNat (x3 / 2 ^ 8 + x3 % 2 ^ 8 * 2 ^ (32 - 8)) = _
    rw [ui32_ofNat_rotr (k := 8) hx3 (by omega) (by omega), ui32_ofNat_xor hd1 ha2]; rfl
  have eC2 : UInt32.ofNat c2 = UInt32.ofNat c1 + UInt32.ofNat d2 := ui32_ofNat_add2 c1 d2
  have eB2 : UInt32.ofNat b2 =
      ((UInt32.ofNat b1 ^^^ UInt32.ofNat c2) >>> 7) |||
      ((UInt32.ofNat b1 ^^^ UInt32.ofNat c2) <<< 25) := by
    change UInt32.ofNat (x4 / 2 ^ 7 + x4 % 2 ^ 7 * 2 ^ (32 - 7)) = _
    rw [ui32_ofNat_rotr (k := 7) hx4 (by omega) (by omega), ui32_ofNat_xor hb1 hc2]; rfl
  change (UInt32.ofNat a2, UInt32.ofNat b2, UInt32.ofNat c2, UInt32.ofNat d2) = _
  rw [eB2, eC2, eD2, eA2, eB1, eC1, eD1, eA1]

private structure NatState where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat

private def NatState.isU32 (s : NatState) : Prop :=
  s.v0 < M32 ∧ s.v1 < M32 ∧ s.v2 < M32 ∧ s.v3 < M32 ∧
  s.v4 < M32 ∧ s.v5 < M32 ∧ s.v6 < M32 ∧ s.v7 < M32 ∧
  s.v8 < M32 ∧ s.v9 < M32 ∧ s.v10 < M32 ∧ s.v11 < M32 ∧
  s.v12 < M32 ∧ s.v13 < M32 ∧ s.v14 < M32 ∧ s.v15 < M32

private def NatState.toCertiFri (s : NatState) : Blake3.State :=
  ⟨UInt32.ofNat s.v0, UInt32.ofNat s.v1, UInt32.ofNat s.v2, UInt32.ofNat s.v3,
   UInt32.ofNat s.v4, UInt32.ofNat s.v5, UInt32.ofNat s.v6, UInt32.ofNat s.v7,
   UInt32.ofNat s.v8, UInt32.ofNat s.v9, UInt32.ofNat s.v10, UInt32.ofNat s.v11,
   UInt32.ofNat s.v12, UInt32.ofNat s.v13, UInt32.ofNat s.v14, UInt32.ofNat s.v15⟩

private def roundNatS (s : NatState) (m : NatBlock) : NatState :=
  roundNatK s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7 s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15
    m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15
    NatState.mk

private theorem roundNatS_spec {s : NatState} {m : NatBlock}
    (hs : s.isU32) (hm : m.isU32) :
    (roundNatS s m).isU32 ∧
      (roundNatS s m).toCertiFri = Blake3.round s.toCertiFri m.toCertiFri := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hs
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15⟩ := hm
  unfold roundNatS roundNatK
  simp only [gNatK_eq_tuple]
  have hq0 := gNatTuple_spec hv0 hv4 hv8 hv12 hm0 hm1
  have hq1 := gNatTuple_spec hv1 hv5 hv9 hv13 hm2 hm3
  have hq2 := gNatTuple_spec hv2 hv6 hv10 hv14 hm4 hm5
  have hq3 := gNatTuple_spec hv3 hv7 hv11 hv15 hm6 hm7
  have hq4 := gNatTuple_spec hq0.1 hq1.2.1 hq2.2.2.1 hq3.2.2.2.1 hm8 hm9
  have hq5 := gNatTuple_spec hq1.1 hq2.2.1 hq3.2.2.1 hq0.2.2.2.1 hm10 hm11
  have hq6 := gNatTuple_spec hq2.1 hq3.2.1 hq0.2.2.1 hq1.2.2.2.1 hm12 hm13
  have hq7 := gNatTuple_spec hq3.1 hq0.2.1 hq1.2.2.1 hq2.2.2.2.1 hm14 hm15
  refine ⟨⟨hq4.1, hq5.1, hq6.1, hq7.1, hq7.2.1, hq4.2.1, hq5.2.1, hq6.2.1,
           hq6.2.2.1, hq7.2.2.1, hq4.2.2.1, hq5.2.2.1,
           hq5.2.2.2.1, hq6.2.2.2.1, hq7.2.2.2.1, hq4.2.2.2.1⟩, ?_⟩
  unfold Blake3.round NatState.toCertiFri NatBlock.toCertiFri
  dsimp only
  rw [← hq0.2.2.2.2, ← hq1.2.2.2.2, ← hq2.2.2.2.2, ← hq3.2.2.2.2]
  dsimp only
  rw [← hq4.2.2.2.2, ← hq5.2.2.2.2, ← hq6.2.2.2.2, ← hq7.2.2.2.2]

private def permuteNat (m : NatBlock) : NatBlock :=
  ⟨m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13,
   m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15, m.m8⟩

private theorem permuteNat_isU32 {m : NatBlock} (hm : m.isU32) : (permuteNat m).isU32 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hm
  exact ⟨h2, h6, h3, h10, h7, h0, h4, h13, h1, h11, h12, h5, h9, h14, h15, h8⟩

private theorem ui64_lo_eq (counter : Nat) :
    UInt32.ofNat (counter % M32) = counter.toUInt64.toUInt32 := by
  apply ui32_eq_of_toNat
  change (counter % 2 ^ 32) % 2 ^ 32 = (counter % 2 ^ 64) % 2 ^ 32
  have h : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ h]

private theorem ui64_hi_eq (counter : Nat) :
    UInt32.ofNat ((counter / M32) % M32) = (counter.toUInt64 >>> 32).toUInt32 := by
  apply ui32_eq_of_toNat
  simp only [Nat.toUInt64, UInt64.toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat, M32]
  change ((counter / 2 ^ 32) % 2 ^ 32) % 2 ^ 32 =
    ((counter % 2 ^ 64) >>> (32 % 2 ^ 64 % 64)) % 2 ^ 32
  have hsh : (32 % 2 ^ 64 % 64) = 32 := by decide
  rw [hsh, Nat.shiftRight_eq_div_pow, Nat.mod_mod]
  have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  rw [h64, Nat.mod_mul_left_div_self, Nat.mod_mod]

private theorem roundNatK_eq_S {α : Type} (s : NatState)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
         Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) :
    roundNatK s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7 s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15
      m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 k =
      let s' := roundNatS s ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩
      k s'.v0 s'.v1 s'.v2 s'.v3 s'.v4 s'.v5 s'.v6 s'.v7
        s'.v8 s'.v9 s'.v10 s'.v11 s'.v12 s'.v13 s'.v14 s'.v15 := rfl

private theorem compressNat_spec {cv : NatCV} {m : NatBlock} {counter blockLen flags : Nat}
    (hcv : cv.isU32) (hm : m.isU32) (hbl : blockLen < M32) (hfl : flags < M32) :
    (compressNat cv m counter blockLen flags).isU32 ∧
      (compressNat cv m counter blockLen flags).toDigest =
        Blake3.compress cv.toDigest m.toCertiFri counter.toUInt64
          (UInt32.ofNat blockLen) (UInt32.ofNat flags) := by
  let s0 : NatState :=
    ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7,
     0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
     counter % M32, (counter / M32) % M32, blockLen, flags⟩
  have hs0 : s0.isU32 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := hcv
    refine ⟨w0, w1, w2, w3, w4, w5, w6, w7, ?_, ?_, ?_, ?_,
      Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), hbl, hfl⟩
    · show 0x6A09E667 < M32; decide
    · show 0xBB67AE85 < M32; decide
    · show 0x3C6EF372 < M32; decide
    · show 0xA54FF53A < M32; decide
  let m1 := permuteNat m
  let m2 := permuteNat m1
  let m3 := permuteNat m2
  let m4 := permuteNat m3
  let m5 := permuteNat m4
  let m6 := permuteNat m5
  have hr1 := roundNatS_spec hs0 hm
  have hr2 := roundNatS_spec hr1.1 (permuteNat_isU32 hm)
  have hr3 := roundNatS_spec hr2.1 (permuteNat_isU32 (permuteNat_isU32 hm))
  have hr4 := roundNatS_spec hr3.1 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 hm)))
  have hr5 := roundNatS_spec hr4.1 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 hm))))
  have hr6 := roundNatS_spec hr5.1 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 hm)))))
  have hr7 := roundNatS_spec hr6.1 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 (permuteNat_isU32 hm))))))
  let s7 := roundNatS (roundNatS (roundNatS (roundNatS (roundNatS (roundNatS (roundNatS s0 m) m1) m2) m3) m4) m5) m6
  have hcomp : compressNat cv m counter blockLen flags =
      ⟨s7.v0 ^^^ s7.v8, s7.v1 ^^^ s7.v9, s7.v2 ^^^ s7.v10, s7.v3 ^^^ s7.v11,
       s7.v4 ^^^ s7.v12, s7.v5 ^^^ s7.v13, s7.v6 ^^^ s7.v14, s7.v7 ^^^ s7.v15⟩ := by
    unfold compressNat
    rw [roundNatK_eq_S s0]; dsimp only
    rw [roundNatK_eq_S]; dsimp only
    rw [roundNatK_eq_S]; dsimp only
    rw [roundNatK_eq_S]; dsimp only
    rw [roundNatK_eq_S]; dsimp only
    rw [roundNatK_eq_S]; dsimp only
    rw [roundNatK_eq_S]; rfl
  rw [hcomp]
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15⟩ := hr7.1
  refine ⟨⟨nat_xor_lt_M32 u0 u8, nat_xor_lt_M32 u1 u9, nat_xor_lt_M32 u2 u10, nat_xor_lt_M32 u3 u11,
           nat_xor_lt_M32 u4 u12, nat_xor_lt_M32 u5 u13, nat_xor_lt_M32 u6 u14, nat_xor_lt_M32 u7 u15⟩, ?_⟩
  have hs7Eq : s7.toCertiFri =
      Blake3.rounds 7
        ⟨cv.toDigest.w0, cv.toDigest.w1, cv.toDigest.w2, cv.toDigest.w3,
         cv.toDigest.w4, cv.toDigest.w5, cv.toDigest.w6, cv.toDigest.w7,
         Blake3.iv.w0, Blake3.iv.w1, Blake3.iv.w2, Blake3.iv.w3,
         counter.toUInt64.toUInt32, (counter.toUInt64 >>> 32).toUInt32,
         UInt32.ofNat blockLen, UInt32.ofNat flags⟩ m.toCertiFri := by
    have hs0CF : s0.toCertiFri =
        ⟨cv.toDigest.w0, cv.toDigest.w1, cv.toDigest.w2, cv.toDigest.w3,
         cv.toDigest.w4, cv.toDigest.w5, cv.toDigest.w6, cv.toDigest.w7,
         Blake3.iv.w0, Blake3.iv.w1, Blake3.iv.w2, Blake3.iv.w3,
         counter.toUInt64.toUInt32, (counter.toUInt64 >>> 32).toUInt32,
         UInt32.ofNat blockLen, UInt32.ofNat flags⟩ := by
      unfold s0 NatState.toCertiFri NatCV.toDigest Blake3.iv
      rw [ui64_hi_eq, ui64_lo_eq]; rfl
    show s7.toCertiFri = _
    rw [hr7.2, hr6.2, hr5.2, hr4.2, hr3.2, hr2.2, hr1.2, hs0CF]
    rfl
  change ({ w0 := UInt32.ofNat (s7.v0 ^^^ s7.v8), w1 := UInt32.ofNat (s7.v1 ^^^ s7.v9),
            w2 := UInt32.ofNat (s7.v2 ^^^ s7.v10), w3 := UInt32.ofNat (s7.v3 ^^^ s7.v11),
            w4 := UInt32.ofNat (s7.v4 ^^^ s7.v12), w5 := UInt32.ofNat (s7.v5 ^^^ s7.v13),
            w6 := UInt32.ofNat (s7.v6 ^^^ s7.v14), w7 := UInt32.ofNat (s7.v7 ^^^ s7.v15) } : Digest) = _
  rw [ui32_ofNat_xor u0 u8, ui32_ofNat_xor u1 u9, ui32_ofNat_xor u2 u10, ui32_ofNat_xor u3 u11,
      ui32_ofNat_xor u4 u12, ui32_ofNat_xor u5 u13, ui32_ofNat_xor u6 u14, ui32_ofNat_xor u7 u15]
  change ({ w0 := s7.toCertiFri.v0 ^^^ s7.toCertiFri.v8, w1 := s7.toCertiFri.v1 ^^^ s7.toCertiFri.v9,
            w2 := s7.toCertiFri.v2 ^^^ s7.toCertiFri.v10, w3 := s7.toCertiFri.v3 ^^^ s7.toCertiFri.v11,
            w4 := s7.toCertiFri.v4 ^^^ s7.toCertiFri.v12, w5 := s7.toCertiFri.v5 ^^^ s7.toCertiFri.v13,
            w6 := s7.toCertiFri.v6 ^^^ s7.toCertiFri.v14, w7 := s7.toCertiFri.v7 ^^^ s7.toCertiFri.v15 } : Digest) = _
  rw [hs7Eq]
  rfl

private theorem ui32_pack4 (b0 b1 b2 b3 : UInt8) :
    UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) =
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) := by
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
  have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
  have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hlt : b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 < M32 := by
    unfold M32; omega
  apply ui32_eq_of_toNat
  rw [ui32_toNat_ofNat_lt hlt]
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  have hm8 : (8 : UInt32).toNat % 32 = 8 := by decide
  have hm16 : (16 : UInt32).toNat % 32 = 16 := by decide
  have hm24 : (24 : UInt32).toNat % 32 = 24 := by decide
  rw [hm8, hm16, hm24]
  have hsum : b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 =
      2 ^ 8 * (2 ^ 8 * (2 ^ 8 * b3.toNat + b2.toNat) + b1.toNat) + b0.toNat := by omega
  rw [hsum]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  have h1 : b0.toNat < 2 ^ 8 := hb0
  have h2 : b1.toNat < 2 ^ 8 := hb1
  have h3 : b2.toNat < 2 ^ 8 := hb2
  have h4 : b3.toNat < 2 ^ 8 := hb3
  rw [Nat.testBit_two_pow_mul_add _ h1]
  by_cases hk8 : k < 8
  · have hge8 : ¬ (8 ≤ k) := by omega
    have hge16 : ¬ (16 ≤ k) := by omega
    have hge24 : ¬ (24 ≤ k) := by omega
    simp [hk8, hge8, hge16, hge24]
  · rw [Nat.testBit_two_pow_mul_add _ h2]
    have ha0 : b0.toNat.testBit k = false :=
      testBit_false_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega)))
    by_cases hk16 : k < 16
    · have hk8' : k - 8 < 8 := by omega
      have h8' : 8 ≤ k := by omega
      have h16' : ¬ (16 ≤ k) := by omega
      have h24' : ¬ (24 ≤ k) := by omega
      have hk32 : k < 32 := by omega
      simp [hk8, hk8', h8', h16', h24', hk32, ha0]
    · rw [Nat.testBit_two_pow_mul_add _ h3]
      have ha1 : b1.toNat.testBit (k - 8) = false :=
        testBit_false_of_lt (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))
      by_cases hk24 : k < 24
      · have hk8' : ¬ (k - 8 < 8) := by omega
        have hk16' : k - 8 - 8 < 8 := by omega
        have hsub : k - 16 = k - 8 - 8 := by omega
        have h8' : 8 ≤ k := by omega
        have h16' : 16 ≤ k := by omega
        have h24' : ¬ (24 ≤ k) := by omega
        have hk32 : k < 32 := by omega
        simp [hk8, hk8', hk16', hsub, h8', h16', h24', hk32, ha0, ha1]
      · have hk8' : ¬ (k - 8 < 8) := by omega
        have hk16' : ¬ (k - 8 - 8 < 8) := by omega
        have hsub : k - 24 = k - 8 - 8 - 8 := by omega
        have ha2 : b2.toNat.testBit (k - 16) = false :=
          testBit_false_of_lt (Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega) (by omega)))
        by_cases hk32 : k < 32
        · have h8' : 8 ≤ k := by omega
          have h16' : 16 ≤ k := by omega
          have h24' : 24 ≤ k := by omega
          simp [hk8, hk8', hk16', hsub, h8', h16', h24', hk32, ha0, ha1, ha2]
        · have ha3 : b3.toNat.testBit (k - 8 - 8 - 8) = false :=
            testBit_false_of_lt (Nat.lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hk8, hk8', hk16', hk32, ha0, ha1, ha2, ha3]

private theorem byteOrZero_eq_getElem? (full : List UInt8) (i : Nat) :
    LittleEndian.byteOrZero ⟨full.toArray⟩ i = (full[i]?).getD 0 := by
  unfold LittleEndian.byteOrZero
  by_cases hi : i < full.length
  · have hi' : i < (ByteArray.mk full.toArray).size := by simpa [ByteArray.size] using hi
    simp only [hi', ↓reduceDIte, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  · have hi' : ¬ (i < (ByteArray.mk full.toArray).size) := by simpa [ByteArray.size] using hi
    simp only [hi', ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]

private def readWord (bs : List UInt8) : Nat × Nat × List UInt8 :=
  readWordK bs fun w n r => (w, n, r)

private theorem readWordK_eq {α : Type} (bs : List UInt8) (k : Nat → Nat → List UInt8 → α) :
    readWordK bs k = k (readWord bs).1 (readWord bs).2.1 (readWord bs).2.2 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> rfl

private theorem readWord_spec (full : List UInt8) (off : Nat) :
    let r := readWord (full.drop off)
    r.1 < M32 ∧ r.2.1 = min 4 (full.length - off) ∧ r.2.2 = full.drop (off + 4) ∧
    UInt32.ofNat r.1 = LittleEndian.word32 ⟨full.toArray⟩ off := by
  have hb : ∀ x : UInt8, x.toNat < 256 := fun x => x.toBitVec.isLt
  have hget0 : full[off]? = (full.drop off)[0]? := by
    simp
  have hget : ∀ j, full[off + j]? = (full.drop off)[j]? := fun j => (List.getElem?_drop ..).symm
  have hlen : (full.drop off).length = full.length - off := List.length_drop
  have hdrop : (full.drop off).drop 4 = full.drop (off + 4) := List.drop_drop
  unfold LittleEndian.word32
  simp only [byteOrZero_eq_getElem?, hget0, hget 1, hget 2, hget 3]
  rw [← hlen, ← hdrop]
  cases hd : full.drop off with
  | nil =>
    refine ⟨by decide, rfl, rfl, ?_⟩
    simp [readWord, readWordK]
  | cons b0 tl0 =>
    cases tl0 with
    | nil =>
      have h0 := hb b0
      refine ⟨by dsimp only [readWord, readWordK, M32]; omega, rfl, rfl, ?_⟩
      simp [readWord, readWordK]
    | cons b1 tl1 =>
      cases tl1 with
      | nil =>
        have h0 := hb b0; have h1 := hb b1
        refine ⟨by dsimp only [readWord, readWordK, M32]; omega, rfl, rfl, ?_⟩
        simpa [readWord, readWordK] using ui32_pack4 b0 b1 0 0
      | cons b2 tl2 =>
        cases tl2 with
        | nil =>
          have h0 := hb b0; have h1 := hb b1; have h2 := hb b2
          refine ⟨by dsimp only [readWord, readWordK, M32]; omega, rfl, rfl, ?_⟩
          simpa [readWord, readWordK] using ui32_pack4 b0 b1 b2 0
        | cons b3 rest =>
          have h0 := hb b0; have h1 := hb b1; have h2 := hb b2; have h3 := hb b3
          refine ⟨by dsimp only [readWord, readWordK, M32]; omega,
            by simp [readWord, readWordK], rfl, ?_⟩
          simpa [readWord, readWordK] using ui32_pack4 b0 b1 b2 b3

private def readBlock (bs : List UInt8) : NatBlock × Nat × List UInt8 :=
  readBlockK bs fun blk n r => (blk, n, r)

private theorem readBlockK_eq {α : Type} (bs : List UInt8) (k : NatBlock → Nat → List UInt8 → α) :
    readBlockK bs k = k (readBlock bs).1 (readBlock bs).2.1 (readBlock bs).2.2 := by
  unfold readBlock readBlockK
  simp only [readWordK_eq]

private theorem readBlock_spec (full : List UInt8) (bIdx : Nat) :
    let r := readBlock (full.drop (64 * bIdx))
    r.1.isU32 ∧ r.2.1 = min 64 (full.length - 64 * bIdx) ∧
    r.2.2 = full.drop (64 * (bIdx + 1)) ∧
    r.1.toCertiFri = Blake3.bytesBlock ⟨full.toArray⟩ bIdx := by
  have hst : ∀ (off : Nat) (w n : Nat) (rest : List UInt8),
      readWord (full.drop off) = (w, n, rest) →
      w < M32 ∧ n = min 4 (full.length - off) ∧ rest = full.drop (off + 4) ∧
      UInt32.ofNat w = LittleEndian.word32 ⟨full.toArray⟩ off := by
    intro off w n rest h
    have s := readWord_spec full off
    rw [h] at s; exact s
  unfold readBlock readBlockK
  simp only [readWordK_eq]
  rcases h0  : readWord (full.drop (64 * bIdx)) with ⟨w0, n0, r0⟩
  have ⟨u0, l0, d0, e0⟩ := hst _ _ _ _ h0; dsimp only; subst d0
  rcases h1  : readWord (full.drop (64 * bIdx + 4)) with ⟨w1, n1, r1⟩
  have ⟨u1, l1, d1, e1⟩ := hst _ _ _ _ h1; rw [Nat.add_assoc] at d1; dsimp only; subst d1
  rcases h2  : readWord (full.drop (64 * bIdx + 8)) with ⟨w2, n2, r2⟩
  have ⟨u2, l2, d2, e2⟩ := hst _ _ _ _ h2; rw [Nat.add_assoc] at d2; dsimp only; subst d2
  rcases h3  : readWord (full.drop (64 * bIdx + 12)) with ⟨w3, n3, r3⟩
  have ⟨u3, l3, d3, e3⟩ := hst _ _ _ _ h3; rw [Nat.add_assoc] at d3; dsimp only; subst d3
  rcases h4  : readWord (full.drop (64 * bIdx + 16)) with ⟨w4, n4, r4⟩
  have ⟨u4, l4, d4, e4⟩ := hst _ _ _ _ h4; rw [Nat.add_assoc] at d4; dsimp only; subst d4
  rcases h5  : readWord (full.drop (64 * bIdx + 20)) with ⟨w5, n5, r5⟩
  have ⟨u5, l5, d5, e5⟩ := hst _ _ _ _ h5; rw [Nat.add_assoc] at d5; dsimp only; subst d5
  rcases h6  : readWord (full.drop (64 * bIdx + 24)) with ⟨w6, n6, r6⟩
  have ⟨u6, l6, d6, e6⟩ := hst _ _ _ _ h6; rw [Nat.add_assoc] at d6; dsimp only; subst d6
  rcases h7  : readWord (full.drop (64 * bIdx + 28)) with ⟨w7, n7, r7⟩
  have ⟨u7, l7, d7, e7⟩ := hst _ _ _ _ h7; rw [Nat.add_assoc] at d7; dsimp only; subst d7
  rcases h8  : readWord (full.drop (64 * bIdx + 32)) with ⟨w8, n8, r8⟩
  have ⟨u8, l8, d8, e8⟩ := hst _ _ _ _ h8; rw [Nat.add_assoc] at d8; dsimp only; subst d8
  rcases h9  : readWord (full.drop (64 * bIdx + 36)) with ⟨w9, n9, r9⟩
  have ⟨u9, l9, d9, e9⟩ := hst _ _ _ _ h9; rw [Nat.add_assoc] at d9; dsimp only; subst d9
  rcases h10 : readWord (full.drop (64 * bIdx + 40)) with ⟨w10, n10, r10⟩
  have ⟨u10, l10, d10, e10⟩ := hst _ _ _ _ h10; rw [Nat.add_assoc] at d10; dsimp only; subst d10
  rcases h11 : readWord (full.drop (64 * bIdx + 44)) with ⟨w11, n11, r11⟩
  have ⟨u11, l11, d11, e11⟩ := hst _ _ _ _ h11; rw [Nat.add_assoc] at d11; dsimp only; subst d11
  rcases h12 : readWord (full.drop (64 * bIdx + 48)) with ⟨w12, n12, r12⟩
  have ⟨u12, l12, d12, e12⟩ := hst _ _ _ _ h12; rw [Nat.add_assoc] at d12; dsimp only; subst d12
  rcases h13 : readWord (full.drop (64 * bIdx + 52)) with ⟨w13, n13, r13⟩
  have ⟨u13, l13, d13, e13⟩ := hst _ _ _ _ h13; rw [Nat.add_assoc] at d13; dsimp only; subst d13
  rcases h14 : readWord (full.drop (64 * bIdx + 56)) with ⟨w14, n14, r14⟩
  have ⟨u14, l14, d14, e14⟩ := hst _ _ _ _ h14; rw [Nat.add_assoc] at d14; dsimp only; subst d14
  rcases h15 : readWord (full.drop (64 * bIdx + 60)) with ⟨w15, n15, r15⟩
  have ⟨u15, l15, d15, e15⟩ := hst _ _ _ _ h15; rw [Nat.add_assoc] at d15; dsimp only; subst d15
  refine ⟨⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15⟩, ?_, ?_, ?_⟩
  · have h4 : ∀ n m : Nat,
        min 4 (n - m) + min 4 (n - (m + 4)) + min 4 (n - (m + 8)) + min 4 (n - (m + 12)) =
          min 16 (n - m) := by intro n m; omega
    have h16 : ∀ n m : Nat,
        min 16 (n - m) + min 16 (n - (m + 16)) + min 16 (n - (m + 32)) + min 16 (n - (m + 48)) =
          min 64 (n - m) := by intro n m; omega
    have g0 : n0 + n1 + n2 + n3 = min 16 (full.length - 64 * bIdx) := by
      rw [l0, l1, l2, l3]; exact h4 full.length (64 * bIdx)
    have g1 : n4 + n5 + n6 + n7 = min 16 (full.length - (64 * bIdx + 16)) := by
      rw [l4, l5, l6, l7]
      simpa [Nat.add_assoc] using h4 full.length (64 * bIdx + 16)
    have g2 : n8 + n9 + n10 + n11 = min 16 (full.length - (64 * bIdx + 32)) := by
      rw [l8, l9, l10, l11]
      simpa [Nat.add_assoc] using h4 full.length (64 * bIdx + 32)
    have g3 : n12 + n13 + n14 + n15 = min 16 (full.length - (64 * bIdx + 48)) := by
      rw [l12, l13, l14, l15]
      simpa [Nat.add_assoc] using h4 full.length (64 * bIdx + 48)
    have hall : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 + n15 =
        (n0 + n1 + n2 + n3) + (n4 + n5 + n6 + n7) + (n8 + n9 + n10 + n11) + (n12 + n13 + n14 + n15) := by
      omega
    rw [hall, g0, g1, g2, g3]
    exact h16 full.length (64 * bIdx)
  · rfl
  · unfold NatBlock.toCertiFri Blake3.bytesBlock
    dsimp only
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
    rfl

private theorem chainBlocksWith_snoc (flags : UInt32) (block : Nat → Blake3.Block)
    (first : Nat) (counter : UInt64) :
    ∀ (count j : Nat) (cv : Digest),
      Blake3.chainBlocksWith flags block first counter (count + 1) j cv =
        Blake3.compress (Blake3.chainBlocksWith flags block first counter count j cv)
          (block (first + (j + count))) counter 64
          (flags ||| if j + count = 0 then Blake3.flagChunkStart else 0)
  | 0, j, cv => by simp [Blake3.chainBlocksWith]
  | count + 1, j, cv => by
    conv_lhs => rw [Blake3.chainBlocksWith]
    conv_rhs => rw [Blake3.chainBlocksWith]
    have h := chainBlocksWith_snoc flags block first counter count (j + 1)
      (Blake3.compress cv (block (first + j)) counter 64
        (flags ||| if j = 0 then Blake3.flagChunkStart else 0))
    have hidx : j + 1 + count = j + (count + 1) := by omega
    rw [hidx] at h
    exact h

private theorem chainNatAux_spec (full : List UInt8) (dfl chunk : Nat) (hdfl : dfl < M32) :
    ∀ (count j : Nat) (cv cvOut : NatCV) (rest : List UInt8),
      cv.isU32 →
      1024 * chunk + 64 * j ≤ full.length →
      chainNatAux dfl chunk count j cv (full.drop (1024 * chunk + 64 * j)) = some (cvOut, rest) →
      cvOut.isU32 ∧ 1024 * chunk + 64 * (j + count) ≤ full.length ∧
      rest = full.drop (1024 * chunk + 64 * (j + count)) ∧
      cvOut.toDigest = Blake3.chainBlocksWith (UInt32.ofNat dfl) (Blake3.bytesBlock ⟨full.toArray⟩)
        (16 * chunk) chunk.toUInt64 count j cv.toDigest
  | 0, j, cv, cvOut, rest, hcv, hlen, h => by
    simp only [chainNatAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hcv, by simpa using hlen, rfl, rfl⟩
  | count + 1, j, cv, cvOut, rest, hcv, _hlen, h => by
    unfold chainNatAux at h
    rw [readBlockK_eq] at h
    have hidx : 1024 * chunk + 64 * j = 64 * (16 * chunk + j) := by omega
    rw [hidx] at h
    have hrb := readBlock_spec full (16 * chunk + j)
    dsimp only at hrb h
    split at h
    · rename_i h64
      have hlen64 : min 64 (full.length - 64 * (16 * chunk + j)) = 64 := by
        rw [← hrb.2.1]; exact beq_iff_eq.mp h64
      have hfl : (dfl ||| (if j == 0 then 1 else 0)) < M32 := by
        apply nat_or_lt_M32 hdfl; split <;> decide
      have hcomp := compressNat_spec (counter := chunk) hcv hrb.1 (by decide : 64 < M32) hfl
      have hdropEq : (readBlock (full.drop (64 * (16 * chunk + j)))).2.2 =
          full.drop (1024 * chunk + 64 * (j + 1)) := by
        rw [hrb.2.2.1]; congr 1; omega
      rw [hdropEq] at h
      obtain ⟨hU, hLe, hR, hDig⟩ :=
        chainNatAux_spec full dfl chunk hdfl count (j + 1) _ cvOut rest hcomp.1 (by omega) h
      have hflEq : UInt32.ofNat (dfl ||| (if j == 0 then 1 else 0)) =
          UInt32.ofNat dfl ||| (if j = 0 then Blake3.flagChunkStart else 0) := by
        rw [ui32_ofNat_or hdfl (by split <;> decide)]
        by_cases hj : j = 0 <;> simp [hj, Blake3.flagChunkStart]
      refine ⟨hU, by omega, by rwa [show j + 1 + count = j + (count + 1) by omega] at hR, ?_⟩
      have h64u : (64 : UInt32) = UInt32.ofNat 64 := rfl
      rw [Blake3.chainBlocksWith, h64u, ← hrb.2.2.2, ← hflEq, ← hcomp.2]
      exact hDig
    · cases h

private theorem readFullChunk_spec (full : List UInt8) (keyCV : NatCV) (dfl chunk : Nat)
    (hkey : keyCV.isU32) (hdfl : dfl < M32) (hlen0 : 1024 * chunk ≤ full.length)
    {cvOut : NatCV} {rest : List UInt8}
    (h : readFullChunk keyCV dfl chunk (full.drop (1024 * chunk)) = some (cvOut, rest)) :
    cvOut.isU32 ∧ 1024 * (chunk + 1) ≤ full.length ∧
    rest = full.drop (1024 * (chunk + 1)) ∧
    cvOut.toDigest = (Blake3.chunkNodeWith keyCV.toDigest (UInt32.ofNat dfl) full.length
      (Blake3.bytesBlock ⟨full.toArray⟩) chunk).chainingValue := by
  unfold readFullChunk at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨cv15, bs15⟩, hch, h16⟩ := h
  have h15 := chainNatAux_spec full dfl chunk hdfl 15 0 keyCV cv15 bs15 hkey (by simpa using hlen0) (by simpa using hch)
  obtain ⟨hcv15U, hlen15, hbs15, hdig15⟩ := h15
  rw [hbs15, readBlockK_eq] at h16
  have hidx : 1024 * chunk + 64 * (0 + 15) = 64 * (16 * chunk + 15) := by omega
  rw [hidx] at h16
  have hrb := readBlock_spec full (16 * chunk + 15)
  dsimp only at hrb h16
  split at h16
  · rename_i h64
    simp only [Option.some.injEq, Prod.mk.injEq] at h16
    obtain ⟨rfl, rfl⟩ := h16
    have hlen64 : min 64 (full.length - 64 * (16 * chunk + 15)) = 64 := by
      rw [← hrb.2.1]; exact beq_iff_eq.mp h64
    have hfl : (dfl ||| 2) < M32 := nat_or_lt_M32 hdfl (by decide)
    have hcomp := compressNat_spec (counter := chunk) hcv15U hrb.1 (by decide : 64 < M32) hfl
    have hflEq : UInt32.ofNat (dfl ||| 2) = UInt32.ofNat dfl ||| Blake3.flagChunkEnd := by
      rw [ui32_ofNat_or hdfl (by decide : 2 < M32)]; rfl
    refine ⟨hcomp.1, by omega,
      by rw [hrb.2.2.1, show 64 * (16 * chunk + 15 + 1) = 1024 * (chunk + 1) by omega], ?_⟩
    unfold Blake3.chunkNodeWith Blake3.Node.chainingValue
    have hmin : min 1024 (full.length - 1024 * chunk) = 1024 := by omega
    simp only [hmin]
    rw [hcomp.2, hdig15, hrb.2.2.2, hflEq]
    rfl
  · cases h16

private theorem readLastChunkAux_spec (full : List UInt8) (keyCV : NatCV) (dfl chunk : Nat)
    (hkey : keyCV.isU32) (hdfl : dfl < M32) :
    ∀ (fuel j : Nat) (cv : NatCV) (cvOut : NatCV) (rem : Nat),
      j + fuel = 16 →
      cv.isU32 →
      1024 * chunk + 64 * j ≤ full.length →
      cv.toDigest = Blake3.chainBlocksWith (UInt32.ofNat dfl) (Blake3.bytesBlock ⟨full.toArray⟩)
        (16 * chunk) chunk.toUInt64 j 0 keyCV.toDigest →
      readLastChunkAux dfl chunk fuel j cv (full.drop (1024 * chunk + 64 * j)) = some (cvOut, rem) →
      cvOut.isU32 ∧ 1 ≤ rem ∧ rem ≤ 1024 ∧ full.length = 1024 * chunk + rem ∧
      cvOut.toDigest = (Blake3.chunkNodeWith keyCV.toDigest (UInt32.ofNat dfl) full.length
        (Blake3.bytesBlock ⟨full.toArray⟩) chunk).chainingValue
  | 0, _, _, _, _, _, _, _, _, h => by simp [readLastChunkAux] at h
  | fuel + 1, j, cv, cvOut, rem, hsum, hcvU, hlen, hinv, h => by
    unfold readLastChunkAux at h
    rw [readBlockK_eq] at h
    have hidx : 1024 * chunk + 64 * j = 64 * (16 * chunk + j) := by omega
    rw [hidx] at h
    have hrb := readBlock_spec full (16 * chunk + j)
    dsimp only at hrb h
    cases hrest : (readBlock (full.drop (64 * (16 * chunk + j)))).2.2 with
    | nil =>
      rw [hrest] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hnz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hdropNil : full.drop (64 * (16 * chunk + j + 1)) = [] := by
          rw [← hrb.2.2.1]; exact hrest
        have hlenLe : full.length ≤ 64 * (16 * chunk + j + 1) := List.drop_eq_nil_iff.mp hdropNil
        have hblen : (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 =
            full.length - 64 * (16 * chunk + j) := by
          rw [hrb.2.1]; omega
        have hblenPos : 0 < (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 := by
          have : (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 ≠ 0 := by
            intro h0; exact hnz (beq_iff_eq.mpr h0)
          omega
        have hblenLt : (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 < M32 := by
          unfold M32; omega
        have hfl : (dfl ||| (if j == 0 then 3 else 2)) < M32 := by
          apply nat_or_lt_M32 hdfl; split <;> decide
        have hcomp := compressNat_spec (counter := chunk) hcvU hrb.1 hblenLt hfl
        have hremEq : full.length = 1024 * chunk + (64 * j + (readBlock (full.drop (64 * (16 * chunk + j)))).2.1) := by
          omega
        have hrem1 : 1 ≤ 64 * j + (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 := by omega
        have hremLe : 64 * j + (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 ≤ 1024 := by omega
        refine ⟨hcomp.1, hrem1, hremLe, hremEq, ?_⟩
        unfold Blake3.chunkNodeWith Blake3.Node.chainingValue
        have hmin : min 1024 (full.length - 1024 * chunk) =
            64 * j + (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 := by omega
        have hblocks : max 1 ((64 * j + (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 + 63) / 64) =
            j + 1 := by omega
        have hsub : 64 * j + (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 - 64 * j =
            (readBlock (full.drop (64 * (16 * chunk + j)))).2.1 := by omega
        have hflEq : UInt32.ofNat (dfl ||| (if j == 0 then 3 else 2)) =
            UInt32.ofNat dfl ||| (if j + 1 = 1 then Blake3.flagChunkStart ||| Blake3.flagChunkEnd else Blake3.flagChunkEnd) := by
          rw [ui32_ofNat_or hdfl (by split <;> decide)]
          by_cases hj : j = 0
          · subst hj; simp [Blake3.flagChunkStart, Blake3.flagChunkEnd]
          · simp [hj, Blake3.flagChunkEnd]
        simp only [hmin, hblocks, Nat.add_sub_cancel, hsub]
        rw [hcomp.2, hinv, hrb.2.2.2, hflEq]
    | cons b bs' =>
      rw [hrest] at h
      dsimp only at h
      split at h
      · rename_i h64
        have hlen64 : min 64 (full.length - 64 * (16 * chunk + j)) = 64 := by
          rw [← hrb.2.1]; exact beq_iff_eq.mp h64
        have hfl : (dfl ||| (if j == 0 then 1 else 0)) < M32 := by
          apply nat_or_lt_M32 hdfl; split <;> decide
        have hcomp := compressNat_spec (counter := chunk) hcvU hrb.1 (by decide : 64 < M32) hfl
        have hflEq : UInt32.ofNat (dfl ||| (if j == 0 then 1 else 0)) =
            UInt32.ofNat dfl ||| (if j = 0 then Blake3.flagChunkStart else 0) := by
          rw [ui32_ofNat_or hdfl (by split <;> decide)]
          by_cases hj : j = 0 <;> simp [hj, Blake3.flagChunkStart]
        have h64u : UInt32.ofNat 64 = (64 : UInt32) := rfl
        have hinv' : (compressNat cv (readBlock (full.drop (64 * (16 * chunk + j)))).1 chunk 64
            (dfl ||| if j == 0 then 1 else 0)).toDigest =
            Blake3.chainBlocksWith (UInt32.ofNat dfl) (Blake3.bytesBlock ⟨full.toArray⟩)
              (16 * chunk) chunk.toUInt64 (j + 1) 0 keyCV.toDigest := by
          rw [hcomp.2, h64u, hinv, hrb.2.2.2, hflEq]
          simpa [Nat.zero_add] using (chainBlocksWith_snoc (UInt32.ofNat dfl)
            (Blake3.bytesBlock ⟨full.toArray⟩) (16 * chunk) chunk.toUInt64 j 0 keyCV.toDigest).symm
        have hconsEq : b :: bs' = full.drop (1024 * chunk + 64 * (j + 1)) := by
          rw [← hrest, hrb.2.2.1]; congr 1; omega
        rw [hconsEq] at h
        exact readLastChunkAux_spec full keyCV dfl chunk hkey hdfl fuel (j + 1) _ cvOut rem
          (by omega) hcomp.1 (by omega) hinv' h
      · cases h

private theorem parentCV_spec {keyCV l r : NatCV} {dfl : Nat}
    (hkey : keyCV.isU32) (hl : l.isU32) (hr : r.isU32) (hdfl : dfl < M32) :
    (parentCV keyCV dfl l r false).isU32 ∧
    (parentCV keyCV dfl l r false).toDigest =
      (Blake3.parentNodeWith keyCV.toDigest (UInt32.ofNat dfl) l.toDigest r.toDigest).chainingValue ∧
    (parentCV keyCV dfl l r true).toDigest =
      (Blake3.parentNodeWith keyCV.toDigest (UInt32.ofNat dfl) l.toDigest r.toDigest).rootDigest := by
  have hpairU : (NatBlock.pair l r).isU32 := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hl
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hr
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7⟩
  have hfl4 : (dfl ||| 4) < M32 := nat_or_lt_M32 hdfl (by decide)
  have hfl48 : ((dfl ||| 4) ||| 8) < M32 := nat_or_lt_M32 hfl4 (by decide)
  have hcF := compressNat_spec (counter := 0) (blockLen := 64) (flags := dfl ||| 4) hkey hpairU (by decide) hfl4
  have hcT := compressNat_spec (counter := 0) (blockLen := 64) (flags := (dfl ||| 4) ||| 8) hkey hpairU (by decide) hfl48
  have hfEq : UInt32.ofNat (dfl ||| 4) = Blake3.flagParent ||| UInt32.ofNat dfl := by
    rw [ui32_ofNat_or hdfl (by decide : 4 < M32), UInt32.or_comm]; rfl
  have htEq : UInt32.ofNat ((dfl ||| 4) ||| 8) =
      (Blake3.flagParent ||| UInt32.ofNat dfl) ||| Blake3.flagRoot := by
    rw [ui32_ofNat_or hfl4 (by decide : 8 < M32), hfEq]; rfl
  refine ⟨hcF.1, ?_, ?_⟩
  · unfold parentCV Blake3.parentNodeWith Blake3.Node.chainingValue
    simp only [Bool.false_eq_true, ↓reduceIte, hcF.2, hfEq]; rfl
  · unfold parentCV Blake3.parentNodeWith Blake3.Node.rootDigest
    simp only [↓reduceIte, hcT.2, htEq]; rfl

private theorem hash4Chunks_spec {keyCV : NatCV} {dfl : Nat} {bs : List UInt8} {expected : Digest}
    (hkey : keyCV.isU32) (hdfl : dfl < M32)
    (h : hash4Chunks keyCV dfl bs = some expected) :
    Blake3.hashBlocksWith keyCV.toDigest (UInt32.ofNat dfl) bs.length
      (Blake3.bytesBlock ⟨bs.toArray⟩) = expected := by
  unfold hash4Chunks at h
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨c0, r0⟩, h0, ⟨c1, r1⟩, h1, ⟨c2, r2⟩, h2, ⟨c3, rem⟩, h3, rfl⟩ := h
  have s0 := readFullChunk_spec bs keyCV dfl 0 hkey hdfl (by omega) (by simpa using h0)
  rw [s0.2.2.1] at h1
  have s1 := readFullChunk_spec bs keyCV dfl 1 hkey hdfl s0.2.1 h1
  rw [s1.2.2.1] at h2
  have s2 := readFullChunk_spec bs keyCV dfl 2 hkey hdfl s1.2.1 h2
  rw [s2.2.2.1] at h3
  have s3 := readLastChunkAux_spec bs keyCV dfl 3 hkey hdfl 16 0 keyCV c3 rem rfl hkey
    (by simpa using s2.2.1) rfl (by simpa using h3)
  have hp01 := parentCV_spec hkey s0.1 s1.1 hdfl
  have hp23 := parentCV_spec hkey s2.1 s3.1 hdfl
  have hpRoot := parentCV_spec hkey hp01.1 hp23.1 hdfl
  have hchunks : max 1 ((bs.length + 1023) / 1024) = 4 := by
    have := s3.2.1; have := s3.2.2.1; have := s3.2.2.2.1; omega
  unfold Blake3.hashBlocksWith Blake3.rootNodeWith
  simp only [hchunks, Blake3.pushChunksWith, Blake3.pushChunkWith, Blake3.finishNodeWith,
    Nat.reduceMod, ↓reduceIte, Nat.zero_add, Nat.reduceAdd,
    Nat.reduceSub, Nat.mod_self, Nat.one_ne_zero]
  rw [hpRoot.2.2, hp01.2.1, hp23.2.1, s0.2.2.2, s1.2.2.2, s2.2.2.2, s3.2.2.2.2]

private theorem hash7Chunks_spec {keyCV : NatCV} {dfl : Nat} {bs : List UInt8} {expected : Digest}
    (hkey : keyCV.isU32) (hdfl : dfl < M32)
    (h : hash7Chunks keyCV dfl bs = some expected) :
    Blake3.hashBlocksWith keyCV.toDigest (UInt32.ofNat dfl) bs.length
      (Blake3.bytesBlock ⟨bs.toArray⟩) = expected := by
  unfold hash7Chunks at h
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨c0, r0⟩, h0, ⟨c1, r1⟩, h1, ⟨c2, r2⟩, h2, ⟨c3, r3⟩, h3,
          ⟨c4, r4⟩, h4, ⟨c5, r5⟩, h5, ⟨c6, rem⟩, h6, rfl⟩ := h
  have s0 := readFullChunk_spec bs keyCV dfl 0 hkey hdfl (by omega) (by simpa using h0)
  rw [s0.2.2.1] at h1
  have s1 := readFullChunk_spec bs keyCV dfl 1 hkey hdfl s0.2.1 h1
  rw [s1.2.2.1] at h2
  have s2 := readFullChunk_spec bs keyCV dfl 2 hkey hdfl s1.2.1 h2
  rw [s2.2.2.1] at h3
  have s3 := readFullChunk_spec bs keyCV dfl 3 hkey hdfl s2.2.1 h3
  rw [s3.2.2.1] at h4
  have s4 := readFullChunk_spec bs keyCV dfl 4 hkey hdfl s3.2.1 h4
  rw [s4.2.2.1] at h5
  have s5 := readFullChunk_spec bs keyCV dfl 5 hkey hdfl s4.2.1 h5
  rw [s5.2.2.1] at h6
  have s6 := readLastChunkAux_spec bs keyCV dfl 6 hkey hdfl 16 0 keyCV c6 rem rfl hkey
    (by simpa using s5.2.1) rfl (by simpa using h6)
  have hp01 := parentCV_spec hkey s0.1 s1.1 hdfl
  have hp23 := parentCV_spec hkey s2.1 s3.1 hdfl
  have hp0123 := parentCV_spec hkey hp01.1 hp23.1 hdfl
  have hp45 := parentCV_spec hkey s4.1 s5.1 hdfl
  have hp456 := parentCV_spec hkey hp45.1 s6.1 hdfl
  have hpRoot := parentCV_spec hkey hp0123.1 hp456.1 hdfl
  have hchunks : max 1 ((bs.length + 1023) / 1024) = 7 := by
    have := s6.2.1; have := s6.2.2.1; have := s6.2.2.2.1; omega
  unfold Blake3.hashBlocksWith Blake3.rootNodeWith
  simp only [hchunks, Blake3.pushChunksWith, Blake3.pushChunkWith, Blake3.finishNodeWith,
    Nat.reduceMod, ↓reduceIte, Nat.reduceDiv, Nat.zero_add, Nat.reduceAdd,
    Nat.reduceSub, Nat.mod_self, Nat.one_ne_zero]
  rw [hpRoot.2.2, hp0123.2.1, hp456.2.1, hp01.2.1, hp23.2.1, hp45.2.1,
      s0.2.2.2, s1.2.2.2, s2.2.2.2, s3.2.2.2, s4.2.2.2, s5.2.2.2, s6.2.2.2.2]

private theorem blake3_hash_eq_hashBlocksWith (bytes : ByteArray) :
    Blake3.hash bytes = Blake3.hashBlocksWith Blake3.iv 0 bytes.size (Blake3.bytesBlock bytes) := by
  have hpar : ∀ a b, Blake3.parentNode a b = Blake3.parentNodeWith Blake3.iv 0 a b := fun a b => by
    unfold Blake3.parentNode Blake3.parentNodeWith; simp
  have hchain : ∀ block first counter count j cv,
      Blake3.chainBlocks block first counter count j cv =
        Blake3.chainBlocksWith 0 block first counter count j cv := by
    intro block first counter count
    induction count with
    | zero => intro _ _; rfl
    | succ count ih =>
      intro j cv
      unfold Blake3.chainBlocks Blake3.chainBlocksWith
      have h0 : (0 : UInt32) ||| (if j = 0 then Blake3.flagChunkStart else 0) =
          (if j = 0 then Blake3.flagChunkStart else 0) := by
        split <;> decide
      rw [h0]; exact ih (j + 1) _
  have hchunk : ∀ len block c,
      Blake3.chunkNode len block c = Blake3.chunkNodeWith Blake3.iv 0 len block c := by
    intro len block c
    unfold Blake3.chunkNode Blake3.chunkNodeWith
    have h0 : (0 : UInt32) ||| (if max 1 ((min 1024 (len - 1024 * c) + 63) / 64) = 1
        then Blake3.flagChunkStart ||| Blake3.flagChunkEnd else Blake3.flagChunkEnd) =
        (if max 1 ((min 1024 (len - 1024 * c) + 63) / 64) = 1
        then Blake3.flagChunkStart ||| Blake3.flagChunkEnd else Blake3.flagChunkEnd) := by
      split <;> decide
    dsimp only
    rw [hchain, h0]
  have hpush1 : ∀ stack cv total,
      Blake3.pushChunk stack cv total = Blake3.pushChunkWith Blake3.iv 0 stack cv total := by
    intro stack
    induction stack with
    | nil => intro _ _; rfl
    | cons top st ih =>
      intro cv total
      unfold Blake3.pushChunk Blake3.pushChunkWith
      split
      · rw [hpar]; exact ih _ _
      · rfl
  have hpush : ∀ len block count c stack,
      Blake3.pushChunks len block count c stack =
        Blake3.pushChunksWith Blake3.iv 0 len block count c stack := by
    intro len block count
    induction count with
    | zero => intro _ _; rfl
    | succ count ih =>
      intro c stack
      unfold Blake3.pushChunks Blake3.pushChunksWith
      rw [hchunk, hpush1]; exact ih (c + 1) _
  have hfin : ∀ stack node,
      Blake3.finish stack node = (Blake3.finishNodeWith Blake3.iv 0 stack node).rootDigest := by
    intro stack
    induction stack with
    | nil => intro _; rfl
    | cons top st ih =>
      intro node
      unfold Blake3.finish Blake3.finishNodeWith
      rw [hpar]; exact ih _
  unfold Blake3.hash Blake3.hashBlocks Blake3.hashBlocksWith Blake3.rootNodeWith
  rw [hfin, hpush, hchunk]

private theorem blake3_hash_of_hash4Chunks {bs : List UInt8} {expected : Digest}
    (h : hash4Chunks ivNat 0 bs = some expected) :
    Blake3.hash ⟨bs.toArray⟩ = expected := by
  rw [blake3_hash_eq_hashBlocksWith]
  have hiv : ivNat.isU32 := by
    unfold ivNat NatCV.isU32 M32; decide
  have h1 := hash4Chunks_spec hiv (by decide : 0 < M32) h
  simpa [ivNat, NatCV.toDigest, Blake3.iv, ByteArray.size] using h1

private theorem vkDigestOf_of_hash7Chunks {cs : Array KeyCircuit} {um : Array Nat}
    {expected : Digest}
    (h : hash7Chunks v6VkNat 64 (vkDigestPreimage cs um) = some expected) :
    vkDigestOf cs um = expected := by
  have hk : v6VkNat.isU32 := by
    unfold v6VkNat NatCV.isU32 M32; decide
  have h1 := hash7Chunks_spec hk (by decide : 64 < M32) h
  simpa [vkDigestOf, Blake3Domain.hash, Blake3Domain.keyWords, Blake3Domain.domainFlags,
    Blake3.flagDeriveKeyMaterial, v6VkKey, v6VkNat, NatCV.toDigest, ByteArray.size] using h1

private theorem vkDigestOfZk_of_hash7Chunks {cs : Array KeyCircuit} {um : Array Nat}
    {expected : Digest}
    (h : hash7Chunks v6ZkVkNat 64 (vkDigestPreimage cs um) = some expected) :
    vkDigestOfZk cs um = expected := by
  have hk : v6ZkVkNat.isU32 := by
    unfold v6ZkVkNat NatCV.isU32 M32; decide
  have h1 := hash7Chunks_spec hk (by decide : 64 < M32) h
  simpa [vkDigestOfZk, Blake3Domain.hash, Blake3Domain.keyWords, Blake3Domain.domainFlags,
    Blake3.flagDeriveKeyMaterial, v6ZkVkKey, v6ZkVkNat, NatCV.toDigest, ByteArray.size] using h1

end FlatNatBlake3

/-! ## Engine 2: `noIsTransition` Structural Degree, `quotientFits`, `numericOk`, `numericOkZk` -/

section NoTransitionStructural

private def nodeIsNotTransition : Node Goldilocks → Bool
  | .isTransition => false
  | _ => true

private def nodeIsBasicPlain : Node Goldilocks → Bool
  | .pub _ | .isFirstRow | .isLastRow | .isTransition => false
  | .var col => col.source != .stage2
  | _ => true

private theorem nodeIsNotTransition_of_basicPlain {nd : Node Goldilocks}
    (h : nodeIsBasicPlain nd = true) : nodeIsNotTransition nd = true := by
  cases nd <;> simp [nodeIsBasicPlain, nodeIsNotTransition] at h ⊢

private def listGetD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD d xs n

private theorem listGetD_eq_getElem? {α : Type} (d : α) :
    ∀ (xs : List α) (i : Nat), i < xs.length → xs[i]? = some (listGetD d xs i)
  | [], _, hi => by simp at hi
  | x :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => listGetD_eq_getElem? d xs i (by simp at hi; omega)

private theorem reverse_getElem?_eq_listGetD {α : Type} (d : α) (rev : List α) {a : Nat}
    (ha : a < rev.length) :
    rev.reverse[a]? = some (listGetD d rev (rev.length - 1 - a)) := by
  rw [List.getElem?_reverse (by omega)]
  exact listGetD_eq_getElem? d rev (rev.length - 1 - a) (by omega)

private def recomputeDegsRev : List (Node Goldilocks) → Nat → List Nat → Option (List Nat)
  | [], _, rev => some rev
  | nd :: rest, len, rev =>
    match nd with
    | .const _ | .pub _ | .isTransition => recomputeDegsRev rest (len + 1) (0 :: rev)
    | .var _ | .isFirstRow | .isLastRow => recomputeDegsRev rest (len + 1) (1 :: rev)
    | .add a b | .sub a b =>
      if a < len && b < len then
        let da := listGetD 0 rev (len - 1 - a)
        let db := listGetD 0 rev (len - 1 - b)
        recomputeDegsRev rest (len + 1) (max da db :: rev)
      else none
    | .mul a b =>
      if a < len && b < len then
        let da := listGetD 0 rev (len - 1 - a)
        let db := listGetD 0 rev (len - 1 - b)
        if da + db ≤ maxNodeDegree then recomputeDegsRev rest (len + 1) ((da + db) :: rev)
        else none
      else none
    | .neg a =>
      if a < len then
        let da := listGetD 0 rev (len - 1 - a)
        recomputeDegsRev rest (len + 1) (da :: rev)
      else none

private theorem recomputeDegsRev_spec :
    ∀ (ns : List (Node Goldilocks)) (rev out : List Nat),
      recomputeDegsRev ns rev.length rev = some out →
      ns.foldlM (init := Array.mk rev.reverse) (fun (degs : Array Nat) nd => do
        let d ← match nd with
          | .const _ | .pub _ | .isTransition => some 0
          | .var _ | .isFirstRow | .isLastRow => some 1
          | .add a b | .sub a b => do
            let da ← degs[a]?
            let db ← degs[b]?
            some (max da db)
          | .mul a b => do
            let da ← degs[a]?
            let db ← degs[b]?
            if da + db ≤ maxNodeDegree then some (da + db) else none
          | .neg a => degs[a]?
        some (degs.push d)) = some (Array.mk out.reverse)
  | [], rev, out, h => by
    simp only [recomputeDegsRev, Option.some.injEq] at h
    subst h; rfl
  | nd :: rest, rev, out, h => by
    have hpush : ∀ (d : Nat), (Array.mk rev.reverse).push d = Array.mk (d :: rev).reverse := fun d => by
      apply Array.ext'; simp [List.reverse_cons]
    have hget : ∀ {a : Nat}, a < rev.length →
        (Array.mk rev.reverse)[a]? = some (listGetD 0 rev (rev.length - 1 - a)) := fun ha => by
      simpa using reverse_getElem?_eq_listGetD 0 rev ha
    cases nd with
    | const _ =>
      simp only [recomputeDegsRev] at h
      simp only [List.foldlM_cons, bind, Option.bind_some, hpush]
      exact recomputeDegsRev_spec rest (0 :: rev) out h
    | pub _ =>
      simp only [recomputeDegsRev] at h
      simp only [List.foldlM_cons, bind, Option.bind_some, hpush]
      exact recomputeDegsRev_spec rest (0 :: rev) out h
    | isTransition =>
      simp only [recomputeDegsRev] at h
      simp only [List.foldlM_cons, bind, Option.bind_some, hpush]
      exact recomputeDegsRev_spec rest (0 :: rev) out h
    | var _ =>
      simp only [recomputeDegsRev] at h
      simp only [List.foldlM_cons, bind, Option.bind_some, hpush]
      exact recomputeDegsRev_spec rest (1 :: rev) out h
    | isFirstRow =>
      simp only [recomputeDegsRev] at h
      simp only [List.foldlM_cons, bind, Option.bind_some, hpush]
      exact recomputeDegsRev_spec rest (1 :: rev) out h
    | isLastRow =>
      simp only [recomputeDegsRev] at h
      simp only [List.foldlM_cons, bind, Option.bind_some, hpush]
      exact recomputeDegsRev_spec rest (1 :: rev) out h
    | add a b =>
      simp only [recomputeDegsRev] at h
      split at h
      · rename_i hab
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
        simp only [List.foldlM_cons, bind, Option.bind, hget hab.1, hget hab.2, hpush]
        exact recomputeDegsRev_spec rest (_ :: rev) out h
      · cases h
    | sub a b =>
      simp only [recomputeDegsRev] at h
      split at h
      · rename_i hab
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
        simp only [List.foldlM_cons, bind, Option.bind, hget hab.1, hget hab.2, hpush]
        exact recomputeDegsRev_spec rest (_ :: rev) out h
      · cases h
    | mul a b =>
      simp only [recomputeDegsRev] at h
      split at h
      · rename_i hab
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
        split at h
        · rename_i hle
          simp only [List.foldlM_cons, bind, Option.bind, hget hab.1, hget hab.2, hle, ↓reduceIte, hpush]
          exact recomputeDegsRev_spec rest (_ :: rev) out h
        · cases h
      · cases h
    | neg a =>
      simp only [recomputeDegsRev] at h
      split at h
      · rename_i ha
        simp only [List.foldlM_cons, bind, Option.bind, hget ha, hpush]
        exact recomputeDegsRev_spec rest (_ :: rev) out h
      · cases h

private theorem recomputeDegrees?_of_rev {nodes : Array (Node Goldilocks)} {degs : Array Nat}
    (h : recomputeDegsRev nodes.toList 0 [] = some degs.toList.reverse) :
    recomputeDegrees? nodes = some degs := by
  unfold recomputeDegrees?
  rw [← Array.foldlM_toList]
  have h1 := recomputeDegsRev_spec nodes.toList [] degs.toList.reverse h
  rw [List.reverse_reverse, List.reverse_nil] at h1
  exact h1

private theorem contextsOk_of_allBasicPlain {c : KeyCircuit}
    (hplain : c.graph.nodes.toList.all nodeIsBasicPlain = true) :
    c.contextsOk = true := by
  have hall : ∀ (i : Nat) (nd : Node Goldilocks), c.graph.nodes[i]? = some nd →
      nodeIsBasicPlain nd = true := by
    intro i nd hi
    have hmem : nd ∈ c.graph.nodes.toList := by
      have : i < c.graph.nodes.size := by
        by_contra hge
        rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
        cases hi
      rw [Array.getElem?_eq_getElem this] at hi
      cases hi
      exact Array.getElem_mem_toList this
    exact List.all_eq_true.mp hplain nd hmem
  have hloop1 : ∀ (xs : List Nat),
      ForIn.forIn (m := Id) xs ((none : Option Bool), ()) (fun id _ =>
        match c.graph.nodes[id]? with
        | some (Node.pub _) => pure (ForInStep.done (some false, ()))
        | some Node.isFirstRow => pure (ForInStep.done (some false, ()))
        | some Node.isLastRow => pure (ForInStep.done (some false, ()))
        | some Node.isTransition => pure (ForInStep.done (some false, ()))
        | some (Node.var col) =>
          if (col.source == Source.stage2) = true then pure (ForInStep.done (some false, ()))
          else pure (ForInStep.yield (none, ()))
        | _ => pure (ForInStep.yield (none, ()))) = (none, ()) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons]
      cases hx : c.graph.nodes[x]? with
      | none => exact ih
      | some nd =>
        have hp := hall x nd hx
        cases nd with
        | pub _ | isFirstRow | isLastRow | isTransition => simp [nodeIsBasicPlain] at hp
        | var col =>
          have hne : (col.source == Source.stage2) = false := by
            simp only [nodeIsBasicPlain, bne_iff_ne] at hp
            exact beq_false_of_ne hp
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih
        | const _ | add _ _ | sub _ _ | mul _ _ | neg _ => exact ih
  have hloop2 : ∀ (xs : List Nat) (reached : Array Bool),
      (ForIn.forIn (m := Id) xs ((none : Option Bool), reached) fun i __s =>
        if __s.2.getD (c.graph.nodes.size - 1 - i) false = true then
          match c.graph.nodes[c.graph.nodes.size - 1 - i]? with
          | some (Node.var col) =>
            if (col.source == Source.stage2) = true then pure (ForInStep.done (some false, __s.2))
            else pure (ForInStep.yield (none, __s.2))
          | some (Node.add a b) => pure (ForInStep.yield (none, (__s.2.set! a true).set! b true))
          | some (Node.sub a b) => pure (ForInStep.yield (none, (__s.2.set! a true).set! b true))
          | some (Node.mul a b) => pure (ForInStep.yield (none, (__s.2.set! a true).set! b true))
          | some (Node.neg a) => pure (ForInStep.yield (none, __s.2.set! a true))
          | _ => pure (ForInStep.yield (none, __s.2))
        else pure (ForInStep.yield (none, __s.2))).1 = none := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro reached
      rw [List.forIn_cons]
      by_cases hr : reached.getD (c.graph.nodes.size - 1 - x) false = true
      · simp only [hr, ↓reduceIte]
        cases hx : c.graph.nodes[c.graph.nodes.size - 1 - x]? with
        | none => exact ih reached
        | some nd =>
          have hp := hall _ nd hx
          cases nd with
          | var col =>
            have hne : (col.source == Source.stage2) = false := by
              simp only [nodeIsBasicPlain, bne_iff_ne] at hp
              exact beq_false_of_ne hp
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact ih reached
          | add a b => exact ih ((reached.set! a true).set! b true)
          | sub a b => exact ih ((reached.set! a true).set! b true)
          | mul a b => exact ih ((reached.set! a true).set! b true)
          | neg a => exact ih (reached.set! a true)
          | const _ | pub _ | isFirstRow | isLastRow | isTransition => exact ih reached
      · simp only [hr]
        exact ih reached
  unfold KeyCircuit.contextsOk
  dsimp only [bind, pure, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  erw [hloop1]
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  erw [hloop2]

private theorem array_all_iff_toList {α : Type} (arr : Array α) (p : α → Bool) :
    arr.all p = true ↔ ∀ x ∈ arr.toList, p x = true := by
  rw [Array.all_eq_true_iff_forall_mem]
  exact ⟨fun h x hx => h x (Array.mem_toList_iff.mp hx),
         fun h x hx => h x (Array.mem_toList_iff.mpr hx)⟩

private theorem max_mul_right (a b c : Nat) : max (a * c) (b * c) = max a b * c := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_right c h)]
  · have h' : b ≤ a := Nat.le_of_not_ge h
    rw [Nat.max_eq_left h', Nat.max_eq_left (Nat.mul_le_mul_right c h')]

private theorem sweepDeg_le_recompute_of_noIsTransition
    {nodes : Array (Node Goldilocks)} {degs : Array Nat}
    (hno : nodes.all nodeIsNotTransition = true)
    (hrec : recomputeDegrees? nodes = some degs)
    {dcol dsel : Nat} (hdsel : dsel ≤ dcol) :
    (Admissible.sweepDeg dcol dsel nodes).size = nodes.size ∧
    degs.size = nodes.size ∧
    ∀ j, (Admissible.sweepDeg dcol dsel nodes).getD j 0 ≤ degs.getD j 0 * dcol := by
  have hnoL : ∀ nd ∈ nodes.toList, nodeIsNotTransition nd = true :=
    (array_all_iff_toList nodes nodeIsNotTransition).mp hno
  unfold recomputeDegrees? at hrec
  rw [← Array.foldlM_toList] at hrec
  unfold Admissible.sweepDeg
  rw [← Array.foldl_toList]
  have hgen : ∀ (ns : List (Node Goldilocks)) (accS accD : Array Nat) (degsOut : Array Nat),
      (∀ nd ∈ ns, nodeIsNotTransition nd = true) →
      accS.size = accD.size →
      (∀ j, accS.getD j 0 ≤ accD.getD j 0 * dcol) →
      ns.foldlM (init := accD) (fun degs nd => do
        let d ← match nd with
          | .const _ | .pub _ | .isTransition => some 0
          | .var _ | .isFirstRow | .isLastRow => some 1
          | .add a b | .sub a b => do
            let da ← degs[a]?
            let db ← degs[b]?
            some (max da db)
          | .mul a b => do
            let da ← degs[a]?
            let db ← degs[b]?
            if da + db ≤ maxNodeDegree then some (da + db) else none
          | .neg a => degs[a]?
        some (degs.push d)) = some degsOut →
      (ns.foldl (fun buf nd => buf.push (Admissible.nodeDeg dcol dsel buf nd)) accS).size =
        accS.size + ns.length ∧
      degsOut.size = accD.size + ns.length ∧
      ∀ j, (ns.foldl (fun buf nd => buf.push (Admissible.nodeDeg dcol dsel buf nd)) accS).getD j 0 ≤
        degsOut.getD j 0 * dcol := by
    intro ns
    induction ns with
    | nil =>
      intro accS accD degsOut _ hsz hle hfold
      simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
      subst hfold
      exact ⟨by simp, by simp, hle⟩
    | cons nd rest ih =>
      intro accS accD degsOut hno' hsz hle hfold
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hfold
      obtain ⟨accD1, hstep, hrest⟩ := hfold
      have hndNo : nodeIsNotTransition nd = true := hno' nd (List.mem_cons_self ..)
      have hstepSpec : ∃ d, accD1 = accD.push d ∧
          Admissible.nodeDeg dcol dsel accS nd ≤ d * dcol := by
        cases nd with
        | const _ =>
          simp only [Option.bind_some, Option.some.injEq] at hstep
          exact ⟨0, hstep.symm, by simp [Admissible.nodeDeg]⟩
        | pub _ =>
          simp only [Option.bind_some, Option.some.injEq] at hstep
          exact ⟨0, hstep.symm, by simp [Admissible.nodeDeg]⟩
        | isTransition =>
          simp [nodeIsNotTransition] at hndNo
        | var _ =>
          simp only [Option.bind_some, Option.some.injEq] at hstep
          exact ⟨1, hstep.symm, by simp [Admissible.nodeDeg]⟩
        | isFirstRow =>
          simp only [Option.bind_some, Option.some.injEq] at hstep
          exact ⟨1, hstep.symm, by simpa [Admissible.nodeDeg] using hdsel⟩
        | isLastRow =>
          simp only [Option.bind_some, Option.some.injEq] at hstep
          exact ⟨1, hstep.symm, by simpa [Admissible.nodeDeg] using hdsel⟩
        | add a b =>
          cases ha : accD[a]? with
          | none => simp [ha] at hstep
          | some da =>
            cases hb : accD[b]? with
            | none => simp [ha, hb] at hstep
            | some db =>
              simp only [ha, hb, Option.bind_some, Option.some.injEq] at hstep
              have hda : accD.getD a 0 = da := by rw [Array.getD_eq_getD_getElem?, ha]; rfl
              have hdb : accD.getD b 0 = db := by rw [Array.getD_eq_getD_getElem?, hb]; rfl
              refine ⟨max da db, hstep.symm, ?_⟩
              have h1 := hle a; rw [hda] at h1
              have h2 := hle b; rw [hdb] at h2
              unfold Admissible.nodeDeg
              rw [← max_mul_right]
              exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩
        | sub a b =>
          cases ha : accD[a]? with
          | none => simp [ha] at hstep
          | some da =>
            cases hb : accD[b]? with
            | none => simp [ha, hb] at hstep
            | some db =>
              simp only [ha, hb, Option.bind_some, Option.some.injEq] at hstep
              have hda : accD.getD a 0 = da := by rw [Array.getD_eq_getD_getElem?, ha]; rfl
              have hdb : accD.getD b 0 = db := by rw [Array.getD_eq_getD_getElem?, hb]; rfl
              refine ⟨max da db, hstep.symm, ?_⟩
              have h1 := hle a; rw [hda] at h1
              have h2 := hle b; rw [hdb] at h2
              unfold Admissible.nodeDeg
              rw [← max_mul_right]
              exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩
        | mul a b =>
          cases ha : accD[a]? with
          | none => simp [ha] at hstep
          | some da =>
            cases hb : accD[b]? with
            | none => simp [ha, hb] at hstep
            | some db =>
              simp only [ha, hb, Option.bind_some] at hstep
              split at hstep
              · simp only [Option.some.injEq] at hstep
                have hda : accD.getD a 0 = da := by rw [Array.getD_eq_getD_getElem?, ha]; rfl
                have hdb : accD.getD b 0 = db := by rw [Array.getD_eq_getD_getElem?, hb]; rfl
                refine ⟨da + db, hstep.symm, ?_⟩
                have h1 := hle a; rw [hda] at h1
                have h2 := hle b; rw [hdb] at h2
                unfold Admissible.nodeDeg
                rw [Nat.add_mul]
                exact Nat.add_le_add h1 h2
              · simp at hstep
        | neg a =>
          cases ha : accD[a]? with
          | none => simp [ha] at hstep
          | some da =>
            simp only [ha, Option.bind_some, Option.some.injEq] at hstep
            have hda : accD.getD a 0 = da := by rw [Array.getD_eq_getD_getElem?, ha]; rfl
            refine ⟨da, hstep.symm, ?_⟩
            have h1 := hle a; rwa [hda] at h1
      obtain ⟨d, rfl, hdle⟩ := hstepSpec
      have hle1 : ∀ j, (accS.push (Admissible.nodeDeg dcol dsel accS nd)).getD j 0 ≤
          (accD.push d).getD j 0 * dcol := by
        intro j
        by_cases hj : j < accS.size
        · have hjD : j < accD.size := by omega
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hj,
            Array.getElem?_push_lt hjD]
          simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj,
            Array.getElem?_eq_getElem hjD] using hle j
        · by_cases hjeq : j = accS.size
          · subst hjeq
            have h1 : (accS.push (Admissible.nodeDeg dcol dsel accS nd))[accS.size]? =
                some (Admissible.nodeDeg dcol dsel accS nd) := Array.getElem?_push_size
            have h2 : (accD.push d)[accS.size]? = some d := by
              rw [hsz]; exact Array.getElem?_push_size
            simp only [Array.getD_eq_getD_getElem?, h1, h2, Option.getD_some]
            exact hdle
          · have hgtS : ¬ (j < (accS.push (Admissible.nodeDeg dcol dsel accS nd)).size) := by
              simp; omega
            simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hgtS)]
      obtain ⟨h1, h2, h3⟩ := ih (accS.push _) (accD.push d) degsOut
        (fun x hx => hno' x (List.mem_cons_of_mem _ hx)) (by simp [hsz]) hle1 hrest
      refine ⟨by simpa [List.foldl_cons, Array.size_push, List.length_cons, Nat.add_assoc, Nat.add_comm] using h1,
              by simpa [Array.size_push, List.length_cons, Nat.add_assoc, Nat.add_comm] using h2,
              by simpa [List.foldl_cons] using h3⟩
  obtain ⟨h1, h2, h3⟩ := hgen nodes.toList #[] #[] degs hnoL rfl (fun _ => by simp) hrec
  exact ⟨by simpa using h1, by simpa using h2, h3⟩

private def lookupGroupFitsDegs (degs : Array Nat) (cap : Nat) (group : Array Lookup) : Bool :=
  let s := ((List.range group.size).map fun j => Model.lookupArgDeg degs (group.getD j default)).sum
  decide (s + 1 ≤ cap) &&
    (List.range group.size).all fun j =>
      decide (degs.getD (group.getD j default).multiplicity 0 +
        (s - Model.lookupArgDeg degs (group.getD j default)) ≤ cap)

private def quotientFitsDegs (g : Graph Goldilocks) (degs : Array Nat)
    (qDeg groupSize : Nat) : Bool :=
  let cap := qDeg + 1
  let size := max groupSize 1
  g.zeros.all (fun z => decide (degs.getD z 0 ≤ cap)) &&
    (List.range (lookupGroups g.lookups.size groupSize)).all fun j =>
      lookupGroupFitsDegs degs cap (g.lookups.extract (j * size) ((j + 1) * size))

private theorem lookupArgDeg_le {d1 d2 : Array Nat} {c : Nat}
    (h : ∀ j, d1.getD j 0 ≤ d2.getD j 0 * c) (l : Lookup) :
    Model.lookupArgDeg d1 l ≤ Model.lookupArgDeg d2 l * c := by
  unfold Model.lookupArgDeg
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hgen : ∀ (xs : List Nat) (a1 a2 : Nat), a1 ≤ a2 * c →
      xs.foldl (fun acc a => max acc (d1.getD a 0)) a1 ≤
        xs.foldl (fun acc a => max acc (d2.getD a 0)) a2 * c := by
    intro xs
    induction xs with
    | nil => intro a1 a2 ha; exact ha
    | cons x xs ih =>
      intro a1 a2 ha
      simp only [List.foldl_cons]
      apply ih
      rw [← max_mul_right]
      exact Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left _ _),
        Nat.le_trans (h x) (Nat.le_max_right _ _)⟩
  exact hgen l.args.toList 0 0 (by simp)

private theorem range_sum_le {n c : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i * c) :
    ((List.range n).map f).sum ≤ ((List.range n).map g).sum * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Nat.add_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (Nat.lt_succ_self n))

private theorem range_sum_sub_le {n c : Nat} {f g : Nat → Nat}
    (h : ∀ i < n, f i ≤ g i * c) {j : Nat} (hj : j < n) :
    ((List.range n).map f).sum - f j ≤ (((List.range n).map g).sum - g j) * c := by
  have hmem : ∀ (k : Nat) (hk : k < n) (φ : Nat → Nat),
      φ k ≤ ((List.range n).map φ).sum := by
    intro k hk φ
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  -- Split `List.range n` at `j`: `range n = range j ++ [j] ++ (range (n - j - 1)).map (· + j + 1)`
  have hsplit : ∀ (φ : Nat → Nat),
      ((List.range n).map φ).sum =
        ((List.range j).map φ).sum + φ j +
        ((List.range (n - j - 1)).map fun t => φ (j + 1 + t)).sum := by
    intro φ
    have hr : List.range n =
        List.range j ++ [j] ++ (List.range (n - j - 1)).map (fun t => j + 1 + t) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.length_range] at hi1
        simp only [List.getElem_range]
        by_cases h1 : i < j
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp
        · by_cases h2 : i = j
          · subst h2
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_range, List.length_singleton,
              List.getElem_map, List.getElem_range]
            omega
    rw [hr, List.map_append, List.map_append, List.map_singleton, List.map_map,
        List.sum_append, List.sum_append, List.sum_singleton]
    rfl
  rw [hsplit f, hsplit g]
  have hL := range_sum_le (n := j) (f := f) (g := g) (c := c) (fun i hi => h i (by omega))
  have hR := range_sum_le (n := n - j - 1) (f := fun t => f (j + 1 + t))
    (g := fun t => g (j + 1 + t)) (c := c) (fun t ht => h (j + 1 + t) (by omega))
  have hsubF : ((List.range j).map f).sum + f j +
      ((List.range (n - j - 1)).map fun t => f (j + 1 + t)).sum - f j =
      ((List.range j).map f).sum + ((List.range (n - j - 1)).map fun t => f (j + 1 + t)).sum := by omega
  have hsubG : ((List.range j).map g).sum + g j +
      ((List.range (n - j - 1)).map fun t => g (j + 1 + t)).sum - g j =
      ((List.range j).map g).sum + ((List.range (n - j - 1)).map fun t => g (j + 1 + t)).sum := by omega
  rw [hsubF, hsubG, Nat.add_mul]
  exact Nat.add_le_add hL hR

private theorem quotientFits_of_noIsTransition {g : Graph Goldilocks} {degs : Array Nat}
    {qDeg groupSize maxLog : Nat}
    (hno : g.nodes.all nodeIsNotTransition = true)
    (hrec : recomputeDegrees? g.nodes = some degs)
    (hfit : quotientFitsDegs g degs qDeg groupSize = true) :
    g.quotientFits qDeg groupSize maxLog = true := by
  unfold quotientFitsDegs at hfit
  simp only [Bool.and_eq_true] at hfit
  obtain ⟨hzs, hgrps⟩ := hfit
  unfold Graph.quotientFits
  rw [List.all_eq_true]
  intro k _
  unfold Graph.quotientFitsAt
  dsimp only
  have hnPos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hcapPos : 0 < qDeg + 1 := Nat.succ_pos qDeg
  have hlt : ∀ a : Nat, a ≤ qDeg + 1 → a * (2 ^ k - 1) < (qDeg + 1) * 2 ^ k := by
    intro a ha
    have h1 : a * (2 ^ k - 1) ≤ (qDeg + 1) * (2 ^ k - 1) := Nat.mul_le_mul_right _ ha
    have h2 : (qDeg + 1) * (2 ^ k - 1) + (qDeg + 1) = (qDeg + 1) * 2 ^ k := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hnPos]
    omega
  have hsw := (sweepDeg_le_recompute_of_noIsTransition hno hrec (Nat.le_refl (2 ^ k - 1))).2.2
  rw [Bool.and_eq_true]
  constructor
  · rw [Array.all_eq_true] at hzs ⊢
    intro i hi
    have hzi : degs.getD g.zeros[i] 0 ≤ qDeg + 1 := of_decide_eq_true (hzs i hi)
    exact decide_eq_true (Nat.lt_of_le_of_lt (hsw g.zeros[i]) (hlt _ hzi))
  · rw [List.all_eq_true] at hgrps ⊢
    intro gj hgj
    have hgjOk := hgrps gj hgj
    unfold lookupGroupFitsDegs at hgjOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgjOk
    obtain ⟨hsOk, hjsOk⟩ := hgjOk
    unfold Model.lookupGroupFits
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    let grp := g.lookups.extract (gj * max groupSize 1) ((gj + 1) * max groupSize 1)
    have hargLe : ∀ i < grp.size,
        Model.lookupArgDeg (Admissible.sweepDeg (2 ^ k - 1) (2 ^ k - 1) g.nodes) (grp.getD i default) ≤
          Model.lookupArgDeg degs (grp.getD i default) * (2 ^ k - 1) :=
      fun i _ => lookupArgDeg_le hsw _
    constructor
    · have hsumLe := range_sum_le hargLe
      have hstep : ((List.range grp.size).map fun j =>
            Model.lookupArgDeg (Admissible.sweepDeg (2 ^ k - 1) (2 ^ k - 1) g.nodes) (grp.getD j default)).sum +
          (2 ^ k - 1) ≤
          (((List.range grp.size).map fun j => Model.lookupArgDeg degs (grp.getD j default)).sum + 1) * (2 ^ k - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right hsumLe _
      exact Nat.lt_of_le_of_lt hstep (hlt _ hsOk)
    · rw [List.all_eq_true] at hjsOk ⊢
      intro j hj
      have hjLt : j < grp.size := List.mem_range.mp hj
      have hjOk : degs.getD (grp.getD j default).multiplicity 0 +
          (((List.range grp.size).map fun j => Model.lookupArgDeg degs (grp.getD j default)).sum -
            Model.lookupArgDeg degs (grp.getD j default)) ≤ qDeg + 1 :=
        of_decide_eq_true (hjsOk j hj)
      have hmLe := hsw (grp.getD j default).multiplicity
      have hsubLe := range_sum_sub_le hargLe hjLt
      have hcomb : (Admissible.sweepDeg (2 ^ k - 1) (2 ^ k - 1) g.nodes).getD (grp.getD j default).multiplicity 0 +
          (((List.range grp.size).map fun j =>
              Model.lookupArgDeg (Admissible.sweepDeg (2 ^ k - 1) (2 ^ k - 1) g.nodes) (grp.getD j default)).sum -
            Model.lookupArgDeg (Admissible.sweepDeg (2 ^ k - 1) (2 ^ k - 1) g.nodes) (grp.getD j default)) ≤
          (degs.getD (grp.getD j default).multiplicity 0 +
            (((List.range grp.size).map fun j => Model.lookupArgDeg degs (grp.getD j default)).sum -
              Model.lookupArgDeg degs (grp.getD j default))) * (2 ^ k - 1) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add hmLe hsubLe
      exact decide_eq_true (Nat.lt_of_le_of_lt hcomb (hlt _ hjOk))

private theorem maxNodeDeg_le_of_noIsTransition
    {nodes : Array (Node Goldilocks)} {degs : Array Nat} {maxDeg : Nat}
    (hno : nodes.all nodeIsNotTransition = true)
    (hrec : recomputeDegrees? nodes = some degs)
    (hmax : degs.all (· ≤ maxDeg) = true)
    {dcol dsel : Nat} (hdsel : dsel ≤ dcol) :
    Admissible.maxNodeDeg dcol dsel nodes ≤ maxDeg * dcol := by
  obtain ⟨hszS, hszD, hle⟩ := sweepDeg_le_recompute_of_noIsTransition hno hrec hdsel
  have hbound : ∀ i (hi : i < (Admissible.sweepDeg dcol dsel nodes).size),
      (Admissible.sweepDeg dcol dsel nodes)[i] ≤ maxDeg * dcol := by
    intro i hi
    have hiD : i < degs.size := by omega
    have h1 := hle i
    have h2 : degs[i] ≤ maxDeg := of_decide_eq_true (Array.all_eq_true.mp hmax i hiD)
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
      Array.getElem?_eq_getElem hiD, Option.getD_some] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right dcol h2)
  unfold Admissible.maxNodeDeg
  rw [← Array.foldl_toList]
  have hgen : ∀ (xs : List Nat) (init : Nat),
      init ≤ maxDeg * dcol → (∀ x ∈ xs, x ≤ maxDeg * dcol) →
      xs.foldl max init ≤ maxDeg * dcol := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hall
      simp only [List.foldl_cons]
      exact ih (max init x) (Nat.max_le.mpr ⟨hi, hall x (List.mem_cons_self ..)⟩)
        (fun y hy => hall y (List.mem_cons_of_mem _ hy))
  apply hgen _ 0 (Nat.zero_le _)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact hbound i (by simpa using hi)

private def checkCircuitFast (logBlowup : Nat) (c : KeyCircuit) (degs : Array Nat)
    (wantU maxDeg : Nat) : Bool :=
  let h := c.preprocessedHeight
  let prepOk := if h == 0 then c.preprocessedWidth == 0 else (h &&& (h - 1)) == 0
  let userMax := c.graph.zeros.foldl (fun acc z => max acc (degs.getD z 0)) 0
  let nodeBoundOk (nd : Node Goldilocks) : Bool :=
    match nd with
    | .pub i => decide (i < numPublics)
    | .var col =>
      let width := match col.source with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => c.stage2Width
      decide (col.index < width)
    | _ => true
  (recomputeDegsRev c.graph.nodes.toList 0 [] == some degs.toList.reverse) &&
  prepOk &&
  (1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) &&
  (c.lookupPrefixLen ≤ c.graph.nodes.size) &&
  c.graph.nodes.toList.all nodeIsBasicPlain &&
  c.graph.nodes.toList.all nodeBoundOk &&
  c.graph.zeros.toList.all (· < c.graph.nodes.size) &&
  c.graph.lookups.toList.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) &&
  (userMax == wantU) &&
  (max userMax (c.lookupDegree degs) == c.maxConstraintDegree) &&
  decide (c.quotientDegree ≤ 2 ^ logBlowup) &&
  quotientFitsDegs c.graph degs c.quotientDegree c.lookupGroupSize &&
  degs.toList.all (· ≤ maxDeg)

private theorem checkCircuitFast_spec {logBlowup : Nat} {c : KeyCircuit} {degs : Array Nat}
    {wantU maxDeg : Nat}
    (h : checkCircuitFast logBlowup c degs wantU maxDeg = true) :
    KeyCircuit.validate logBlowup c = some wantU ∧
    ∀ dcol dsel, dsel ≤ dcol → Admissible.maxNodeDeg dcol dsel c.graph.nodes ≤ maxDeg * dcol := by
  unfold checkCircuitFast at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrev, hprepT⟩, ⟨hlgs1, hlgs2⟩⟩, hlpl⟩, hplain⟩, hnbL⟩, hzsL⟩, hlksL⟩, hU⟩, hCD⟩, hQD⟩, hqFit⟩, hMaxDL⟩ := h
  have hrec : recomputeDegrees? c.graph.nodes = some degs := recomputeDegrees?_of_rev hrev
  have hnoT : c.graph.nodes.all nodeIsNotTransition = true :=
    (array_all_iff_toList _ _).mpr fun nd hnd =>
      nodeIsNotTransition_of_basicPlain (List.all_eq_true.mp hplain nd hnd)
  have hnbT : c.nodeBoundsOk = true :=
    (array_all_iff_toList _ _).mpr (List.all_eq_true.mp hnbL)
  have hzsB : c.graph.zeros.all (fun z => decide (z < c.graph.nodes.size)) = true :=
    (array_all_iff_toList _ _).mpr (List.all_eq_true.mp hzsL)
  have hlksB : c.graph.lookups.all (fun l => (lookupRoots l).all (fun r => decide (r < c.lookupPrefixLen))) = true :=
    (array_all_iff_toList _ _).mpr (List.all_eq_true.mp hlksL)
  have hctxT : c.contextsOk = true := contextsOk_of_allBasicPlain hplain
  have hMaxD : degs.all (· ≤ maxDeg) = true :=
    (array_all_iff_toList _ _).mpr (List.all_eq_true.mp hMaxDL)
  have hqTrue : c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity = true :=
    quotientFits_of_noIsTransition hnoT hrec hqFit
  refine ⟨?_, fun dcol dsel hds => maxNodeDeg_le_of_noIsTransition hnoT hrec hMaxD hds⟩
  unfold KeyCircuit.validate
  rw [hU] at hCD
  simp only [bind, Option.bind, hlgs1, hlgs2, hlpl, hrec, hnbT, hzsB, hlksB, hctxT, hQD, hqTrue,
    Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_true, hU, hCD]
  by_cases hz : c.preprocessedHeight = 0
  · simp only [hz, ↓reduceIte] at hprepT
    have hw : c.preprocessedWidth = 0 := beq_iff_eq.mp hprepT
    simp [hz, hw]
  · simp only [hz, ↓reduceIte] at hprepT
    have hb : (c.preprocessedHeight &&& (c.preprocessedHeight - 1)) = 0 := beq_iff_eq.mp hprepT
    simp [hz, hb]

private theorem securityOk_mono {p d x y : Nat} (hle : x ≤ y)
    (hy : Admissible.securityOk p d y = true) : Admissible.securityOk p d x = true := by
  unfold Admissible.securityOk at hy ⊢
  have hy' := of_decide_eq_true hy
  exact decide_eq_true (Nat.le_trans (Nat.mul_le_mul_left _ hle) hy')

private theorem foldr_max_le_iff {xs : List Nat} {b : Nat} :
    xs.foldr max 0 ≤ b ↔ ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.foldr_cons, Nat.max_le, ih]

private theorem zetaBound_le_of_bounds {sys : System Goldilocks Digest} {bound : Nat}
    (h : ∀ c ∈ sys.circuits.toList,
      (∀ dcol dsel, dsel ≤ dcol → Admissible.maxNodeDeg dcol dsel c.graph.nodes ≤ 3 * dcol) ∧
      c.lookupGroupSize ≤ 3 ∧ c.quotientDegree ≤ 4)
    (hB : 12 * 2 ^ sys.maxLogDegree ≤ bound) :
    Admissible.zetaBound sys ≤ bound := by
  unfold Admissible.zetaBound
  rw [foldr_max_le_iff]
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hnd, hlgs, hqd⟩ := h c hc
  rw [foldr_max_le_iff]
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  have hkLe : k ≤ sys.maxLogDegree := by have := List.mem_range.mp hk; omega
  have hpLe : 2 ^ k ≤ 2 ^ sys.maxLogDegree := Nat.pow_le_pow_right (by omega) hkLe
  unfold Admissible.zetaDegree
  have h1 := hnd (2 ^ k) (2 ^ k - 1) (Nat.sub_le _ _)
  have h2 : max (2 ^ k) (2 ^ k - 1) = 2 ^ k := Nat.max_eq_left (Nat.sub_le _ _)
  have h3 : max c.lookupGroupSize 1 + 1 ≤ 4 := by omega
  have h4 : max (Admissible.maxNodeDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes) (2 ^ k) ≤ 3 * 2 ^ k :=
    Nat.max_le.mpr ⟨h1, by omega⟩
  have hL : (max c.lookupGroupSize 1 + 1) *
      max (Admissible.maxNodeDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes) (max (2 ^ k) (2 ^ k - 1)) ≤
      12 * 2 ^ sys.maxLogDegree := by
    rw [h2]
    calc (max c.lookupGroupSize 1 + 1) * max (Admissible.maxNodeDeg (2 ^ k) (2 ^ k - 1) c.graph.nodes) (2 ^ k)
        ≤ 4 * (3 * 2 ^ k) := Nat.mul_le_mul h3 h4
      _ = 12 * 2 ^ k := by omega
      _ ≤ 12 * 2 ^ sys.maxLogDegree := Nat.mul_le_mul_left 12 hpLe
  have hR : 2 ^ k * c.quotientDegree + 2 ^ k ≤ 12 * 2 ^ sys.maxLogDegree := by
    have : 2 ^ k * c.quotientDegree ≤ 2 ^ k * 4 := Nat.mul_le_mul_left _ hqd
    omega
  exact Nat.le_trans (Nat.max_le.mpr ⟨hL, hR⟩) hB

private theorem zetaBoundZkMasked_le_of_bounds {sys : System Goldilocks Digest} {bound : Nat}
    (h : ∀ c ∈ sys.circuits.toList,
      (∀ dcol dsel, dsel ≤ dcol → Admissible.maxNodeDeg dcol dsel c.graph.nodes ≤ 3 * dcol) ∧
      c.lookupGroupSize ≤ 3 ∧ c.zkSlices ≤ 8)
    (hB : 12 * 2 ^ (sys.maxLogDegree + 1) ≤ bound) :
    Admissible.zetaBoundZkMasked sys ≤ bound := by
  unfold Admissible.zetaBoundZkMasked
  rw [foldr_max_le_iff]
  intro x hx
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
  simp only [System.hidingView, Array.toList_map, List.mem_map] at hc'
  obtain ⟨c, hc, rfl⟩ := hc'
  obtain ⟨hnd, hlgs, hzs⟩ := h c hc
  rw [foldr_max_le_iff]
  intro y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  have hkLe : k ≤ sys.maxLogDegree := by have := List.mem_range.mp hk; omega
  have hpLe : 2 ^ (k + 1) ≤ 2 ^ (sys.maxLogDegree + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hkLe 1)
  have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold Admissible.zetaDegreeMasked
  have h1 := hnd (2 ^ (k + 1)) (2 ^ k - 1) (by omega)
  have h3 : max c.hidingView.lookupGroupSize 1 + 1 ≤ 4 := by
    change max c.lookupGroupSize 1 + 1 ≤ 4; omega
  have h4 : max (Admissible.maxNodeDeg (2 ^ (k + 1)) (2 ^ k - 1) c.hidingView.graph.nodes)
      (max (2 ^ (k + 1)) (2 ^ k - 1 + 2 ^ (k + 1))) ≤ 3 * 2 ^ (k + 1) := by
    change max (Admissible.maxNodeDeg (2 ^ (k + 1)) (2 ^ k - 1) c.graph.nodes) _ ≤ _
    exact Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  have hL : (max c.hidingView.lookupGroupSize 1 + 1) *
      max (Admissible.maxNodeDeg (2 ^ (k + 1)) (2 ^ k - 1) c.hidingView.graph.nodes)
        (max (2 ^ (k + 1)) (2 ^ k - 1 + 2 ^ (k + 1))) ≤
      12 * 2 ^ (sys.maxLogDegree + 1) := by
    calc _ ≤ 4 * (3 * 2 ^ (k + 1)) := Nat.mul_le_mul h3 h4
      _ = 12 * 2 ^ (k + 1) := by omega
      _ ≤ 12 * 2 ^ (sys.maxLogDegree + 1) := Nat.mul_le_mul_left 12 hpLe
  have hR : 2 ^ k * c.hidingView.quotientDegree + 2 ^ (k + 1) ≤ 12 * 2 ^ (sys.maxLogDegree + 1) := by
    rw [Circuit.quotientDegree_hidingView]
    have : 2 ^ k * c.zkSlices ≤ 2 ^ k * 8 := Nat.mul_le_mul_left _ hzs
    omega
  exact Nat.le_trans (Nat.max_le.mpr ⟨hL, hR⟩) hB

end NoTransitionStructural


/-! ### Shared 4-Hop `lean-tiling2-v1` Committed Circuits & Key Definitions -/

private def pinnedTiling2Circuit0 : KeyCircuit where
  mainWidth := 20
  preprocessedWidth := 105
  preprocessedHeight := 16777216
  maxConstraintDegree := 4
  lookupGroupSize := 3
  lookupPrefixLen := 134
  graph := {
    nodes := #[
      .var ⟨.preprocessed, false, 61⟩, .var ⟨.preprocessed, false, 62⟩, .var ⟨.main, false, 0⟩, .mul 1 2,
      .add 0 3, .var ⟨.preprocessed, false, 60⟩, .var ⟨.main, false, 1⟩, .var ⟨.preprocessed, false, 63⟩,
      .add 6 7, .var ⟨.main, false, 2⟩, .var ⟨.main, false, 3⟩, .var ⟨.main, false, 4⟩,
      .var ⟨.main, false, 5⟩, .var ⟨.main, false, 6⟩, .var ⟨.main, false, 7⟩, .var ⟨.main, false, 8⟩,
      .var ⟨.main, false, 9⟩, .var ⟨.main, false, 10⟩, .var ⟨.main, false, 11⟩, .var ⟨.main, false, 12⟩,
      .var ⟨.main, false, 13⟩, .var ⟨.main, false, 14⟩, .var ⟨.main, false, 15⟩, .var ⟨.main, false, 16⟩,
      .var ⟨.main, false, 17⟩, .var ⟨.main, false, 18⟩, .var ⟨.main, false, 19⟩, .var ⟨.preprocessed, false, 46⟩,
      .var ⟨.preprocessed, false, 47⟩, .mul 2 28, .add 27 29, .var ⟨.preprocessed, false, 45⟩,
      .var ⟨.preprocessed, false, 49⟩, .var ⟨.preprocessed, false, 50⟩, .mul 11 33, .add 32 34,
      .var ⟨.preprocessed, false, 48⟩, .var ⟨.preprocessed, false, 52⟩, .var ⟨.preprocessed, false, 53⟩, .mul 15 38,
      .add 37 39, .var ⟨.preprocessed, false, 51⟩, .var ⟨.preprocessed, false, 55⟩, .var ⟨.preprocessed, false, 56⟩,
      .mul 19 43, .add 42 44, .var ⟨.preprocessed, false, 54⟩, .var ⟨.preprocessed, false, 58⟩,
      .var ⟨.preprocessed, false, 59⟩, .mul 23 48, .add 47 49, .var ⟨.preprocessed, false, 57⟩,
      .var ⟨.preprocessed, false, 85⟩, .const (Goldilocks.ofNat 3), .const (Goldilocks.ofNat 4), .var ⟨.preprocessed, false, 65⟩,
      .mul 54 55, .add 53 56, .var ⟨.preprocessed, false, 86⟩, .var ⟨.preprocessed, false, 66⟩,
      .mul 54 59, .add 53 60, .var ⟨.preprocessed, false, 87⟩, .var ⟨.preprocessed, false, 67⟩,
      .mul 54 63, .add 53 64, .var ⟨.preprocessed, false, 88⟩, .var ⟨.preprocessed, false, 68⟩,
      .mul 54 67, .add 53 68, .var ⟨.preprocessed, false, 89⟩, .var ⟨.preprocessed, false, 69⟩,
      .mul 54 71, .add 53 72, .var ⟨.preprocessed, false, 90⟩, .var ⟨.preprocessed, false, 70⟩,
      .mul 54 75, .add 53 76, .var ⟨.preprocessed, false, 91⟩, .var ⟨.preprocessed, false, 71⟩,
      .mul 54 79, .add 53 80, .var ⟨.preprocessed, false, 92⟩, .var ⟨.preprocessed, false, 72⟩,
      .mul 54 83, .add 53 84, .var ⟨.preprocessed, false, 93⟩, .var ⟨.preprocessed, false, 73⟩,
      .mul 54 87, .add 53 88, .var ⟨.preprocessed, false, 94⟩, .var ⟨.preprocessed, false, 74⟩,
      .mul 54 91, .add 53 92, .var ⟨.preprocessed, false, 95⟩, .var ⟨.preprocessed, false, 75⟩,
      .mul 54 95, .add 53 96, .var ⟨.preprocessed, false, 96⟩, .var ⟨.preprocessed, false, 76⟩,
      .mul 54 99, .add 53 100, .var ⟨.preprocessed, false, 97⟩, .var ⟨.preprocessed, false, 77⟩,
      .mul 54 103, .add 53 104, .var ⟨.preprocessed, false, 98⟩, .var ⟨.preprocessed, false, 78⟩,
      .mul 54 107, .add 53 108, .var ⟨.preprocessed, false, 99⟩, .var ⟨.preprocessed, false, 79⟩,
      .mul 54 111, .add 53 112, .var ⟨.preprocessed, false, 100⟩, .var ⟨.preprocessed, false, 80⟩,
      .mul 54 115, .add 53 116, .var ⟨.preprocessed, false, 101⟩, .var ⟨.preprocessed, false, 81⟩,
      .mul 54 119, .add 53 120, .var ⟨.preprocessed, false, 102⟩, .var ⟨.preprocessed, false, 82⟩,
      .mul 54 123, .add 53 124, .var ⟨.preprocessed, false, 103⟩, .var ⟨.preprocessed, false, 83⟩,
      .mul 54 127, .add 53 128, .var ⟨.preprocessed, false, 104⟩, .var ⟨.preprocessed, false, 84⟩,
      .mul 54 131, .add 53 132, .var ⟨.preprocessed, false, 0⟩, .mul 2 134,
      .mul 6 135, .var ⟨.preprocessed, false, 30⟩, .var ⟨.preprocessed, false, 1⟩, .mul 2 138,
      .var ⟨.preprocessed, false, 2⟩, .mul 6 140, .add 139 141, .var ⟨.preprocessed, false, 3⟩,
      .mul 9 143, .add 142 144, .var ⟨.preprocessed, false, 4⟩, .mul 10 146,
      .add 145 147, .var ⟨.preprocessed, false, 5⟩, .add 148 149, .mul 137 150,
      .var ⟨.preprocessed, false, 31⟩, .var ⟨.preprocessed, false, 7⟩, .mul 11 153, .var ⟨.preprocessed, false, 8⟩,
      .mul 12 155, .add 154 156, .var ⟨.preprocessed, false, 9⟩, .mul 13 158,
      .add 157 159, .var ⟨.preprocessed, false, 10⟩, .mul 14 161, .add 160 162,
      .var ⟨.preprocessed, false, 11⟩, .add 163 164, .mul 152 165, .var ⟨.preprocessed, false, 32⟩,
      .var ⟨.preprocessed, false, 13⟩, .mul 15 168, .var ⟨.preprocessed, false, 14⟩, .mul 16 170,
      .add 169 171, .var ⟨.preprocessed, false, 15⟩, .mul 17 173, .add 172 174,
      .var ⟨.preprocessed, false, 16⟩, .mul 18 176, .add 175 177, .var ⟨.preprocessed, false, 17⟩,
      .add 178 179, .mul 167 180, .var ⟨.preprocessed, false, 33⟩, .var ⟨.preprocessed, false, 19⟩,
      .mul 19 183, .var ⟨.preprocessed, false, 20⟩, .mul 20 185, .add 184 186,
      .var ⟨.preprocessed, false, 21⟩, .mul 21 188, .add 187 189, .var ⟨.preprocessed, false, 22⟩,
      .mul 22 191, .add 190 192, .var ⟨.preprocessed, false, 23⟩, .add 193 194,
      .mul 182 195, .var ⟨.preprocessed, false, 34⟩, .var ⟨.preprocessed, false, 25⟩, .mul 23 198,
      .var ⟨.preprocessed, false, 26⟩, .mul 24 200, .add 199 201, .var ⟨.preprocessed, false, 27⟩,
      .mul 25 203, .add 202 204, .var ⟨.preprocessed, false, 28⟩, .mul 26 206,
      .add 205 207, .var ⟨.preprocessed, false, 29⟩, .add 208 209, .mul 197 210,
      .add 196 211, .add 181 212, .add 166 213, .add 151 214,
      .add 136 215, .var ⟨.preprocessed, false, 6⟩, .mul 11 217, .mul 12 218,
      .var ⟨.preprocessed, false, 35⟩, .mul 165 220, .var ⟨.preprocessed, false, 36⟩, .mul 180 222,
      .var ⟨.preprocessed, false, 37⟩, .mul 195 224, .var ⟨.preprocessed, false, 38⟩, .mul 210 226,
      .add 225 227, .add 223 228, .add 221 229, .add 219 230,
      .var ⟨.preprocessed, false, 12⟩, .mul 15 232, .mul 16 233, .var ⟨.preprocessed, false, 39⟩,
      .mul 180 235, .var ⟨.preprocessed, false, 40⟩, .mul 195 237, .var ⟨.preprocessed, false, 41⟩,
      .mul 210 239, .add 238 240, .add 236 241, .add 234 242,
      .var ⟨.preprocessed, false, 18⟩, .mul 19 244, .mul 20 245, .var ⟨.preprocessed, false, 42⟩,
      .mul 195 247, .var ⟨.preprocessed, false, 43⟩, .mul 210 249, .add 248 250,
      .add 246 251, .var ⟨.preprocessed, false, 24⟩, .mul 23 253, .mul 24 254,
      .var ⟨.preprocessed, false, 44⟩, .mul 210 256, .add 255 257]
    zeros := #[216, 231, 243, 252, 258]
    lookups := #[
      ⟨4, #[5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]⟩, ⟨30, #[31, 6, 9, 10]⟩, ⟨35, #[36, 12, 13, 14]⟩,
      ⟨40, #[41, 16, 17, 18]⟩, ⟨45, #[46, 20, 21, 22]⟩, ⟨50, #[51, 24, 25, 26]⟩,
      ⟨52, #[57, 2]⟩, ⟨58, #[61, 6]⟩, ⟨62, #[65, 9]⟩,
      ⟨66, #[69, 10]⟩, ⟨70, #[73, 11]⟩, ⟨74, #[77, 12]⟩,
      ⟨78, #[81, 13]⟩, ⟨82, #[85, 14]⟩, ⟨86, #[89, 15]⟩,
      ⟨90, #[93, 16]⟩, ⟨94, #[97, 17]⟩, ⟨98, #[101, 18]⟩,
      ⟨102, #[105, 19]⟩, ⟨106, #[109, 20]⟩, ⟨110, #[113, 21]⟩,
      ⟨114, #[117, 22]⟩, ⟨118, #[121, 23]⟩, ⟨122, #[125, 24]⟩,
      ⟨126, #[129, 25]⟩, ⟨130, #[133, 26]⟩]
  }

private def pinnedTiling2Circuit1 : KeyCircuit where
  mainWidth := 82
  preprocessedWidth := 1
  preprocessedHeight := 2097152
  maxConstraintDegree := 4
  lookupGroupSize := 3
  lookupPrefixLen := 86
  graph := {
    nodes := #[
      .var ⟨.main, false, 65⟩, .neg 0, .const (Goldilocks.ofNat 17179869205), .var ⟨.preprocessed, false, 0⟩,
      .var ⟨.main, false, 0⟩, .var ⟨.main, false, 1⟩, .var ⟨.main, false, 2⟩, .var ⟨.main, false, 3⟩,
      .var ⟨.main, false, 4⟩, .var ⟨.main, false, 5⟩, .var ⟨.main, false, 6⟩, .var ⟨.main, false, 7⟩,
      .var ⟨.main, false, 8⟩, .var ⟨.main, false, 9⟩, .var ⟨.main, false, 10⟩, .var ⟨.main, false, 11⟩,
      .var ⟨.main, false, 12⟩, .var ⟨.main, false, 13⟩, .var ⟨.main, false, 14⟩, .var ⟨.main, false, 15⟩,
      .var ⟨.main, false, 16⟩, .var ⟨.main, false, 17⟩, .const (Goldilocks.ofNat 34359738389), .var ⟨.main, false, 18⟩,
      .var ⟨.main, false, 19⟩, .var ⟨.main, false, 20⟩, .var ⟨.main, false, 21⟩, .var ⟨.main, false, 22⟩,
      .var ⟨.main, false, 23⟩, .var ⟨.main, false, 44⟩, .var ⟨.main, false, 45⟩, .var ⟨.main, false, 46⟩,
      .var ⟨.main, false, 47⟩, .var ⟨.main, false, 56⟩, .var ⟨.main, false, 59⟩, .add 33 34,
      .var ⟨.main, false, 58⟩, .var ⟨.main, false, 61⟩, .add 36 37, .var ⟨.main, false, 60⟩,
      .var ⟨.main, false, 63⟩, .add 39 40, .var ⟨.main, false, 57⟩, .var ⟨.main, false, 62⟩,
      .add 42 43, .var ⟨.main, false, 52⟩, .var ⟨.main, false, 53⟩, .var ⟨.main, false, 54⟩,
      .var ⟨.main, false, 55⟩, .const (Goldilocks.ofNat 51539607573), .var ⟨.main, false, 49⟩, .var ⟨.main, false, 50⟩,
      .var ⟨.main, false, 51⟩, .var ⟨.main, false, 48⟩, .const (Goldilocks.ofNat 0), .const (Goldilocks.ofNat 1),
      .var ⟨.main, false, 64⟩, .sub 55 56, .sub 55 57, .const (Goldilocks.ofNat 1657),
      .var ⟨.main, false, 24⟩, .var ⟨.main, false, 28⟩, .var ⟨.main, false, 25⟩, .var ⟨.main, false, 29⟩,
      .var ⟨.main, false, 26⟩, .var ⟨.main, false, 30⟩, .var ⟨.main, false, 27⟩, .var ⟨.main, false, 31⟩,
      .const (Goldilocks.ofNat 1673), .var ⟨.main, false, 32⟩, .var ⟨.main, false, 36⟩, .var ⟨.main, false, 37⟩,
      .var ⟨.main, false, 33⟩, .var ⟨.main, false, 38⟩, .var ⟨.main, false, 39⟩, .var ⟨.main, false, 34⟩,
      .var ⟨.main, false, 40⟩, .var ⟨.main, false, 41⟩, .var ⟨.main, false, 35⟩, .var ⟨.main, false, 42⟩,
      .var ⟨.main, false, 43⟩, .const (Goldilocks.ofNat 1677), .add 73 77, .add 76 80,
      .add 71 79, .add 70 74, .sub 56 55, .mul 56 86,
      .const (Goldilocks.ofNat 18446744065119617026), .mul 4 88, .const (Goldilocks.ofNat 18446742969902956801), .mul 5 90,
      .const (Goldilocks.ofNat 18446462594437939201), .mul 6 92, .const (Goldilocks.ofNat 18374686475393433601), .mul 7 94,
      .mul 8 88, .mul 9 90, .mul 10 92, .mul 11 94,
      .mul 20 88, .mul 21 90, .mul 23 92, .mul 24 94,
      .const (Goldilocks.ofNat 4294967295), .mul 60 104, .const (Goldilocks.ofNat 1099511627520), .mul 62 106,
      .const (Goldilocks.ofNat 281474976645120), .mul 64 108, .const (Goldilocks.ofNat 72057594021150720), .mul 66 110,
      .add 109 111, .add 107 112, .add 105 113, .add 103 114,
      .add 102 115, .add 101 116, .add 100 117, .add 99 118,
      .add 98 119, .add 97 120, .add 96 121, .add 95 122,
      .add 93 123, .add 91 124, .add 89 125, .const (Goldilocks.ofNat 18446744069414584320),
      .add 126 127, .mul 126 128, .const (Goldilocks.ofNat 18446744069414584319), .add 126 130,
      .mul 129 131, .mul 12 88, .mul 13 90, .mul 14 92,
      .mul 15 94, .mul 61 92, .mul 63 94, .mul 65 88,
      .mul 67 90, .mul 69 104, .mul 72 106, .mul 75 108,
      .mul 78 110, .add 143 144, .add 142 145, .add 141 146,
      .add 140 147, .add 139 148, .add 138 149, .add 137 150,
      .add 136 151, .add 135 152, .add 134 153, .add 133 154,
      .add 127 155, .mul 155 156, .mul 25 88, .mul 26 90,
      .mul 27 92, .mul 28 94, .mul 60 88, .mul 62 90,
      .mul 64 92, .mul 66 94, .mul 70 94, .mul 71 92,
      .mul 73 88, .mul 74 94, .mul 76 90, .mul 77 88,
      .mul 79 92, .mul 80 90, .mul 29 104, .mul 30 106,
      .mul 31 108, .mul 32 110, .add 176 177, .add 175 178,
      .add 174 179, .add 173 180, .add 172 181, .add 171 182,
      .add 170 183, .add 169 184, .add 168 185, .add 167 186,
      .add 166 187, .add 165 188, .add 164 189, .add 163 190,
      .add 162 191, .add 161 192, .add 160 193, .add 159 194,
      .add 158 195, .add 127 196, .mul 196 197, .add 130 196,
      .mul 198 199, .mul 69 88, .mul 72 90, .mul 75 92,
      .mul 78 94, .mul 53 94, .mul 50 88, .mul 51 90,
      .mul 52 92, .mul 45 104, .mul 46 106, .mul 47 108,
      .mul 48 110, .add 211 212, .add 210 213, .add 209 214,
      .add 208 215, .add 207 216, .add 206 217, .add 205 218,
      .add 204 219, .add 203 220, .add 202 221, .add 201 222,
      .add 127 223, .mul 223 224, .mul 57 58, .mul 0 57]
    zeros := #[87, 132, 157, 200, 225, 226, 227]
    lookups := #[
      ⟨1, #[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]⟩, ⟨1, #[22, 3, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 38, 41, 44, 45, 46, 47, 48]⟩, ⟨1, #[49, 3, 50, 51, 52, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54]⟩,
      ⟨58, #[59, 16, 60, 61]⟩, ⟨58, #[59, 17, 62, 63]⟩, ⟨58, #[59, 18, 64, 65]⟩,
      ⟨58, #[59, 19, 66, 67]⟩, ⟨58, #[68, 8, 69, 70, 71, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54]⟩, ⟨58, #[68, 9, 72, 73, 74, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54]⟩,
      ⟨58, #[68, 10, 75, 76, 77, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54]⟩, ⟨58, #[68, 11, 78, 79, 80, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54]⟩, ⟨58, #[59, 65, 29, 53]⟩,
      ⟨58, #[59, 67, 30, 50]⟩, ⟨58, #[59, 61, 31, 51]⟩, ⟨58, #[59, 63, 32, 52]⟩,
      ⟨58, #[81, 82, 45, 33, 42, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54]⟩, ⟨58, #[81, 83, 46, 36, 34, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54]⟩, ⟨58, #[81, 84, 47, 39, 37, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54]⟩,
      ⟨58, #[81, 85, 48, 43, 40, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54]⟩]
  }

private def pinnedTiling2Circuit2 : KeyCircuit where
  mainWidth := 1
  preprocessedWidth := 22
  preprocessedHeight := 2097152
  maxConstraintDegree := 3
  lookupGroupSize := 3
  lookupPrefixLen := 27
  graph := {
    nodes := #[
      .var ⟨.preprocessed, false, 0⟩, .var ⟨.main, false, 0⟩, .mul 0 1, .neg 2,
      .var ⟨.preprocessed, false, 2⟩, .var ⟨.preprocessed, false, 3⟩, .var ⟨.preprocessed, false, 4⟩, .var ⟨.preprocessed, false, 5⟩,
      .var ⟨.preprocessed, false, 1⟩, .mul 1 8, .neg 9, .var ⟨.preprocessed, false, 6⟩,
      .var ⟨.preprocessed, false, 7⟩, .var ⟨.preprocessed, false, 8⟩, .var ⟨.preprocessed, false, 9⟩, .var ⟨.preprocessed, false, 10⟩,
      .var ⟨.preprocessed, false, 11⟩, .var ⟨.preprocessed, false, 12⟩, .var ⟨.preprocessed, false, 13⟩, .var ⟨.preprocessed, false, 14⟩,
      .var ⟨.preprocessed, false, 15⟩, .var ⟨.preprocessed, false, 16⟩, .var ⟨.preprocessed, false, 17⟩, .var ⟨.preprocessed, false, 18⟩,
      .var ⟨.preprocessed, false, 19⟩, .var ⟨.preprocessed, false, 20⟩, .var ⟨.preprocessed, false, 21⟩]
    zeros := #[]
    lookups := #[
      ⟨3, #[4, 5, 6, 7]⟩, ⟨10, #[4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]⟩]
  }

private def pinnedTiling2Circuit3 : KeyCircuit where
  mainWidth := 19
  preprocessedWidth := 4
  preprocessedHeight := 2097152
  maxConstraintDegree := 3
  lookupGroupSize := 3
  lookupPrefixLen := 27
  graph := {
    nodes := #[
      .var ⟨.preprocessed, false, 0⟩, .var ⟨.main, false, 0⟩, .mul 0 1, .neg 2,
      .var ⟨.preprocessed, false, 2⟩, .var ⟨.preprocessed, false, 3⟩, .var ⟨.main, false, 1⟩, .var ⟨.main, false, 2⟩,
      .var ⟨.preprocessed, false, 1⟩, .mul 1 8, .neg 9, .var ⟨.main, false, 3⟩,
      .var ⟨.main, false, 4⟩, .var ⟨.main, false, 5⟩, .var ⟨.main, false, 6⟩, .var ⟨.main, false, 7⟩,
      .var ⟨.main, false, 8⟩, .var ⟨.main, false, 9⟩, .var ⟨.main, false, 10⟩, .var ⟨.main, false, 11⟩,
      .var ⟨.main, false, 12⟩, .var ⟨.main, false, 13⟩, .var ⟨.main, false, 14⟩, .var ⟨.main, false, 15⟩,
      .var ⟨.main, false, 16⟩, .var ⟨.main, false, 17⟩, .var ⟨.main, false, 18⟩]
    zeros := #[]
    lookups := #[
      ⟨3, #[4, 5, 6, 7]⟩, ⟨10, #[4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]⟩]
  }



/-- Shared 4-circuit `Array KeyCircuit` present verbatim in all 6 committed
`tools/ep1-tiling2/outer-*.vk` files. -/
def pinnedTiling2Circuits : Array KeyCircuit :=
  #[pinnedTiling2Circuit0, pinnedTiling2Circuit1, pinnedTiling2Circuit2, pinnedTiling2Circuit3]

/-- Shared transparent `vkDigest` (`vkDigestOf pinnedTiling2Circuits #[3, 3, 0, 0]`) of all 3
committed transparent 4-hop keys (`e5a6bedaa6176ecca9f469b77d94ad2b080a55ba14c81f12d29bef534547b9a3`). -/
def pinnedTiling2TransparentVkDigest : Digest :=
  ⟨0xdabea6e5, 0xcc6e17a6, 0xb769f4a9, 0x2bad947d,
   0xba550a08, 0x121fc814, 0x53ef9bd2, 0xa3b94745⟩

/-- Shared transparent preprocessed commitment root of all 3 committed transparent 4-hop keys
(`4bb5b2cf0a4bf61fb79ebcb33b53eaed38c59243e640dca37b98f3bb61884cd6`). -/
def pinnedTiling2TransparentPrepCommit : Digest :=
  ⟨0xcfb2b54b, 0x1ff64b0a, 0xb3bc9eb7, 0xedea533b,
   0x4392c538, 0xa3dc40e6, 0xbbf3987b, 0xd64c8861⟩

/-- Shared hiding `vkDigest` (`vkDigestOfZk pinnedTiling2Circuits #[3, 3, 0, 0]`) of all 3
committed hiding 4-hop keys (`5a94b7d3746d51912e8a24a02b1fd158b3545e738abfb1821569a3e1eda61928`). -/
def pinnedTiling2HidingVkDigest : Digest :=
  ⟨0xd3b7945a, 0x91516d74, 0xa0248a2e, 0x58d11f2b,
   0x735e54b3, 0x82b1bf8a, 0xe1a36915, 0x2819a6ed⟩

/-- Shared salted hiding preprocessed commitment root of all 3 committed hiding 4-hop keys
(`ca39b9ce524199ed24f1f686f9e082228ca542b071a9aae998ed4f40bc7dd941`). -/
def pinnedTiling2HidingPrepCommit : Digest :=
  ⟨0xceb939ca, 0xed994152, 0x86f6f124, 0x2282e0f9,
   0xb042a58c, 0xe9aaa971, 0x404fed98, 0x41d97dbc⟩

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-fast-lb5.vk`
(`9d896e43b5b1efe77a3b85b2ece9f791c2dd8cba6edde2b4d6322ad9957a04db`). -/
def pinnedTiling2FastLb5Digest : Digest :=
  ⟨0x436e899d, 0xe7efb1b5, 0xb2853b7a, 0x91f7e9ec,
   0xba8cddc2, 0xb4e2dd6e, 0xd92a32d6, 0xdb047a95⟩

/-- Pinned plain BLAKE3 digest of `tools/ep1-tiling2/outer-stark-zk-fast-lb5.vk`
(`bae32d633ab79527b7bfb042f9fed812c72a153052a5b77dbbb508c5c9b179a3`). -/
def pinnedTiling2ZkFastLb5Digest : Digest :=
  ⟨0x632de3ba, 0x2795b73a, 0x42b0bfb7, 0x12d8fef9,
   0x30152ac7, 0x7db7a552, 0xc508b5bb, 0xa379b1c9⟩

/-- Pinned `Blake3.Pure.hash` of `tools/ep1-tiling2/outer-stark-fast-lb5.vk`. -/
def pinnedTiling2FastLb5VkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedTiling2FastLb5Digest

/-- Pinned `Blake3.Pure.hash` of `tools/ep1-tiling2/outer-stark-zk-fast-lb5.vk`. -/
def pinnedTiling2ZkFastLb5VkHash : Blake3.Blake3Hash :=
  digestToBlake3Hash pinnedTiling2ZkFastLb5Digest

private def mkPinnedTiling2Key (numQueries queryPowBits : Nat) : Key where
  vkDigest := pinnedTiling2TransparentVkDigest
  params := {
    logBlowup := 5, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
    numQueries, commitPowBits := 0, queryPowBits, stage1Pinning := false
  }
  circuits := pinnedTiling2Circuits
  preprocessedCommit := some #[pinnedTiling2TransparentPrepCommit]
  preprocessedIndices := #[some 0, some 1, some 2, some 3]

private def mkPinnedTiling2ZkKey (numQueries queryPowBits : Nat) : ZkKey where
  key := {
    vkDigest := pinnedTiling2HidingVkDigest
    params := {
      logBlowup := 5, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3,
      numQueries, commitPowBits := 0, queryPowBits, stage1Pinning := false
    }
    circuits := pinnedTiling2Circuits
    preprocessedCommit := some #[pinnedTiling2HidingPrepCommit]
    preprocessedIndices := #[some 0, some 1, some 2, some 3]
  }
  randomizerWidth := 4
  minLogDegree := 9

/-- Committed transparent `compact-lb5` key (`tools/ep1-tiling2/outer-stark-compact-lb5.vk`). -/
def pinnedTiling2CompactKey : Key := mkPinnedTiling2Key 44 30
/-- Committed transparent `balanced-lb5` key (`tools/ep1-tiling2/outer-stark-balanced-lb5.vk`). -/
def pinnedTiling2BalancedKey : Key := mkPinnedTiling2Key 45 28
/-- Committed transparent `fast-lb5` key (`tools/ep1-tiling2/outer-stark-fast-lb5.vk`). -/
def pinnedTiling2FastLb5Key : Key := mkPinnedTiling2Key 47 24

/-- Committed hiding `zk-compact-lb5` key (`tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk`). -/
def pinnedTiling2ZkCompactKey : ZkKey := mkPinnedTiling2ZkKey 44 30
/-- Committed hiding `zk-balanced-lb5` key (`tools/ep1-tiling2/outer-stark-zk-balanced-lb5.vk`). -/
def pinnedTiling2ZkBalancedKey : ZkKey := mkPinnedTiling2ZkKey 45 28
/-- Committed hiding `zk-fast-lb5` key (`tools/ep1-tiling2/outer-stark-zk-fast-lb5.vk`). -/
def pinnedTiling2ZkFastLb5Key : ZkKey := mkPinnedTiling2ZkKey 47 24

/-- Exact wire bytes of `tools/ep1-tiling2/outer-stark-compact-lb5.vk` (3,414 B). -/
def pinnedTiling2CompactVkBytes : ByteArray := encodeKey pinnedTiling2CompactKey
/-- Exact wire bytes of `tools/ep1-tiling2/outer-stark-balanced-lb5.vk` (3,414 B). -/
def pinnedTiling2BalancedVkBytes : ByteArray := encodeKey pinnedTiling2BalancedKey
/-- Exact wire bytes of `tools/ep1-tiling2/outer-stark-fast-lb5.vk` (3,414 B). -/
def pinnedTiling2FastLb5VkBytes : ByteArray := encodeKey pinnedTiling2FastLb5Key

/-- Exact wire bytes of `tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk` (3,416 B). -/
def pinnedTiling2ZkCompactVkBytes : ByteArray := encodeZkKey pinnedTiling2ZkCompactKey
/-- Exact wire bytes of `tools/ep1-tiling2/outer-stark-zk-balanced-lb5.vk` (3,416 B). -/
def pinnedTiling2ZkBalancedVkBytes : ByteArray := encodeZkKey pinnedTiling2ZkBalancedKey
/-- Exact wire bytes of `tools/ep1-tiling2/outer-stark-zk-fast-lb5.vk` (3,416 B). -/
def pinnedTiling2ZkFastLb5VkBytes : ByteArray := encodeZkKey pinnedTiling2ZkFastLb5Key

private def mkPinnedTiling2Sys (fri : FriParams) (prep : Digest) (maxLogDeg : Nat) :
    System Goldilocks Digest where
  circuits := pinnedTiling2Circuits.map KeyCircuit.toCircuit
  preprocessedCommit := some prep
  preprocessedIndices := #[some 0, some 1, some 2, some 3]
  fri := fri
  maxLogDegree := maxLogDeg

/-- System decoded from `pinnedTiling2CompactKey` (`maxLogDegree = 26`). -/
def pinnedTiling2CompactSys : System Goldilocks Digest :=
  mkPinnedTiling2Sys FriParams.ultraCompact400KBZkLb5 pinnedTiling2TransparentPrepCommit 26
/-- System decoded from `pinnedTiling2BalancedKey` (`maxLogDegree = 26`). -/
def pinnedTiling2BalancedSys : System Goldilocks Digest :=
  mkPinnedTiling2Sys FriParams.compact400KBBalancedLb5 pinnedTiling2TransparentPrepCommit 26
/-- System decoded from `pinnedTiling2FastLb5Key` (`maxLogDegree = 26`). -/
def pinnedTiling2FastLb5Sys : System Goldilocks Digest :=
  mkPinnedTiling2Sys FriParams.compact400KBFastLb5 pinnedTiling2TransparentPrepCommit 26

/-- System decoded from `pinnedTiling2ZkCompactKey` (`maxLogDegree = 25`). -/
def pinnedTiling2ZkCompactSys : System Goldilocks Digest :=
  mkPinnedTiling2Sys FriParams.ultraCompact400KBZkLb5 pinnedTiling2HidingPrepCommit 25
/-- System decoded from `pinnedTiling2ZkBalancedKey` (`maxLogDegree = 25`). -/
def pinnedTiling2ZkBalancedSys : System Goldilocks Digest :=
  mkPinnedTiling2Sys FriParams.compact400KBBalancedLb5 pinnedTiling2HidingPrepCommit 25
/-- System decoded from `pinnedTiling2ZkFastLb5Key` (`maxLogDegree = 25`). -/
def pinnedTiling2ZkFastLb5Sys : System Goldilocks Digest :=
  mkPinnedTiling2Sys FriParams.compact400KBFastLb5 pinnedTiling2HidingPrepCommit 25

/-! ### Shared In-Kernel Circuit & Digest Proofs (Computed Once Across All 6 Keys) -/

private def pinnedTiling2Degs0 : Array Nat := #[1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1,
  2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 3, 1, 1, 2, 1,
  2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 3, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 3, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1,
  2, 3, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 3, 3, 3, 3, 3, 3, 1, 2, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 3, 3, 3, 1, 2,
  3, 1, 3, 1, 3, 1, 3, 3, 3, 3, 1, 2, 3, 1, 3, 1, 3, 3, 3, 1, 2, 3, 1, 3, 3]

private def pinnedTiling2Degs1 : Array Nat := #[1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 2, 0, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2]

private def pinnedTiling2Degs2 : Array Nat := #[1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def pinnedTiling2Degs3 : Array Nat := #[1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private theorem pinnedTiling2Circuit0_fast :
    checkCircuitFast 5 pinnedTiling2Circuit0 pinnedTiling2Degs0 3 3 = true := by decide +kernel
private theorem pinnedTiling2Circuit1_fast :
    checkCircuitFast 5 pinnedTiling2Circuit1 pinnedTiling2Degs1 3 3 = true := by decide +kernel
private theorem pinnedTiling2Circuit2_fast :
    checkCircuitFast 5 pinnedTiling2Circuit2 pinnedTiling2Degs2 0 3 = true := by decide +kernel
private theorem pinnedTiling2Circuit3_fast :
    checkCircuitFast 5 pinnedTiling2Circuit3 pinnedTiling2Degs3 0 3 = true := by decide +kernel

private theorem array4_mapM_option {α β : Type} (f : α → Option β) (a0 a1 a2 a3 : α)
    {b0 b1 b2 b3 : β} (h0 : f a0 = some b0) (h1 : f a1 = some b1)
    (h2 : f a2 = some b2) (h3 : f a3 = some b3) :
    #[a0, a1, a2, a3].mapM f = some #[b0, b1, b2, b3] := by
  have h : List.mapM f [a0, a1, a2, a3] = some [b0, b1, b2, b3] := by simp [h0, h1, h2, h3]
  change ([a0, a1, a2, a3].toArray).mapM f = _
  rw [List.mapM_toArray, h]
  rfl

private theorem pinnedTiling2Circuits_validate :
    pinnedTiling2Circuits.mapM (KeyCircuit.validate 5) = some #[3, 3, 0, 0] :=
  array4_mapM_option (KeyCircuit.validate 5) _ _ _ _
    (checkCircuitFast_spec pinnedTiling2Circuit0_fast).1
    (checkCircuitFast_spec pinnedTiling2Circuit1_fast).1
    (checkCircuitFast_spec pinnedTiling2Circuit2_fast).1
    (checkCircuitFast_spec pinnedTiling2Circuit3_fast).1

private theorem pinnedTiling2Circuits_wireOk :
    pinnedTiling2Circuits.all KeyCircuit.wireOk = true := by decide +kernel

private theorem pinnedTiling2SysCircuits_lookupsPlainOk :
    (pinnedTiling2Circuits.map KeyCircuit.toCircuit).all Admissible.circuitLookupsPlainOk = true := by
  decide +kernel

private theorem pinnedTiling2SysCircuits_zerosPlainOk :
    (pinnedTiling2Circuits.map KeyCircuit.toCircuit).all Admissible.circuitZerosPlainOk = true := by
  decide +kernel

private theorem pinnedTiling2_vkDigest :
    vkDigestOf pinnedTiling2Circuits #[3, 3, 0, 0] = pinnedTiling2TransparentVkDigest :=
  vkDigestOf_of_hash7Chunks (by decide +kernel)

private theorem pinnedTiling2_vkDigestZk :
    vkDigestOfZk pinnedTiling2Circuits #[3, 3, 0, 0] = pinnedTiling2HidingVkDigest :=
  vkDigestOfZk_of_hash7Chunks (by decide +kernel)

private theorem nat_log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.log2_def]
    have h2 : 2 ≤ 2 ^ k * 2 := by
      have := @Nat.one_le_two_pow k
      omega
    simp only [Nat.pow_succ, h2, ↓reduceIte, Nat.mul_div_cancel _ (by omega : 0 < 2), ih]

private theorem log2_16777216 : Nat.log2 16777216 = 24 := by
  have h := nat_log2_two_pow 24
  exact h

private theorem log2_2097152 : Nat.log2 2097152 = 21 := by
  have h := nat_log2_two_pow 21
  exact h

private theorem prepH0 : (pinnedTiling2Circuits.getD 0 default).preprocessedHeight = 16777216 := rfl
private theorem prepH1 : (pinnedTiling2Circuits.getD 1 default).preprocessedHeight = 2097152 := rfl
private theorem prepH2 : (pinnedTiling2Circuits.getD 2 default).preprocessedHeight = 2097152 := rfl
private theorem prepH3 : (pinnedTiling2Circuits.getD 3 default).preprocessedHeight = 2097152 := rfl

private theorem sysCircuits_size :
    (pinnedTiling2Circuits.map KeyCircuit.toCircuit).size = 4 := by
  rw [Array.size_map]; rfl

private theorem sysPrepH_eq {i : Nat} (hi : i < pinnedTiling2Circuits.size) :
    ((pinnedTiling2Circuits.map KeyCircuit.toCircuit).getD i default).preprocessedHeight =
      (pinnedTiling2Circuits.getD i default).preprocessedHeight := by
  have hi' : i < (pinnedTiling2Circuits.map KeyCircuit.toCircuit).size := by
    rw [Array.size_map]; exact hi
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
    Array.getElem?_eq_getElem hi', Option.getD_some, Array.getElem_map, KeyCircuit.toCircuit]

private theorem sysPrepH0 :
    ((pinnedTiling2Circuits.map KeyCircuit.toCircuit).getD 0 default).preprocessedHeight = 16777216 :=
  (sysPrepH_eq (by decide)).trans prepH0
private theorem sysPrepH1 :
    ((pinnedTiling2Circuits.map KeyCircuit.toCircuit).getD 1 default).preprocessedHeight = 2097152 :=
  (sysPrepH_eq (by decide)).trans prepH1
private theorem sysPrepH2 :
    ((pinnedTiling2Circuits.map KeyCircuit.toCircuit).getD 2 default).preprocessedHeight = 2097152 :=
  (sysPrepH_eq (by decide)).trans prepH2
private theorem sysPrepH3 :
    ((pinnedTiling2Circuits.map KeyCircuit.toCircuit).getD 3 default).preprocessedHeight = 2097152 :=
  (sysPrepH_eq (by decide)).trans prepH3

private theorem mkPinnedTiling2Key_trailerOk (nq qpb : Nat) :
    (mkPinnedTiling2Key nq qpb).trailerOk = true := by
  unfold mkPinnedTiling2Key Key.trailerOk
  dsimp only
  have hsz : pinnedTiling2Circuits.size = 4 := rfl
  rw [hsz]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.div_one, List.range'_succ, List.range'_zero, List.forIn_cons,
    List.forIn_nil, Nat.zero_add, Nat.reduceAdd, prepH0, prepH1, prepH2, prepH3,
    log2_16777216, log2_2097152]
  decide

private theorem mkPinnedTiling2ZkKey_trailerOk (nq qpb : Nat) :
    (mkPinnedTiling2ZkKey nq qpb).trailerOk = true := by
  unfold mkPinnedTiling2ZkKey ZkKey.trailerOk Key.trailerOk
  dsimp only
  have hsz : pinnedTiling2Circuits.size = 4 := rfl
  rw [hsz]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.div_one, List.range'_succ, List.range'_zero, List.forIn_cons,
    List.forIn_nil, Nat.zero_add, Nat.reduceAdd, prepH0, prepH1, prepH2, prepH3,
    log2_16777216, log2_2097152]
  decide

private theorem mkPinnedTiling2Sys_fixedOk (fri : FriParams) (prep : Digest) (mld : Nat) :
    Admissible.fixedOk (mkPinnedTiling2Sys fri prep mld) = true := by
  unfold Admissible.fixedOk mkPinnedTiling2Sys
  dsimp only
  rw [sysCircuits_size]
  decide

private theorem mkPinnedTiling2Sys_heightOk (fri : FriParams) (prep : Digest) {mld : Nat}
    (hm : 24 ≤ mld) :
    Admissible.heightOk (mkPinnedTiling2Sys fri prep mld) = true := by
  unfold Admissible.heightOk mkPinnedTiling2Sys
  dsimp only
  rw [sysCircuits_size]
  have hm21 : 21 ≤ mld := by omega
  simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
    sysPrepH0, sysPrepH1, sysPrepH2, sysPrepH3, log2_16777216, log2_2097152,
    hm, hm21, decide_true, Bool.and_true]

private theorem mkPinnedTiling2Sys_hasFixed (fri : FriParams) (prep : Digest) (mld : Nat) :
    ZkKeyChecks.hasFixed (mkPinnedTiling2Sys fri prep mld) = true := by
  unfold ZkKeyChecks.hasFixed mkPinnedTiling2Sys
  dsimp only
  rw [sysCircuits_size]
  decide

private theorem mkPinnedTiling2Sys_metaOk (fri : FriParams) (prep : Digest) (mld : Nat)
    (hlb : fri.logBlowup = 5) :
    pinnedFixedMetaOk (mkPinnedTiling2Sys fri prep mld) (some #[prep]) = true := by
  have hhf := mkPinnedTiling2Sys_hasFixed fri prep mld
  have hcap : #[prep].size = 1 := rfl
  unfold pinnedFixedMetaOk mkPinnedTiling2Sys
  dsimp only
  rw [sysCircuits_size]
  have hhf' : ZkKeyChecks.hasFixed
      { circuits := pinnedTiling2Circuits.map KeyCircuit.toCircuit
        preprocessedCommit := some prep
        preprocessedIndices := #[some 0, some 1, some 2, some 3]
        fri := fri, maxLogDegree := mld } = true := hhf
  rw [hhf', hlb, hcap]
  simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
    sysPrepH0, sysPrepH1, sysPrepH2, sysPrepH3, log2_16777216, log2_2097152, Bool.and_true]
  rfl

private theorem mkPinnedTiling2Sys_zkMetaOk (fri : FriParams) (prep : Digest) (mld : Nat)
    (hlb : fri.logBlowup = 5) :
    pinnedFixedMetaOk (ZkKeyChecks.zkFixedView (mkPinnedTiling2Sys fri prep mld))
      (some #[prep]) = true := by
  have hhf : ZkKeyChecks.hasFixed (ZkKeyChecks.zkFixedView (mkPinnedTiling2Sys fri prep mld)) = true := by
    unfold ZkKeyChecks.hasFixed ZkKeyChecks.zkFixedView mkPinnedTiling2Sys
    dsimp only
    rw [sysCircuits_size]
    decide
  have hcap : #[prep].size = 1 := rfl
  unfold pinnedFixedMetaOk ZkKeyChecks.zkFixedView mkPinnedTiling2Sys
  dsimp only
  rw [sysCircuits_size]
  have hhf' : ZkKeyChecks.hasFixed
      { circuits := pinnedTiling2Circuits.map KeyCircuit.toCircuit
        preprocessedCommit := some prep
        preprocessedIndices := #[some 0, some 1, some 2, some 3]
        fri := { fri with logBlowup := fri.logBlowup + 1 }, maxLogDegree := mld } = true := hhf
  rw [hhf', hlb, hcap]
  simp only [List.range_succ, List.range_zero, List.all_append, List.all_cons, List.all_nil,
    sysPrepH0, sysPrepH1, sysPrepH2, sysPrepH3, log2_16777216, log2_2097152, Bool.and_true]
  rfl

private theorem toCircuit_bounds_of_eq4 {c : KeyCircuit}
    (hg : c.lookupGroupSize = 3) (hd : c.maxConstraintDegree = 4) :
    c.toCircuit.lookupGroupSize ≤ 3 ∧ c.toCircuit.quotientDegree ≤ 4 ∧ c.toCircuit.zkSlices ≤ 8 := by
  unfold KeyCircuit.toCircuit Circuit.quotientDegree Circuit.zkSlices Circuit.zkQuotientDegree
  dsimp only
  rw [hg, hd]
  exact ⟨by decide, by decide +kernel, by decide +kernel⟩

private theorem toCircuit_bounds_of_eq3 {c : KeyCircuit}
    (hg : c.lookupGroupSize = 3) (hd : c.maxConstraintDegree = 3) :
    c.toCircuit.lookupGroupSize ≤ 3 ∧ c.toCircuit.quotientDegree ≤ 4 ∧ c.toCircuit.zkSlices ≤ 8 := by
  unfold KeyCircuit.toCircuit Circuit.quotientDegree Circuit.zkSlices Circuit.zkQuotientDegree
  dsimp only
  rw [hg, hd]
  exact ⟨by decide, by decide +kernel, by decide +kernel⟩

private theorem pinnedTiling2_sysCircuits_bounds :
    ∀ c ∈ (pinnedTiling2Circuits.map KeyCircuit.toCircuit).toList,
      (∀ dcol dsel, dsel ≤ dcol → Admissible.maxNodeDeg dcol dsel c.graph.nodes ≤ 3 * dcol) ∧
      c.lookupGroupSize ≤ 3 ∧ c.quotientDegree ≤ 4 ∧ c.zkSlices ≤ 8 := by
  intro c hc
  simp only [pinnedTiling2Circuits, Array.toList_map, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨(checkCircuitFast_spec pinnedTiling2Circuit0_fast).2, toCircuit_bounds_of_eq4 rfl rfl⟩
  · exact ⟨(checkCircuitFast_spec pinnedTiling2Circuit1_fast).2, toCircuit_bounds_of_eq4 rfl rfl⟩
  · exact ⟨(checkCircuitFast_spec pinnedTiling2Circuit2_fast).2, toCircuit_bounds_of_eq3 rfl rfl⟩
  · exact ⟨(checkCircuitFast_spec pinnedTiling2Circuit3_fast).2, toCircuit_bounds_of_eq3 rfl rfl⟩

private theorem mkPinnedTiling2Key_wireOk {nq qpb : Nat} (hnq : nq < 65536) (hqpb : qpb < 65536) :
    (mkPinnedTiling2Key nq qpb).wireOk = true := by
  have hsz : pinnedTiling2Circuits.size = 4 := rfl
  unfold mkPinnedTiling2Key Key.wireOk KeyParams.wireOk
  dsimp only
  rw [pinnedTiling2Circuits_wireOk, hsz]
  simp only [hnq, hqpb, decide_true, Bool.and_true, ← Array.all_toList, List.all_cons, List.all_nil]
  rfl

private theorem mkPinnedTiling2Key_paramsOk {nq qpb : Nat} (hqpb : qpb ≤ maxPowBits) :
    (mkPinnedTiling2Key nq qpb).params.ok = true := by
  change decide (1 ≤ 5) && decide (5 ≤ twoAdicity) && decide (0 ≤ maxPowBits) &&
    decide (qpb ≤ maxPowBits) = true
  simp only [hqpb, decide_true, Bool.and_true]
  rfl

private theorem key_check_of_parts (k : Key) (u : Array Nat)
    (hp : k.params.ok = true)
    (hv : k.circuits.mapM (KeyCircuit.validate k.params.logBlowup) = some u)
    (hd : vkDigestOf k.circuits u = k.vkDigest)
    (ht : k.trailerOk = true) :
    k.check = true := by
  unfold Key.check
  rw [hp, hv]
  dsimp only
  rw [hd, ht]
  simp

private theorem mkPinnedTiling2Key_check {nq qpb : Nat} (hqpb : qpb ≤ maxPowBits) :
    (mkPinnedTiling2Key nq qpb).check = true :=
  key_check_of_parts (mkPinnedTiling2Key nq qpb) #[3, 3, 0, 0]
    (mkPinnedTiling2Key_paramsOk hqpb)
    pinnedTiling2Circuits_validate
    pinnedTiling2_vkDigest
    (mkPinnedTiling2Key_trailerOk nq qpb)

private theorem mkPinnedTiling2ZkKey_wireOk {nq qpb : Nat} (hnq : nq < 65536) (hqpb : qpb < 65536) :
    (mkPinnedTiling2ZkKey nq qpb).key.wireOk = true := by
  have hsz : pinnedTiling2Circuits.size = 4 := rfl
  unfold mkPinnedTiling2ZkKey Key.wireOk KeyParams.wireOk
  dsimp only
  rw [pinnedTiling2Circuits_wireOk, hsz]
  simp only [hnq, hqpb, decide_true, Bool.and_true, ← Array.all_toList, List.all_cons, List.all_nil]
  rfl

private theorem mkPinnedTiling2ZkKey_paramsOk {nq qpb : Nat} (hqpb : qpb ≤ maxPowBits) :
    (mkPinnedTiling2ZkKey nq qpb).key.params.ok = true := by
  change decide (1 ≤ 5) && decide (5 ≤ twoAdicity) && decide (0 ≤ maxPowBits) &&
    decide (qpb ≤ maxPowBits) = true
  simp only [hqpb, decide_true, Bool.and_true]
  rfl

private theorem zkKey_check_of_parts (k : ZkKey) (u : Array Nat)
    (hpok : k.paramsOk = true)
    (hp : k.key.params.ok = true)
    (hv : k.key.circuits.mapM (KeyCircuit.validate k.key.params.logBlowup) = some u)
    (hd : vkDigestOfZk k.key.circuits u = k.key.vkDigest)
    (ht : k.trailerOk = true) :
    k.check = true := by
  unfold ZkKey.check
  rw [hpok, hp, hv]
  dsimp only
  rw [hd, ht]
  simp

private theorem mkPinnedTiling2ZkKey_check {nq qpb : Nat}
    (hpok : (mkPinnedTiling2ZkKey nq qpb).paramsOk = true)
    (hqpb : qpb ≤ maxPowBits) :
    (mkPinnedTiling2ZkKey nq qpb).check = true :=
  zkKey_check_of_parts (mkPinnedTiling2ZkKey nq qpb) #[3, 3, 0, 0]
    hpok
    (mkPinnedTiling2ZkKey_paramsOk hqpb)
    pinnedTiling2Circuits_validate
    pinnedTiling2_vkDigestZk
    (mkPinnedTiling2ZkKey_trailerOk nq qpb)

private theorem outerKeyCheckPinnedVk_of_parts {prof : String} {vk : ByteArray}
    {P : Profile} {pre : Preset} {k : Key} {sys : System Goldilocks Digest}
    (hP : outerProfile false prof = some P)
    (hpre : outerPreset prof = some pre)
    (hdec : decodeKey vk = some k)
    (hsys : k.toSystem = some sys)
    (hw : k.wireOk = true)
    (hck : k.check = true)
    (hmeta : pinnedFixedMetaOk sys k.preprocessedCommit = true)
    (hsysOk : KeyChecks.oneShardSysOk P pre sys false true = true)
    (hgate : KeyChecks.oneShardGateOk P sys = true) :
    outerKeyCheckPinnedVk prof vk = true := by
  unfold outerKeyCheckPinnedVk
  rw [hP, hpre, hdec]
  dsimp only
  rw [hsys]
  simp [hw, hck, hmeta, hsysOk, hgate]

private theorem outerZkKeyCheckPinnedVk_of_parts {prof : String} {vk : ByteArray}
    {P : Profile} {pre : HidingPreset} {k : ZkKey} {sys : System Goldilocks Digest}
    (hprof : (prof = "compact-lb5" ∧ pre = .ultraLb5) ∨
             (prof = "balanced-lb5" ∧ pre = .balancedLb5) ∨
             (prof = "fast-lb5" ∧ pre = .fastLb5))
    (hP : outerProfile true prof = some P)
    (hdec : decodeZkKey vk = some k)
    (hsys : k.toSystem = some sys)
    (hw : k.key.wireOk = true)
    (hrw : k.randomizerWidth < 65536)
    (hmld : k.minLogDegree < 65536)
    (hck : k.check = true)
    (hfix : ZkKeyChecks.hasFixed sys = true)
    (hmeta : pinnedFixedMetaOk (ZkKeyChecks.zkFixedView sys) k.key.preprocessedCommit = true)
    (hsysOk : ZkKeyChecks.sysOk P pre k sys false true = true)
    (hgate : ZkKeyChecks.gateOk P sys = true) :
    outerZkKeyCheckPinnedVk prof vk = true := by
  rcases hprof with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (unfold outerZkKeyCheckPinnedVk;
     simp only [hP, hdec, hsys, hw, hrw, hmld, hck, hfix, hmeta, hsysOk, hgate,
       decide_true, Bool.and_true])

private theorem mkPinnedTiling2Sys_constraintBound (fri : FriParams) (prep : Digest) (mld : Nat) :
    Admissible.constraintBound (mkPinnedTiling2Sys fri prep mld) 3 = 32 := by
  have h0 : pinnedTiling2Circuit0.graph.zeros.size = 5 := rfl
  have h1 : pinnedTiling2Circuit1.graph.zeros.size = 7 := rfl
  have h2 : pinnedTiling2Circuit2.graph.zeros.size = 0 := rfl
  have h3 : pinnedTiling2Circuit3.graph.zeros.size = 0 := rfl
  have l0 : pinnedTiling2Circuit0.graph.lookups.size = 26 := rfl
  have l1 : pinnedTiling2Circuit1.graph.lookups.size = 19 := rfl
  have l2 : pinnedTiling2Circuit2.graph.lookups.size = 2 := rfl
  have l3 : pinnedTiling2Circuit3.graph.lookups.size = 2 := rfl
  have g0 : pinnedTiling2Circuit0.lookupGroupSize = 3 := rfl
  have g1 : pinnedTiling2Circuit1.lookupGroupSize = 3 := rfl
  have g2 : pinnedTiling2Circuit2.lookupGroupSize = 3 := rfl
  have g3 : pinnedTiling2Circuit3.lookupGroupSize = 3 := rfl
  unfold Admissible.constraintBound mkPinnedTiling2Sys pinnedTiling2Circuits
  simp only [Array.toList_map, List.map_cons, List.map_nil, KeyCircuit.toCircuit,
    h0, h1, h2, h3, l0, l1, l2, l3, g0, g1, g2, g3]
  decide

private theorem mkPinnedTiling2Sys_itemBound (fri : FriParams) (prep : Digest) (mld : Nat) :
    Admissible.itemBound (mkPinnedTiling2Sys fri prep mld) outerBounds = 4 + 49 * 2 ^ mld := by
  have l0 : pinnedTiling2Circuit0.graph.lookups.size = 26 := rfl
  have l1 : pinnedTiling2Circuit1.graph.lookups.size = 19 := rfl
  have l2 : pinnedTiling2Circuit2.graph.lookups.size = 2 := rfl
  have l3 : pinnedTiling2Circuit3.graph.lookups.size = 2 := rfl
  unfold Admissible.itemBound mkPinnedTiling2Sys pinnedTiling2Circuits outerBounds
  simp only [Array.toList_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    KeyCircuit.toCircuit, l0, l1, l2, l3]
  omega

private theorem pinnedTiling2Circuit0_maxArgs :
    List.foldr max 0 (List.map (fun l => l.args.size) pinnedTiling2Circuit0.graph.lookups.toList) = 20 := by
  decide +kernel
private theorem pinnedTiling2Circuit1_maxArgs :
    List.foldr max 0 (List.map (fun l => l.args.size) pinnedTiling2Circuit1.graph.lookups.toList) = 20 := by
  decide +kernel
private theorem pinnedTiling2Circuit2_maxArgs :
    List.foldr max 0 (List.map (fun l => l.args.size) pinnedTiling2Circuit2.graph.lookups.toList) = 20 := by
  decide +kernel
private theorem pinnedTiling2Circuit3_maxArgs :
    List.foldr max 0 (List.map (fun l => l.args.size) pinnedTiling2Circuit3.graph.lookups.toList) = 20 := by
  decide +kernel

private theorem mkPinnedTiling2Sys_lenBound (fri : FriParams) (prep : Digest) (mld : Nat) :
    Admissible.lenBound (mkPinnedTiling2Sys fri prep mld) outerBounds = 64 := by
  unfold Admissible.lenBound mkPinnedTiling2Sys pinnedTiling2Circuits outerBounds
  simp only [Array.toList_map, List.map_cons, List.map_nil, KeyCircuit.toCircuit,
    pinnedTiling2Circuit0_maxArgs, pinnedTiling2Circuit1_maxArgs,
    pinnedTiling2Circuit2_maxArgs, pinnedTiling2Circuit3_maxArgs]
  decide

private theorem mkPinnedTiling2Sys_boundsMax (fri : FriParams) (prep : Digest) {mld : Nat}
    (hm : mld ≤ 64) :
    Admissible.boundsMax (mkPinnedTiling2Sys fri prep mld) outerBounds = 64 := by
  unfold Admissible.boundsMax mkPinnedTiling2Sys outerBounds
  rw [sysCircuits_size]
  dsimp only
  omega

private theorem mkPinnedTiling2_transparent_sysOk {P : Profile} {pre : Preset} {fri : FriParams}
    (hfriOk : pre.friOk P = true)
    (hS1 : P.bounds = outerBounds)
    (hlb : fri.logBlowup = 5)
    (hsec1 : Admissible.securityOk Goldilocks.order 3 (pre.listBound * 31) = true)
    (hsecZ : Admissible.securityOk Goldilocks.order 3
      (pre.listBound * (12 * 2 ^ 26) + 8 * 4 * 2 ^ 31) = true)
    (hsec3 : Admissible.securityOk Goldilocks.order 3
      (pre.listBound * (2 * (4 + 49 * 2 ^ 26))) = true)
    (hsec4 : Admissible.securityOk Goldilocks.order 3
      (pre.listBound * (2 * (4 + 49 * 2 ^ 26) * 64)) = true) :
    KeyChecks.oneShardSysOk P pre (mkPinnedTiling2Sys fri pinnedTiling2TransparentPrepCommit 26) false true = true := by
  let sys := mkPinnedTiling2Sys fri pinnedTiling2TransparentPrepCommit 26
  change KeyChecks.oneShardSysOk P pre sys false true = true
  have hadm : sys.admissible = true := by
    unfold System.admissible
    have hf : Admissible.fixedOk sys = true := mkPinnedTiling2Sys_fixedOk ..
    have hh : Admissible.heightOk sys = true := mkPinnedTiling2Sys_heightOk _ _ (by decide)
    have hl : Admissible.lookupsPlainOk sys = true := pinnedTiling2SysCircuits_lookupsPlainOk
    simp only [hf, hh, hl, Bool.and_true]
  have hpl : Admissible.constraintsPlainOk sys = true := pinnedTiling2SysCircuits_zerosPlainOk
  have hzeta : Admissible.zetaBound sys ≤ 12 * 2 ^ 26 :=
    zetaBound_le_of_bounds
      (fun c hc =>
        let ⟨h1, h2, h3, _⟩ := pinnedTiling2_sysCircuits_bounds c hc
        ⟨h1, h2, h3⟩)
      (Nat.le_refl _)
  have hcos : Admissible.cosetBound sys = 8 * 4 * 2 ^ 31 := by
    unfold Admissible.cosetBound sys mkPinnedTiling2Sys
    rw [sysCircuits_size, hlb]
  have hsecZeta : Admissible.securityOk Goldilocks.order 3
      (pre.listBound * Admissible.zetaBound sys + Admissible.cosetBound sys) = true := by
    rw [hcos]
    exact securityOk_mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hzeta) _) hsecZ
  have hcb : Admissible.constraintBound sys 3 = 32 := mkPinnedTiling2Sys_constraintBound ..
  have hib : Admissible.itemBound sys outerBounds = 4 + 49 * 2 ^ 26 := mkPinnedTiling2Sys_itemBound ..
  have hlen : Admissible.lenBound sys outerBounds = 64 := mkPinnedTiling2Sys_lenBound ..
  have hbm : Admissible.boundsMax sys outerBounds = 64 := mkPinnedTiling2Sys_boundsMax _ _ (by decide)
  have hbmLt : decide (64 < Goldilocks.order) = true := by decide
  have hnum : Admissible.numericOk Goldilocks.order 3 pre.listBound outerBounds sys = true := by
    unfold Admissible.numericOk
    rw [hcb, hib, hlen, hbm]
    simp only [Nat.reduceSub, hsec1, hsecZeta, hsec3, hsec4, hbmLt, Bool.and_true]
  have hsh : (outerBounds.shards == 1) = true := rfl
  unfold KeyChecks.oneShardSysOk
  rw [hS1]
  simp only [hfriOk, hsh, hadm, hnum, hpl, Bool.not_false, Bool.not_true,
    Bool.true_or, Bool.false_or, Bool.and_true]

private theorem mkPinnedTiling2_hiding_sysOk {P : Profile} {pre : HidingPreset} {nq qpb : Nat}
    {fri : FriParams}
    (hPfri : P.fri = pre.fri)
    (hpreLb : pre.fri.logBlowup = 5)
    (hS1 : P.bounds = outerBounds)
    (hlb : fri.logBlowup = 5)
    (hmla : 0 < fri.maxLogArity)
    (hsec1 : Admissible.securityOk Goldilocks.order 3 (pre.listBound * 31) = true)
    (hsecZ : Admissible.securityOk Goldilocks.order 3
      (pre.listBound * (12 * 2 ^ 26) + 8 * 5 * 2 ^ 31) = true)
    (hsec3 : Admissible.securityOk Goldilocks.order 3
      (pre.listBound * (2 * (4 + 49 * 2 ^ 25))) = true)
    (hsec4 : Admissible.securityOk Goldilocks.order 3
      (pre.listBound * (2 * (4 + 49 * 2 ^ 25) * 64)) = true) :
    ZkKeyChecks.sysOk P pre (mkPinnedTiling2ZkKey nq qpb)
      (mkPinnedTiling2Sys fri pinnedTiling2HidingPrepCommit 25) false true = true := by
  let sys := mkPinnedTiling2Sys fri pinnedTiling2HidingPrepCommit 25
  change ZkKeyChecks.sysOk P pre (mkPinnedTiling2ZkKey nq qpb) sys false true = true
  have hf : Admissible.fixedOk sys = true := mkPinnedTiling2Sys_fixedOk ..
  have hh : Admissible.heightOk sys = true := mkPinnedTiling2Sys_heightOk _ _ (by decide)
  have hl : Admissible.lookupsPlainOk sys = true := pinnedTiling2SysCircuits_lookupsPlainOk
  have hpl : Admissible.constraintsPlainOk sys = true := pinnedTiling2SysCircuits_zerosPlainOk
  have hzeta : Admissible.zetaBoundZkMasked sys ≤ 12 * 2 ^ 26 :=
    zetaBoundZkMasked_le_of_bounds
      (fun c hc =>
        let ⟨h1, h2, _, h4⟩ := pinnedTiling2_sysCircuits_bounds c hc
        ⟨h1, h2, h4⟩)
      (Nat.le_refl _)
  have hcos : Admissible.cosetBoundZk sys = 8 * 5 * 2 ^ 31 := by
    unfold Admissible.cosetBoundZk sys mkPinnedTiling2Sys
    rw [sysCircuits_size, hlb]
  have hsecZeta : Admissible.securityOk Goldilocks.order 3
      (pre.listBound * Admissible.zetaBoundZkMasked sys + Admissible.cosetBoundZk sys) = true := by
    rw [hcos]
    exact securityOk_mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ hzeta) _) hsecZ
  have hcb : Admissible.constraintBound sys 3 = 32 := mkPinnedTiling2Sys_constraintBound ..
  have hib : Admissible.itemBound sys outerBounds = 4 + 49 * 2 ^ 25 := mkPinnedTiling2Sys_itemBound ..
  have hlen : Admissible.lenBound sys outerBounds = 64 := mkPinnedTiling2Sys_lenBound ..
  have hbm : Admissible.boundsMax sys outerBounds = 64 := mkPinnedTiling2Sys_boundsMax _ _ (by decide)
  have hbmLt : decide (64 < Goldilocks.order) = true := by decide
  have hnum : Admissible.numericOkZk Goldilocks.order 3 pre.listBound outerBounds sys = true := by
    unfold Admissible.numericOkZk Admissible.constraintsNumericOkZk
    rw [hcb, hib, hlen, hbm]
    simp only [Nat.reduceSub, hsec1, hsecZeta, hbmLt, hsec3, hsec4, Bool.and_true]
  unfold ZkKeyChecks.sysOk
  rw [hS1]
  have hklb : ((mkPinnedTiling2ZkKey nq qpb).key.params.logBlowup == pre.fri.logBlowup) = true := by
    change (5 == pre.fri.logBlowup) = true
    rw [hpreLb]; rfl
  have hmla' : 0 < sys.fri.maxLogArity := hmla
  simp only [hPfri, hklb, hmla', hl, hf, hh, hnum, hpl, decide_true, Bool.not_false, Bool.not_true,
    Bool.true_or, Bool.false_or, Bool.and_true]

/-! ### All 6 Committed 4-Hop Keys: In-Kernel BLAKE3, Decode, `toSystem`, and Key-Check Proofs -/

/-! #### 1. Transparent `compact-lb5` (`tools/ep1-tiling2/outer-stark-compact-lb5.vk`) -/

/-- **In-kernel BLAKE3 hash of committed `outer-stark-compact-lb5.vk`** matches
`pinnedTiling2CompactVkDigest` (`4b44be68708334de...`). -/
theorem pinnedTiling2CompactVkBytes_blake3 :
    Blake3.hash pinnedTiling2CompactVkBytes = pinnedTiling2CompactVkDigest :=
  blake3_hash_of_hash4Chunks (by decide +kernel)

/-- In-kernel `Blake3.Pure.hash` of committed `outer-stark-compact-lb5.vk`. -/
theorem pinnedTiling2CompactVkBytes_blake3_pure :
    Blake3.Pure.hash pinnedTiling2CompactVkBytes = pinnedTiling2CompactVkHash :=
  blake3_pure_hash_eq_of_digest_eq pinnedTiling2CompactVkBytes_blake3

/-- In-kernel wire check of `pinnedTiling2CompactKey`. -/
theorem pinnedTiling2CompactKey_wireOk : pinnedTiling2CompactKey.wireOk = true :=
  mkPinnedTiling2Key_wireOk (by decide) (by decide)

/-- In-kernel `Key.check` of `pinnedTiling2CompactKey`. -/
theorem pinnedTiling2CompactKey_check : pinnedTiling2CompactKey.check = true :=
  mkPinnedTiling2Key_check (by decide)

/-- In-kernel `decodeKey` round-trip of `pinnedTiling2CompactVkBytes`. -/
theorem pinnedTiling2CompactVkBytes_decode :
    decodeKey pinnedTiling2CompactVkBytes = some pinnedTiling2CompactKey :=
  decodeKey_encodeKey pinnedTiling2CompactKey
    (Key.wireOk_spec pinnedTiling2CompactKey_wireOk) pinnedTiling2CompactKey_check

/-- Exact `toSystem` of `pinnedTiling2CompactKey`. -/
theorem pinnedTiling2CompactKey_toSystem :
    pinnedTiling2CompactKey.toSystem = some pinnedTiling2CompactSys := rfl

/-- **In-kernel discharge of `outerKeyCheckPinnedVk "compact-lb5"`** on the committed
`tools/ep1-tiling2/outer-stark-compact-lb5.vk` bytes. -/
theorem pinnedTiling2CompactVkBytes_outerKeyCheckPinnedVk :
    outerKeyCheckPinnedVk "compact-lb5" pinnedTiling2CompactVkBytes = true :=
  outerKeyCheckPinnedVk_of_parts
    (P := { fri := FriParams.ultraCompact400KBZkLb5, bounds := outerBounds,
            listSize := Preset.ultraZkLb5.listBound, zk := false })
    (pre := .ultraZkLb5)
    rfl rfl
    pinnedTiling2CompactVkBytes_decode
    pinnedTiling2CompactKey_toSystem
    pinnedTiling2CompactKey_wireOk
    pinnedTiling2CompactKey_check
    (mkPinnedTiling2Sys_metaOk _ _ _ rfl)
    (mkPinnedTiling2_transparent_sysOk (by decide) rfl rfl
      (by decide) (by decide) (by decide) (by decide))
    (by unfold KeyChecks.oneShardGateOk pinnedTiling2CompactSys mkPinnedTiling2Sys; decide)

/-! #### 2. Transparent `balanced-lb5` (`tools/ep1-tiling2/outer-stark-balanced-lb5.vk`) -/

/-- **In-kernel BLAKE3 hash of committed `outer-stark-balanced-lb5.vk`** matches
`pinnedTiling2BalancedVkDigest` (`f75a0f2218388ce4...`). -/
theorem pinnedTiling2BalancedVkBytes_blake3 :
    Blake3.hash pinnedTiling2BalancedVkBytes = pinnedTiling2BalancedVkDigest :=
  blake3_hash_of_hash4Chunks (by decide +kernel)

/-- In-kernel `Blake3.Pure.hash` of committed `outer-stark-balanced-lb5.vk`. -/
theorem pinnedTiling2BalancedVkBytes_blake3_pure :
    Blake3.Pure.hash pinnedTiling2BalancedVkBytes = pinnedTiling2BalancedVkHash :=
  blake3_pure_hash_eq_of_digest_eq pinnedTiling2BalancedVkBytes_blake3

/-- In-kernel wire check of `pinnedTiling2BalancedKey`. -/
theorem pinnedTiling2BalancedKey_wireOk : pinnedTiling2BalancedKey.wireOk = true :=
  mkPinnedTiling2Key_wireOk (by decide) (by decide)

/-- In-kernel `Key.check` of `pinnedTiling2BalancedKey`. -/
theorem pinnedTiling2BalancedKey_check : pinnedTiling2BalancedKey.check = true :=
  mkPinnedTiling2Key_check (by decide)

/-- In-kernel `decodeKey` round-trip of `pinnedTiling2BalancedVkBytes`. -/
theorem pinnedTiling2BalancedVkBytes_decode :
    decodeKey pinnedTiling2BalancedVkBytes = some pinnedTiling2BalancedKey :=
  decodeKey_encodeKey pinnedTiling2BalancedKey
    (Key.wireOk_spec pinnedTiling2BalancedKey_wireOk) pinnedTiling2BalancedKey_check

/-- Exact `toSystem` of `pinnedTiling2BalancedKey`. -/
theorem pinnedTiling2BalancedKey_toSystem :
    pinnedTiling2BalancedKey.toSystem = some pinnedTiling2BalancedSys := rfl

/-- **In-kernel discharge of `outerKeyCheckPinnedVk "balanced-lb5"`** on the committed
`tools/ep1-tiling2/outer-stark-balanced-lb5.vk` bytes. -/
theorem pinnedTiling2BalancedVkBytes_outerKeyCheckPinnedVk :
    outerKeyCheckPinnedVk "balanced-lb5" pinnedTiling2BalancedVkBytes = true :=
  outerKeyCheckPinnedVk_of_parts
    (P := { fri := FriParams.compact400KBBalancedLb5, bounds := outerBounds,
            listSize := Preset.balancedLb5.listBound, zk := false })
    (pre := .balancedLb5)
    rfl rfl
    pinnedTiling2BalancedVkBytes_decode
    pinnedTiling2BalancedKey_toSystem
    pinnedTiling2BalancedKey_wireOk
    pinnedTiling2BalancedKey_check
    (mkPinnedTiling2Sys_metaOk _ _ _ rfl)
    (mkPinnedTiling2_transparent_sysOk (by decide) rfl rfl
      (by decide) (by decide) (by decide) (by decide))
    (by unfold KeyChecks.oneShardGateOk pinnedTiling2BalancedSys mkPinnedTiling2Sys; decide)

/-! #### 3. Transparent `fast-lb5` (`tools/ep1-tiling2/outer-stark-fast-lb5.vk`) -/

/-- **In-kernel BLAKE3 hash of committed `outer-stark-fast-lb5.vk`** matches
`pinnedTiling2FastLb5Digest` (`9d896e43b5b1efe7...`). -/
theorem pinnedTiling2FastLb5VkBytes_blake3 :
    Blake3.hash pinnedTiling2FastLb5VkBytes = pinnedTiling2FastLb5Digest :=
  blake3_hash_of_hash4Chunks (by decide +kernel)

/-- In-kernel `Blake3.Pure.hash` of committed `outer-stark-fast-lb5.vk`. -/
theorem pinnedTiling2FastLb5VkBytes_blake3_pure :
    Blake3.Pure.hash pinnedTiling2FastLb5VkBytes = pinnedTiling2FastLb5VkHash :=
  blake3_pure_hash_eq_of_digest_eq pinnedTiling2FastLb5VkBytes_blake3

/-- In-kernel wire check of `pinnedTiling2FastLb5Key`. -/
theorem pinnedTiling2FastLb5Key_wireOk : pinnedTiling2FastLb5Key.wireOk = true :=
  mkPinnedTiling2Key_wireOk (by decide) (by decide)

/-- In-kernel `Key.check` of `pinnedTiling2FastLb5Key`. -/
theorem pinnedTiling2FastLb5Key_check : pinnedTiling2FastLb5Key.check = true :=
  mkPinnedTiling2Key_check (by decide)

/-- In-kernel `decodeKey` round-trip of `pinnedTiling2FastLb5VkBytes`. -/
theorem pinnedTiling2FastLb5VkBytes_decode :
    decodeKey pinnedTiling2FastLb5VkBytes = some pinnedTiling2FastLb5Key :=
  decodeKey_encodeKey pinnedTiling2FastLb5Key
    (Key.wireOk_spec pinnedTiling2FastLb5Key_wireOk) pinnedTiling2FastLb5Key_check

/-- Exact `toSystem` of `pinnedTiling2FastLb5Key`. -/
theorem pinnedTiling2FastLb5Key_toSystem :
    pinnedTiling2FastLb5Key.toSystem = some pinnedTiling2FastLb5Sys := rfl

/-- **In-kernel discharge of `outerKeyCheckPinnedVk "fast-lb5"`** on the committed
`tools/ep1-tiling2/outer-stark-fast-lb5.vk` bytes. -/
theorem pinnedTiling2FastLb5VkBytes_outerKeyCheckPinnedVk :
    outerKeyCheckPinnedVk "fast-lb5" pinnedTiling2FastLb5VkBytes = true :=
  outerKeyCheckPinnedVk_of_parts
    (P := { fri := FriParams.compact400KBFastLb5, bounds := outerBounds,
            listSize := Preset.fastLb5.listBound, zk := false })
    (pre := .fastLb5)
    rfl rfl
    pinnedTiling2FastLb5VkBytes_decode
    pinnedTiling2FastLb5Key_toSystem
    pinnedTiling2FastLb5Key_wireOk
    pinnedTiling2FastLb5Key_check
    (mkPinnedTiling2Sys_metaOk _ _ _ rfl)
    (mkPinnedTiling2_transparent_sysOk (by decide) rfl rfl
      (by decide) (by decide) (by decide) (by decide))
    (by unfold KeyChecks.oneShardGateOk pinnedTiling2FastLb5Sys mkPinnedTiling2Sys; decide)

/-! #### 4. Hiding `zk-compact-lb5` (`tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk`) -/

/-- **In-kernel BLAKE3 hash of committed `outer-stark-zk-compact-lb5.vk`** matches
`pinnedTiling2ZkCompactVkDigest` (`5925553b1fff03e5...`). -/
theorem pinnedTiling2ZkCompactVkBytes_blake3 :
    Blake3.hash pinnedTiling2ZkCompactVkBytes = pinnedTiling2ZkCompactVkDigest :=
  blake3_hash_of_hash4Chunks (by decide +kernel)

/-- In-kernel `Blake3.Pure.hash` of committed `outer-stark-zk-compact-lb5.vk`. -/
theorem pinnedTiling2ZkCompactVkBytes_blake3_pure :
    Blake3.Pure.hash pinnedTiling2ZkCompactVkBytes = pinnedTiling2ZkCompactVkHash :=
  blake3_pure_hash_eq_of_digest_eq pinnedTiling2ZkCompactVkBytes_blake3

/-- In-kernel wire check of `pinnedTiling2ZkCompactKey.key`. -/
theorem pinnedTiling2ZkCompactKey_wireOk : pinnedTiling2ZkCompactKey.key.wireOk = true :=
  mkPinnedTiling2ZkKey_wireOk (by decide) (by decide)

/-- In-kernel `ZkKey.check` of `pinnedTiling2ZkCompactKey`. -/
theorem pinnedTiling2ZkCompactKey_check : pinnedTiling2ZkCompactKey.check = true :=
  mkPinnedTiling2ZkKey_check
    (by unfold mkPinnedTiling2ZkKey ZkKey.paramsOk; dsimp only; decide +kernel)
    (by decide)

/-- In-kernel `decodeZkKey` round-trip of `pinnedTiling2ZkCompactVkBytes`. -/
theorem pinnedTiling2ZkCompactVkBytes_decode :
    decodeZkKey pinnedTiling2ZkCompactVkBytes = some pinnedTiling2ZkCompactKey :=
  decodeZkKey_encodeZkKey pinnedTiling2ZkCompactKey
    ⟨Key.wireOk_spec pinnedTiling2ZkCompactKey_wireOk, by decide, by decide⟩
    pinnedTiling2ZkCompactKey_check

/-- Exact `toSystem` of `pinnedTiling2ZkCompactKey`. -/
theorem pinnedTiling2ZkCompactKey_toSystem :
    pinnedTiling2ZkCompactKey.toSystem = some pinnedTiling2ZkCompactSys := rfl

/-- **In-kernel discharge of `outerZkKeyCheckPinnedVk "compact-lb5"`** on the committed
`tools/ep1-tiling2/outer-stark-zk-compact-lb5.vk` bytes. -/
theorem pinnedTiling2ZkCompactVkBytes_outerZkKeyCheckPinnedVk :
    outerZkKeyCheckPinnedVk "compact-lb5" pinnedTiling2ZkCompactVkBytes = true :=
  outerZkKeyCheckPinnedVk_of_parts
    (P := { fri := FriParams.ultraCompact400KBZkLb5, bounds := outerBounds,
            listSize := Preset.ultraZkLb5.listBound, zk := true })
    (pre := .ultraLb5)
    (Or.inl ⟨rfl, rfl⟩) rfl
    pinnedTiling2ZkCompactVkBytes_decode
    pinnedTiling2ZkCompactKey_toSystem
    pinnedTiling2ZkCompactKey_wireOk
    (by decide) (by decide)
    pinnedTiling2ZkCompactKey_check
    (mkPinnedTiling2Sys_hasFixed ..)
    (mkPinnedTiling2Sys_zkMetaOk _ _ _ rfl)
    (mkPinnedTiling2_hiding_sysOk rfl rfl rfl rfl (by decide)
      (by decide) (by decide) (by decide) (by decide))
    (by unfold ZkKeyChecks.gateOk pinnedTiling2ZkCompactSys mkPinnedTiling2Sys; decide)

/-! #### 5. Hiding `zk-balanced-lb5` (`tools/ep1-tiling2/outer-stark-zk-balanced-lb5.vk`) -/

/-- **In-kernel BLAKE3 hash of committed `outer-stark-zk-balanced-lb5.vk`** matches
`pinnedTiling2ZkBalancedVkDigest` (`f6b0c9e7dd4be17a...`). -/
theorem pinnedTiling2ZkBalancedVkBytes_blake3 :
    Blake3.hash pinnedTiling2ZkBalancedVkBytes = pinnedTiling2ZkBalancedVkDigest :=
  blake3_hash_of_hash4Chunks (by decide +kernel)

/-- In-kernel `Blake3.Pure.hash` of committed `outer-stark-zk-balanced-lb5.vk`. -/
theorem pinnedTiling2ZkBalancedVkBytes_blake3_pure :
    Blake3.Pure.hash pinnedTiling2ZkBalancedVkBytes = pinnedTiling2ZkBalancedVkHash :=
  blake3_pure_hash_eq_of_digest_eq pinnedTiling2ZkBalancedVkBytes_blake3

/-- In-kernel wire check of `pinnedTiling2ZkBalancedKey.key`. -/
theorem pinnedTiling2ZkBalancedKey_wireOk : pinnedTiling2ZkBalancedKey.key.wireOk = true :=
  mkPinnedTiling2ZkKey_wireOk (by decide) (by decide)

/-- In-kernel `ZkKey.check` of `pinnedTiling2ZkBalancedKey`. -/
theorem pinnedTiling2ZkBalancedKey_check : pinnedTiling2ZkBalancedKey.check = true :=
  mkPinnedTiling2ZkKey_check
    (by unfold mkPinnedTiling2ZkKey ZkKey.paramsOk; dsimp only; decide +kernel)
    (by decide)

/-- In-kernel `decodeZkKey` round-trip of `pinnedTiling2ZkBalancedVkBytes`. -/
theorem pinnedTiling2ZkBalancedVkBytes_decode :
    decodeZkKey pinnedTiling2ZkBalancedVkBytes = some pinnedTiling2ZkBalancedKey :=
  decodeZkKey_encodeZkKey pinnedTiling2ZkBalancedKey
    ⟨Key.wireOk_spec pinnedTiling2ZkBalancedKey_wireOk, by decide, by decide⟩
    pinnedTiling2ZkBalancedKey_check

/-- Exact `toSystem` of `pinnedTiling2ZkBalancedKey`. -/
theorem pinnedTiling2ZkBalancedKey_toSystem :
    pinnedTiling2ZkBalancedKey.toSystem = some pinnedTiling2ZkBalancedSys := rfl

/-- **In-kernel discharge of `outerZkKeyCheckPinnedVk "balanced-lb5"`** on the committed
`tools/ep1-tiling2/outer-stark-zk-balanced-lb5.vk` bytes. -/
theorem pinnedTiling2ZkBalancedVkBytes_outerZkKeyCheckPinnedVk :
    outerZkKeyCheckPinnedVk "balanced-lb5" pinnedTiling2ZkBalancedVkBytes = true :=
  outerZkKeyCheckPinnedVk_of_parts
    (P := { fri := FriParams.compact400KBBalancedLb5, bounds := outerBounds,
            listSize := Preset.balancedLb5.listBound, zk := true })
    (pre := .balancedLb5)
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl
    pinnedTiling2ZkBalancedVkBytes_decode
    pinnedTiling2ZkBalancedKey_toSystem
    pinnedTiling2ZkBalancedKey_wireOk
    (by decide) (by decide)
    pinnedTiling2ZkBalancedKey_check
    (mkPinnedTiling2Sys_hasFixed ..)
    (mkPinnedTiling2Sys_zkMetaOk _ _ _ rfl)
    (mkPinnedTiling2_hiding_sysOk rfl rfl rfl rfl (by decide)
      (by decide) (by decide) (by decide) (by decide))
    (by unfold ZkKeyChecks.gateOk pinnedTiling2ZkBalancedSys mkPinnedTiling2Sys; decide)

/-! #### 6. Hiding `zk-fast-lb5` (`tools/ep1-tiling2/outer-stark-zk-fast-lb5.vk`) -/

/-- **In-kernel BLAKE3 hash of committed `outer-stark-zk-fast-lb5.vk`** matches
`pinnedTiling2ZkFastLb5Digest` (`bae32d633ab79527...`). -/
theorem pinnedTiling2ZkFastLb5VkBytes_blake3 :
    Blake3.hash pinnedTiling2ZkFastLb5VkBytes = pinnedTiling2ZkFastLb5Digest :=
  blake3_hash_of_hash4Chunks (by decide +kernel)

/-- In-kernel `Blake3.Pure.hash` of committed `outer-stark-zk-fast-lb5.vk`. -/
theorem pinnedTiling2ZkFastLb5VkBytes_blake3_pure :
    Blake3.Pure.hash pinnedTiling2ZkFastLb5VkBytes = pinnedTiling2ZkFastLb5VkHash :=
  blake3_pure_hash_eq_of_digest_eq pinnedTiling2ZkFastLb5VkBytes_blake3

/-- In-kernel wire check of `pinnedTiling2ZkFastLb5Key.key`. -/
theorem pinnedTiling2ZkFastLb5Key_wireOk : pinnedTiling2ZkFastLb5Key.key.wireOk = true :=
  mkPinnedTiling2ZkKey_wireOk (by decide) (by decide)

/-- In-kernel `ZkKey.check` of `pinnedTiling2ZkFastLb5Key`. -/
theorem pinnedTiling2ZkFastLb5Key_check : pinnedTiling2ZkFastLb5Key.check = true :=
  mkPinnedTiling2ZkKey_check
    (by unfold mkPinnedTiling2ZkKey ZkKey.paramsOk; dsimp only; decide +kernel)
    (by decide)

/-- In-kernel `decodeZkKey` round-trip of `pinnedTiling2ZkFastLb5VkBytes`. -/
theorem pinnedTiling2ZkFastLb5VkBytes_decode :
    decodeZkKey pinnedTiling2ZkFastLb5VkBytes = some pinnedTiling2ZkFastLb5Key :=
  decodeZkKey_encodeZkKey pinnedTiling2ZkFastLb5Key
    ⟨Key.wireOk_spec pinnedTiling2ZkFastLb5Key_wireOk, by decide, by decide⟩
    pinnedTiling2ZkFastLb5Key_check

/-- Exact `toSystem` of `pinnedTiling2ZkFastLb5Key`. -/
theorem pinnedTiling2ZkFastLb5Key_toSystem :
    pinnedTiling2ZkFastLb5Key.toSystem = some pinnedTiling2ZkFastLb5Sys := rfl

/-- **In-kernel discharge of `outerZkKeyCheckPinnedVk "fast-lb5"`** on the committed
`tools/ep1-tiling2/outer-stark-zk-fast-lb5.vk` bytes. -/
theorem pinnedTiling2ZkFastLb5VkBytes_outerZkKeyCheckPinnedVk :
    outerZkKeyCheckPinnedVk "fast-lb5" pinnedTiling2ZkFastLb5VkBytes = true :=
  outerZkKeyCheckPinnedVk_of_parts
    (P := { fri := FriParams.compact400KBFastLb5, bounds := outerBounds,
            listSize := Preset.fastLb5.listBound, zk := true })
    (pre := .fastLb5)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) rfl
    pinnedTiling2ZkFastLb5VkBytes_decode
    pinnedTiling2ZkFastLb5Key_toSystem
    pinnedTiling2ZkFastLb5Key_wireOk
    (by decide) (by decide)
    pinnedTiling2ZkFastLb5Key_check
    (mkPinnedTiling2Sys_hasFixed ..)
    (mkPinnedTiling2Sys_zkMetaOk _ _ _ rfl)
    (mkPinnedTiling2_hiding_sysOk rfl rfl rfl rfl (by decide)
      (by decide) (by decide) (by decide) (by decide))
    (by unfold ZkKeyChecks.gateOk pinnedTiling2ZkFastLb5Sys mkPinnedTiling2Sys; decide)

/-! ### Pinned-VK-Discharged Soundness Theorems (Only `hT` + `hRoot` Remain) -/

/-- Build a `TerminalFixedRootWitness` for `compact-lb5` from ONLY `(T, hT, hRoot)`:
`hpin`, `outerKeyCheckPinnedVk`, `decodeKey`, and `toSystem` are discharged in-kernel. -/
def TerminalFixedRootWitness.of_pinnedTiling2Compact
    (T : FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2CompactSys T = true)
    (hRoot : pinnedTiling2CompactKey.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2CompactSys T]) :
    TerminalFixedRootWitness "compact-lb5" pinnedTiling2CompactVkDigest where
  key₀ := pinnedTiling2CompactVkBytes
  k := pinnedTiling2CompactKey
  sys := pinnedTiling2CompactSys
  T := T
  hpin := pinnedTiling2CompactVkBytes_blake3
  hk := pinnedTiling2CompactVkBytes_outerKeyCheckPinnedVk
  hdec := pinnedTiling2CompactVkBytes_decode
  hsys := pinnedTiling2CompactKey_toSystem
  hT := hT
  hRoot := hRoot

/-- Build a `TerminalFixedRootWitness` for `balanced-lb5` from ONLY `(T, hT, hRoot)`:
`hpin`, `outerKeyCheckPinnedVk`, `decodeKey`, and `toSystem` are discharged in-kernel. -/
def TerminalFixedRootWitness.of_pinnedTiling2Balanced
    (T : FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2BalancedSys T = true)
    (hRoot : pinnedTiling2BalancedKey.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2BalancedSys T]) :
    TerminalFixedRootWitness "balanced-lb5" pinnedTiling2BalancedVkDigest where
  key₀ := pinnedTiling2BalancedVkBytes
  k := pinnedTiling2BalancedKey
  sys := pinnedTiling2BalancedSys
  T := T
  hpin := pinnedTiling2BalancedVkBytes_blake3
  hk := pinnedTiling2BalancedVkBytes_outerKeyCheckPinnedVk
  hdec := pinnedTiling2BalancedVkBytes_decode
  hsys := pinnedTiling2BalancedKey_toSystem
  hT := hT
  hRoot := hRoot

/-- Build a `TerminalFixedRootWitness` for `fast-lb5` from ONLY `(T, hT, hRoot)`:
`hpin`, `outerKeyCheckPinnedVk`, `decodeKey`, and `toSystem` are discharged in-kernel. -/
def TerminalFixedRootWitness.of_pinnedTiling2FastLb5
    (T : FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2FastLb5Sys T = true)
    (hRoot : pinnedTiling2FastLb5Key.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2FastLb5Sys T]) :
    TerminalFixedRootWitness "fast-lb5" pinnedTiling2FastLb5Digest where
  key₀ := pinnedTiling2FastLb5VkBytes
  k := pinnedTiling2FastLb5Key
  sys := pinnedTiling2FastLb5Sys
  T := T
  hpin := pinnedTiling2FastLb5VkBytes_blake3
  hk := pinnedTiling2FastLb5VkBytes_outerKeyCheckPinnedVk
  hdec := pinnedTiling2FastLb5VkBytes_decode
  hsys := pinnedTiling2FastLb5Key_toSystem
  hT := hT
  hRoot := hRoot

/-- **Pinned-VK-discharged strict transparent 124-bit soundness (`compact-lb5`)**:
discharges `outerKeyCheckPinnedVk`, `decodeKey`, and `toSystem` in-kernel on
`pinnedTiling2CompactVkBytes`, leaving ONLY `(T, hT, hRoot)` and the BLAKE3 collision disjunct. -/
theorem outerVerify_strict_sound_pinnedTiling2Compact_discharged
    {vkBytes claimsBytes compactBytes : ByteArray}
    (hacc : outerAcceptsStrict false "compact-lb5" vkBytes claimsBytes compactBytes = true)
    (hdig : Blake3.hash vkBytes = pinnedTiling2CompactVkDigest)
    (T : FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2CompactSys T = true)
    (hRoot : pinnedTiling2CompactKey.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2CompactSys T]) :
    (vkBytes = pinnedTiling2CompactVkBytes ∧
      ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
        P.verifyCompactSingleBytes pinnedTiling2CompactVkBytes claimsBytes compactBytes = true ∧
        OuterSoundImportedBits124 P pinnedTiling2CompactVkBytes
          pinnedTiling2CompactKey pinnedTiling2CompactSys T) ∨
    (vkBytes ≠ pinnedTiling2CompactVkBytes ∧
      Blake3.hash vkBytes = Blake3.hash pinnedTiling2CompactVkBytes) :=
  (terminalOuterSoundBits124_of_accepts hacc).discharge_of_witness hdig
    (TerminalFixedRootWitness.of_pinnedTiling2Compact T hT hRoot)

/-- **Pinned-VK-discharged strict transparent 124-bit soundness (`balanced-lb5`)**. -/
theorem outerVerify_strict_sound_pinnedTiling2Balanced_discharged
    {vkBytes claimsBytes compactBytes : ByteArray}
    (hacc : outerAcceptsStrict false "balanced-lb5" vkBytes claimsBytes compactBytes = true)
    (hdig : Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest)
    (T : FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2BalancedSys T = true)
    (hRoot : pinnedTiling2BalancedKey.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2BalancedSys T]) :
    (vkBytes = pinnedTiling2BalancedVkBytes ∧
      ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
        P.verifyCompactSingleBytes pinnedTiling2BalancedVkBytes claimsBytes compactBytes = true ∧
        OuterSoundImportedBits124 P pinnedTiling2BalancedVkBytes
          pinnedTiling2BalancedKey pinnedTiling2BalancedSys T) ∨
    (vkBytes ≠ pinnedTiling2BalancedVkBytes ∧
      Blake3.hash vkBytes = Blake3.hash pinnedTiling2BalancedVkBytes) :=
  (terminalOuterSoundBits124_of_accepts hacc).discharge_of_witness hdig
    (TerminalFixedRootWitness.of_pinnedTiling2Balanced T hT hRoot)

/-- **Pinned-VK-discharged strict transparent 124-bit soundness (`fast-lb5`)**. -/
theorem outerVerify_strict_sound_pinnedTiling2FastLb5_discharged
    {vkBytes claimsBytes compactBytes : ByteArray}
    (hacc : outerAcceptsStrict false "fast-lb5" vkBytes claimsBytes compactBytes = true)
    (hdig : Blake3.hash vkBytes = pinnedTiling2FastLb5Digest)
    (T : FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2FastLb5Sys T = true)
    (hRoot : pinnedTiling2FastLb5Key.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2FastLb5Sys T]) :
    (vkBytes = pinnedTiling2FastLb5VkBytes ∧
      ∃ P, outerProfileStrict false "fast-lb5" = some P ∧
        P.verifyCompactSingleBytes pinnedTiling2FastLb5VkBytes claimsBytes compactBytes = true ∧
        OuterSoundImportedBits124 P pinnedTiling2FastLb5VkBytes
          pinnedTiling2FastLb5Key pinnedTiling2FastLb5Sys T) ∨
    (vkBytes ≠ pinnedTiling2FastLb5VkBytes ∧
      Blake3.hash vkBytes = Blake3.hash pinnedTiling2FastLb5VkBytes) :=
  (terminalOuterSoundBits124_of_accepts hacc).discharge_of_witness hdig
    (TerminalFixedRootWitness.of_pinnedTiling2FastLb5 T hT hRoot)

/-- **Pinned-VK-discharged strict hiding 123.7-bit soundness (`zk-compact-lb5`)**:
discharges `outerZkKeyCheckPinnedVk`, `decodeZkKey`, and `toSystem` in-kernel on
`pinnedTiling2ZkCompactVkBytes`, leaving ONLY `(T, hT, hRoot)` and the BLAKE3 collision disjunct. -/
theorem outerVerify_zk_strict_sound_pinnedTiling2Compact_discharged
    {vkBytes claimsBytes compactBytes : ByteArray}
    (hacc : outerAcceptsStrict true "compact-lb5" vkBytes claimsBytes compactBytes = true)
    (hdig : Blake3.hash vkBytes = pinnedTiling2ZkCompactVkDigest)
    (T : FixedTrace Goldilocks)
    (hT : fixedTraceOkZk pinnedTiling2ZkCompactSys T = true)
    (hRoot : pinnedTiling2ZkCompactKey.key.preprocessedCommit =
      some #[KeygenZk.fixedRootZk pinnedTiling2ZkCompactSys T]) :
    (vkBytes = pinnedTiling2ZkCompactVkBytes ∧
      ∃ P, outerProfileStrict true "compact-lb5" = some P ∧
        P.verifyCompactZkBytes pinnedTiling2ZkCompactVkBytes claimsBytes compactBytes = true ∧
        OuterZkSoundImportedBits (123.7 : ℝ) P pinnedTiling2ZkCompactVkBytes
          pinnedTiling2ZkCompactKey pinnedTiling2ZkCompactSys T) ∨
    (vkBytes ≠ pinnedTiling2ZkCompactVkBytes ∧
      Blake3.hash vkBytes = Blake3.hash pinnedTiling2ZkCompactVkBytes) := by
  by_cases heq : vkBytes = pinnedTiling2ZkCompactVkBytes
  · subst heq
    exact Or.inl ⟨rfl, outerVerify_zk_strict_sound_pinnedVk_bits_123_7 hacc
      pinnedTiling2ZkCompactVkBytes_outerZkKeyCheckPinnedVk
      pinnedTiling2ZkCompactVkBytes_decode pinnedTiling2ZkCompactKey_toSystem hT hRoot⟩
  · exact Or.inr ⟨heq, hdig.trans pinnedTiling2ZkCompactVkBytes_blake3.symm⟩

/-- **Pinned-VK-discharged strict hiding 123.7-bit soundness (`zk-balanced-lb5`)**. -/
theorem outerVerify_zk_strict_sound_pinnedTiling2Balanced_discharged
    {vkBytes claimsBytes compactBytes : ByteArray}
    (hacc : outerAcceptsStrict true "balanced-lb5" vkBytes claimsBytes compactBytes = true)
    (hdig : Blake3.hash vkBytes = pinnedTiling2ZkBalancedVkDigest)
    (T : FixedTrace Goldilocks)
    (hT : fixedTraceOkZk pinnedTiling2ZkBalancedSys T = true)
    (hRoot : pinnedTiling2ZkBalancedKey.key.preprocessedCommit =
      some #[KeygenZk.fixedRootZk pinnedTiling2ZkBalancedSys T]) :
    (vkBytes = pinnedTiling2ZkBalancedVkBytes ∧
      ∃ P, outerProfileStrict true "balanced-lb5" = some P ∧
        P.verifyCompactZkBytes pinnedTiling2ZkBalancedVkBytes claimsBytes compactBytes = true ∧
        OuterZkSoundImportedBits (123.7 : ℝ) P pinnedTiling2ZkBalancedVkBytes
          pinnedTiling2ZkBalancedKey pinnedTiling2ZkBalancedSys T) ∨
    (vkBytes ≠ pinnedTiling2ZkBalancedVkBytes ∧
      Blake3.hash vkBytes = Blake3.hash pinnedTiling2ZkBalancedVkBytes) := by
  by_cases heq : vkBytes = pinnedTiling2ZkBalancedVkBytes
  · subst heq
    exact Or.inl ⟨rfl, outerVerify_zk_strict_sound_pinnedVk_bits_123_7 hacc
      pinnedTiling2ZkBalancedVkBytes_outerZkKeyCheckPinnedVk
      pinnedTiling2ZkBalancedVkBytes_decode pinnedTiling2ZkBalancedKey_toSystem hT hRoot⟩
  · exact Or.inr ⟨heq, hdig.trans pinnedTiling2ZkBalancedVkBytes_blake3.symm⟩

/-- **Pinned-VK-discharged strict hiding 123.7-bit soundness (`zk-fast-lb5`)**. -/
theorem outerVerify_zk_strict_sound_pinnedTiling2FastLb5_discharged
    {vkBytes claimsBytes compactBytes : ByteArray}
    (hacc : outerAcceptsStrict true "fast-lb5" vkBytes claimsBytes compactBytes = true)
    (hdig : Blake3.hash vkBytes = pinnedTiling2ZkFastLb5Digest)
    (T : FixedTrace Goldilocks)
    (hT : fixedTraceOkZk pinnedTiling2ZkFastLb5Sys T = true)
    (hRoot : pinnedTiling2ZkFastLb5Key.key.preprocessedCommit =
      some #[KeygenZk.fixedRootZk pinnedTiling2ZkFastLb5Sys T]) :
    (vkBytes = pinnedTiling2ZkFastLb5VkBytes ∧
      ∃ P, outerProfileStrict true "fast-lb5" = some P ∧
        P.verifyCompactZkBytes pinnedTiling2ZkFastLb5VkBytes claimsBytes compactBytes = true ∧
        OuterZkSoundImportedBits (123.7 : ℝ) P pinnedTiling2ZkFastLb5VkBytes
          pinnedTiling2ZkFastLb5Key pinnedTiling2ZkFastLb5Sys T) ∨
    (vkBytes ≠ pinnedTiling2ZkFastLb5VkBytes ∧
      Blake3.hash vkBytes = Blake3.hash pinnedTiling2ZkFastLb5VkBytes) := by
  by_cases heq : vkBytes = pinnedTiling2ZkFastLb5VkBytes
  · subst heq
    exact Or.inl ⟨rfl, outerVerify_zk_strict_sound_pinnedVk_bits_123_7 hacc
      pinnedTiling2ZkFastLb5VkBytes_outerZkKeyCheckPinnedVk
      pinnedTiling2ZkFastLb5VkBytes_decode pinnedTiling2ZkFastLb5Key_toSystem hT hRoot⟩
  · exact Or.inr ⟨heq, hdig.trans pinnedTiling2ZkFastLb5VkBytes_blake3.symm⟩

/-- **Frame-level pinned-VK-discharged 124-bit soundness of `verifyEp1Tiling2CompactPinned`**
(zero `outerKeyCheckPinnedVk` / `decodeKey` / `toSystem` / `Blake3.hash` premises). -/
theorem verifyEp1Tiling2CompactPinned_sound_pinnedVk_discharged (bs : ByteArray)
    (h : verifyEp1Tiling2CompactPinned bs = true)
    (T : FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2CompactSys T = true)
    (hRoot : pinnedTiling2CompactKey.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2CompactSys T]) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = pinnedTiling2CompactVkBytes ∧
        ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes pinnedTiling2CompactVkBytes claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P pinnedTiling2CompactVkBytes
            pinnedTiling2CompactKey pinnedTiling2CompactSys T) ∨
        (vkBytes ≠ pinnedTiling2CompactVkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2CompactVkBytes)) :=
  verifyEp1Tiling2CompactPinned_sound_of_fixedRootWitness bs h
    (TerminalFixedRootWitness.of_pinnedTiling2Compact T hT hRoot)

/-- **Frame-level pinned-VK-discharged 124-bit soundness of `verifyEp1Tiling2BalancedPinned`**. -/
theorem verifyEp1Tiling2BalancedPinned_sound_pinnedVk_discharged (bs : ByteArray)
    (h : verifyEp1Tiling2BalancedPinned bs = true)
    (T : FixedTrace Goldilocks)
    (hT : KeyChecks.fixedTraceOk pinnedTiling2BalancedSys T = true)
    (hRoot : pinnedTiling2BalancedKey.preprocessedCommit =
      some #[FixedKeygen.fixedRoot pinnedTiling2BalancedSys T]) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = pinnedTiling2BalancedVkBytes ∧
        ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes pinnedTiling2BalancedVkBytes claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P pinnedTiling2BalancedVkBytes
            pinnedTiling2BalancedKey pinnedTiling2BalancedSys T) ∨
        (vkBytes ≠ pinnedTiling2BalancedVkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2BalancedVkBytes)) :=
  verifyEp1Tiling2BalancedPinned_sound_of_fixedRootWitness bs h
    (TerminalFixedRootWitness.of_pinnedTiling2Balanced T hT hRoot)

/-- **Frame-level pinned-VK-discharged 123.7-bit soundness of
`verifyEp1Tiling2ZkCompactPinnedSpec`**. -/
theorem verifyEp1Tiling2ZkCompactPinnedSpec_sound_pinnedVk_discharged (bs : ByteArray)
    (h : verifyEp1Tiling2ZkCompactPinnedSpec bs = true)
    (T : FixedTrace Goldilocks)
    (hT : fixedTraceOkZk pinnedTiling2ZkCompactSys T = true)
    (hRoot : pinnedTiling2ZkCompactKey.key.preprocessedCommit =
      some #[KeygenZk.fixedRootZk pinnedTiling2ZkCompactSys T]) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = pinnedTiling2ZkCompactVkBytes ∧
        ∃ P, outerProfileStrict true "compact-lb5" = some P ∧
          P.verifyCompactZkBytes pinnedTiling2ZkCompactVkBytes claimsBytes compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P pinnedTiling2ZkCompactVkBytes
            pinnedTiling2ZkCompactKey pinnedTiling2ZkCompactSys T) ∨
        (vkBytes ≠ pinnedTiling2ZkCompactVkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2ZkCompactVkBytes)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, hacc⟩ :=
    verifyEp1Tiling2ZkCompactPinnedSpec_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    outerVerify_zk_strict_sound_pinnedTiling2Compact_discharged hacc hdig T hT hRoot⟩

/-- **Frame-level pinned-VK-discharged 123.7-bit soundness of
`verifyEp1Tiling2ZkBalancedPinnedSpec`**. -/
theorem verifyEp1Tiling2ZkBalancedPinnedSpec_sound_pinnedVk_discharged (bs : ByteArray)
    (h : verifyEp1Tiling2ZkBalancedPinnedSpec bs = true)
    (T : FixedTrace Goldilocks)
    (hT : fixedTraceOkZk pinnedTiling2ZkBalancedSys T = true)
    (hRoot : pinnedTiling2ZkBalancedKey.key.preprocessedCommit =
      some #[KeygenZk.fixedRootZk pinnedTiling2ZkBalancedSys T]) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = pinnedTiling2ZkBalancedVkBytes ∧
        ∃ P, outerProfileStrict true "balanced-lb5" = some P ∧
          P.verifyCompactZkBytes pinnedTiling2ZkBalancedVkBytes claimsBytes compactBytes = true ∧
          OuterZkSoundImportedBits (123.7 : ℝ) P pinnedTiling2ZkBalancedVkBytes
            pinnedTiling2ZkBalancedKey pinnedTiling2ZkBalancedSys T) ∨
        (vkBytes ≠ pinnedTiling2ZkBalancedVkBytes ∧
          Blake3.hash vkBytes = Blake3.hash pinnedTiling2ZkBalancedVkBytes)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, -, hdig, hacc⟩ :=
    verifyEp1Tiling2ZkBalancedPinnedSpec_frame_accepts h
  exact ⟨vkBytes, claimsBytes, compactBytes, hframe,
    outerVerify_zk_strict_sound_pinnedTiling2Balanced_discharged hacc hdig T hT hRoot⟩

end PinnedKeysInKernel

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_pinnedVk_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_strict_sound_pinnedVk_bits_124

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.terminalOuterSoundBits124_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalOuterSoundBits124_of_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.outerVerify_zk_strict_sound_fixedBytes_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_strict_sound_fixedBytes_bits_123_7

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.terminalOuterZkSoundBits123_7_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalOuterZkSoundBits123_7_of_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_rejects_wrong_vk_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_rejects_wrong_vk_pure

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2ZkCompactPinnedSpec_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2ZkCompactPinnedSpec_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2ZkCompactPinnedSpec_sound_bits_123_7_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2ZkBalancedPinnedSpec_frame_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2ZkBalancedPinnedSpec_frame_accepts

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2ZkBalancedPinnedSpec_sound_bits_123_7_ep1

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.TerminalFixedRootWitness.of_outerKeyCheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TerminalFixedRootWitness.of_outerKeyCheck

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.TerminalOuterSoundBits124.discharge_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TerminalOuterSoundBits124.discharge_of_witness

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_sound_of_fixedRootWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_sound_of_fixedRootWitness

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_sound_of_fixedRootWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_sound_of_fixedRootWitness

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.pinnedTiling2CompactVkBytes_outerKeyCheckPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedTiling2CompactVkBytes_outerKeyCheckPinnedVk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.pinnedTiling2BalancedVkBytes_outerKeyCheckPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedTiling2BalancedVkBytes_outerKeyCheckPinnedVk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.pinnedTiling2FastLb5VkBytes_outerKeyCheckPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedTiling2FastLb5VkBytes_outerKeyCheckPinnedVk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.pinnedTiling2ZkCompactVkBytes_outerZkKeyCheckPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedTiling2ZkCompactVkBytes_outerZkKeyCheckPinnedVk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.pinnedTiling2ZkBalancedVkBytes_outerZkKeyCheckPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedTiling2ZkBalancedVkBytes_outerZkKeyCheckPinnedVk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.pinnedTiling2ZkFastLb5VkBytes_outerZkKeyCheckPinnedVk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedTiling2ZkFastLb5VkBytes_outerZkKeyCheckPinnedVk

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_sound_pinnedVk_discharged

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_sound_pinnedVk_discharged

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2ZkCompactPinnedSpec_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2ZkCompactPinnedSpec_sound_pinnedVk_discharged

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2ZkBalancedPinnedSpec_sound_pinnedVk_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2ZkBalancedPinnedSpec_sound_pinnedVk_discharged

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_pinnedTiling2FastLb5_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_strict_sound_pinnedTiling2FastLb5_discharged

/-- info: 'Ix.Cert.MultiStark.OuterCompiled.outerVerify_zk_strict_sound_pinnedTiling2FastLb5_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_strict_sound_pinnedTiling2FastLb5_discharged


end Ix.Cert.MultiStark.OuterCompiled

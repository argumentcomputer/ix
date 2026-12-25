import Ix.Cert.MultiStark.OuterTiling2CompiledPinned
import Ix.Cert.MultiStark.OuterCompiledPinnedSound
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.MultiStark.OuterZkSound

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

end Ix.Cert.MultiStark.OuterCompiled

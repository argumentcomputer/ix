import Ix.Cert.ProgramBridge.OuterTiling2FixedRoot
import Ix.Cert.ProgramBridge.Tiling2FastColumns
import Ix.Cert.MultiStark.OuterTiling2CompiledPinnedRoot
import Ix.Cert.MultiStark.OuterClaimTiling2PinnedRoot

/-! # The fixed-root hypothesis of the 4-hop key-pinning verifiers, from one root run (`Ix.Cert.ProgramBridge.OuterTiling2PinnedRootRun`)

`Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2*Pinned_sound_of_committedKey` state CertiFRI's
bound for the terminal outer circuit of an accepted 4-hop frame under two hypotheses on the
committed key that no run evaluates: `hT : KeyChecks.fixedTraceOk sys T = true` and
`hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`. Here both follow from one
Boolean, `tiling2FixedRootB p sys k.preprocessedCommit specs col`
(`Ix.Cert.ProgramBridge.OuterTiling2FixedRoot`): the shape check of the key against the fixed
matrices `specs`, the power-of-two check of its heights, and the key's commitment equal to the
streamed root of the columns `col`. The traces are `T := tiling2FixedTraceOfSpecs specs`.

## Statements (transparent keys)
* `terminalOuterSoundBits124_of_rootRun`: the step, for any profile name.
* `verifyEp1Tiling2CompactPinned_sound_of_rootRun`,
  `verifyEp1Tiling2BalancedPinned_sound_of_rootRun`: for any column source `col`, given `hcol`,
  the statement that `col` gives the columns of `specs`. `hcol` quantifies over every column, so
  it is not an evaluation: it has to be a theorem about the column source a runner uses.
* `verifyEp1Tiling2CompactPinned_sound_of_rootRun_specColumns`,
  `verifyEp1Tiling2BalancedPinned_sound_of_rootRun_specColumns`: the same with the columns read
  from `specs` as defined (`tilingFixedColumn`), where `hcol` holds by definition. Every remaining
  hypothesis is then an evaluation on the committed key bytes `key₀` and on `specs`: `hpin`, `hk`,
  `hdec`, `hsys` (`Scripts/CheckEp1Tiling2PinnedKeys.lean` evaluates them) and `hrun`, the one
  Boolean of a root run.

For the mixed layout of the tiling2 hops, `specs := tiling2MixedFixedSpecs S H HT wideUnits tables`
gives `T = tiling2MixedFixedTrace S H HT wideUnits tables` by definition (checked below), the
traces the multi-hop packages name.

## What this module does not do
* It evaluates nothing. When this was written no run had evaluated `tiling2FixedRootB` on a
  committed key; until one does, `hrun` is a hypothesis like `hT` and `hRoot` were.
* `specs` is arbitrary: the theorems hold for whichever fixed matrices make the Boolean true. That
  they are the fixed matrices of the layout the previous hop's verifier was arithmetized with is
  the business of the tiling2 assembly and is not claimed here.
* The conclusion keeps the second disjunct of the committed-key theorems: the frame's key bytes
  differ from `key₀` and have the same BLAKE3 digest.
* Hiding keys: `OuterTiling2FixedRoot` has no Boolean for the salted root
  (`KeygenZk.fixedRootZk`), so the hiding theorems of `OuterTiling2CompiledPinnedRoot` keep their
  `hT` and `hRoot` as hypotheses.
* Nothing new about hops 1 to 3, the claims or the envelope header.

Axioms: `[propext, Classical.choice, Quot.sound]`, fenced at the end of the file. -/

set_option autoImplicit false

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Ep1Claim
open Aiur.Tiling hiding Circuit Lookup System

/-- The columns read from `specs` as defined are the columns of `specs`: the hypothesis `hcol` of
`tiling2FixedRootB_root` for the column source
`fun ci c => tilingFixedColumn (specs.getD ci default) c`. -/
theorem tilingFixedColumn_getD (specs : List TilingFixedSpec) (ci : ℕ) (hci : ci < specs.length)
    (c : ℕ) :
    tilingFixedColumn (specs.getD ci default) c = tilingFixedColumn (specs[ci]'hci) c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci, Option.getD_some]

/-- The traces of the mixed layout are the traces of its fixed matrices, by definition. -/
example (S : Periodic.Sharded Fp) (H HT : ℕ → ℕ) (wideUnits : List (Periodic.WideUnit Fp))
    (tables : List (Periodic.Compact Fp)) :
    tiling2FixedTraceOfSpecs (tiling2MixedFixedSpecs S H HT wideUnits tables) =
      tiling2MixedFixedTrace S H HT wideUnits tables := rfl

/-- **From one root Boolean on the committed key to the key of an accepted frame.**
`terminalOuterSoundBits124_of_committedKey` with its `hT` and `hRoot` supplied by
`tiling2FixedRootB_fixedTraceOk` and `tiling2FixedRootB_root`. -/
theorem terminalOuterSoundBits124_of_rootRun {profile : String}
    {vkBytes claimsBytes compactBytes key₀ : ByteArray}
    {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {specs : List TilingFixedSpec}
    {col : ℕ → ℕ → Array Goldilocks}
    (hsound : TerminalOuterSoundBits124 profile vkBytes claimsBytes compactBytes)
    (hhash : Blake3.hash vkBytes = Blake3.hash key₀)
    (hk : outerKeyCheckPinnedVk profile key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hcol : ∀ ci (hci : ci < specs.length), ∀ c < (specs[ci]'hci).width,
      col ci c = tilingFixedColumn (specs[ci]'hci) c)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit specs col = true) :
    (vkBytes = key₀ ∧ ∃ P, outerProfileStrict false profile = some P ∧
        P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
        OuterSoundImportedBits124 P key₀ k sys (tiling2FixedTraceOfSpecs specs)) ∨
      (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀) :=
  terminalOuterSoundBits124_of_committedKey hsound hhash hk hdec hsys
    (tiling2FixedRootB_fixedTraceOk hrun) (tiling2FixedRootB_root hcol hrun)

/-- **`verifyEp1Tiling2CompactPinned`, with the fixed-root hypothesis from one root run.** If the
verifier accepts `bs`, and the committed key bytes `key₀` hash to the pin (`hpin`), pass the
pinned-VK key check (`hk`), decode to `k` and `sys` (`hdec`, `hsys`), and the root Boolean holds
for fixed matrices `specs` and a source `col` of their columns (`hcol`, `hrun`), then `bs` decodes
to a frame whose key bytes are `key₀`, with CertiFRI's 124-bit bound for the terminal outer
circuit and the traces `tiling2FixedTraceOfSpecs specs`, or whose key bytes are a BLAKE3 collision
with `key₀`. Not covered: the meaning of the terminal circuit, that `specs` is the layout of the
previous hop, hops 1 to 3, the claims, the envelope header. -/
theorem verifyEp1Tiling2CompactPinned_sound_of_rootRun (bs : ByteArray)
    (h : verifyEp1Tiling2CompactPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {specs : List TilingFixedSpec}
    {col : ℕ → ℕ → Array Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hk : outerKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hcol : ∀ ci (hci : ci < specs.length), ∀ c < (specs[ci]'hci).width,
      col ci c = tilingFixedColumn (specs[ci]'hci) c)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit specs col = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys (tiling2FixedTraceOfSpecs specs)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1Tiling2CompactPinned_sound_of_committedKey bs h hpin hk hdec hsys
    (tiling2FixedRootB_fixedTraceOk hrun) (tiling2FixedRootB_root hcol hrun)

/-- **`verifyEp1Tiling2BalancedPinned`, with the fixed-root hypothesis from one root run.** As
`verifyEp1Tiling2CompactPinned_sound_of_rootRun`, at `"balanced-lb5"`. -/
theorem verifyEp1Tiling2BalancedPinned_sound_of_rootRun (bs : ByteArray)
    (h : verifyEp1Tiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {specs : List TilingFixedSpec}
    {col : ℕ → ℕ → Array Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hk : outerKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hcol : ∀ ci (hci : ci < specs.length), ∀ c < (specs[ci]'hci).width,
      col ci c = tilingFixedColumn (specs[ci]'hci) c)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit specs col = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys (tiling2FixedTraceOfSpecs specs)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1Tiling2BalancedPinned_sound_of_committedKey bs h hpin hk hdec hsys
    (tiling2FixedRootB_fixedTraceOk hrun) (tiling2FixedRootB_root hcol hrun)

/-- **`verifyEp1Tiling2CompactPinned`, every key hypothesis an evaluation.** As
`verifyEp1Tiling2CompactPinned_sound_of_rootRun`, with the columns read from `specs` as defined,
so that no hypothesis on the column source remains: `hpin`, `hk`, `hdec`, `hsys` are evaluations
on the committed key bytes, and `hrun` is the one Boolean of a root run on that key. -/
theorem verifyEp1Tiling2CompactPinned_sound_of_rootRun_specColumns (bs : ByteArray)
    (h : verifyEp1Tiling2CompactPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {specs : List TilingFixedSpec}
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hk : outerKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit specs
      (fun ci c => tilingFixedColumn (specs.getD ci default) c) = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys (tiling2FixedTraceOfSpecs specs)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1Tiling2CompactPinned_sound_of_rootRun bs h hpin hk hdec hsys
    (fun ci hci c _ => tilingFixedColumn_getD specs ci hci c) hrun

/-- **`verifyEp1Tiling2BalancedPinned`, every key hypothesis an evaluation.** As
`verifyEp1Tiling2CompactPinned_sound_of_rootRun_specColumns`, at `"balanced-lb5"`. -/
theorem verifyEp1Tiling2BalancedPinned_sound_of_rootRun_specColumns (bs : ByteArray)
    (h : verifyEp1Tiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {specs : List TilingFixedSpec}
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hk : outerKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit specs
      (fun ci c => tilingFixedColumn (specs.getD ci default) c) = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ claimsBytes compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys (tiling2FixedTraceOfSpecs specs)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1Tiling2BalancedPinned_sound_of_rootRun bs h hpin hk hdec hsys
    (fun ci hci c _ => tilingFixedColumn_getD specs ci hci c) hrun

/-! ## Claim-binding 4-hop EP1 verifiers (`verifyEp1ClaimTiling2*Pinned`) from one root run -/

/-- **`verifyEp1ClaimTiling2CompactPinned`, with the fixed-root hypothesis from one root run.**
Composes `verifyEp1ClaimTiling2CompactPinned_sound_of_committedKey` with
`tiling2FixedRootB_fixedTraceOk` and `tiling2FixedRootB_root`. -/
theorem verifyEp1ClaimTiling2CompactPinned_sound_of_rootRun (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {specs : List TilingFixedSpec}
    {col : ℕ → ℕ → Array Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hk : outerKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hcol : ∀ ci (hci : ci < specs.length), ∀ c < (specs[ci]'hci).width,
      col ci c = tilingFixedColumn (specs[ci]'hci) c)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit specs col = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys (tiling2FixedTraceOfSpecs specs)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1ClaimTiling2CompactPinned_sound_of_committedKey bs h hpin hk hdec hsys
    (tiling2FixedRootB_fixedTraceOk hrun) (tiling2FixedRootB_root hcol hrun)

/-- **`verifyEp1ClaimTiling2BalancedPinned`, with the fixed-root hypothesis from one root run.** -/
theorem verifyEp1ClaimTiling2BalancedPinned_sound_of_rootRun (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {specs : List TilingFixedSpec}
    {col : ℕ → ℕ → Array Goldilocks}
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hk : outerKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hcol : ∀ ci (hci : ci < specs.length), ∀ c < (specs[ci]'hci).width,
      col ci c = tilingFixedColumn (specs[ci]'hci) c)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit specs col = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys (tiling2FixedTraceOfSpecs specs)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1ClaimTiling2BalancedPinned_sound_of_committedKey bs h hpin hk hdec hsys
    (tiling2FixedRootB_fixedTraceOk hrun) (tiling2FixedRootB_root hcol hrun)

/-- **`verifyEp1ClaimTiling2CompactPinned`, every key hypothesis an evaluation.** -/
theorem verifyEp1ClaimTiling2CompactPinned_sound_of_rootRun_specColumns (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {specs : List TilingFixedSpec}
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hk : outerKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit specs
      (fun ci c => tilingFixedColumn (specs.getD ci default) c) = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys (tiling2FixedTraceOfSpecs specs)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1ClaimTiling2CompactPinned_sound_of_rootRun bs h hpin hk hdec hsys
    (fun ci hci c _ => tilingFixedColumn_getD specs ci hci c) hrun

/-- **`verifyEp1ClaimTiling2BalancedPinned`, every key hypothesis an evaluation.** -/
theorem verifyEp1ClaimTiling2BalancedPinned_sound_of_rootRun_specColumns (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {specs : List TilingFixedSpec}
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hk : outerKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit specs
      (fun ci c => tilingFixedColumn (specs.getD ci default) c) = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys (tiling2FixedTraceOfSpecs specs)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1ClaimTiling2BalancedPinned_sound_of_rootRun bs h hpin hk hdec hsys
    (fun ci hci c _ => tilingFixedColumn_getD specs ci hci c) hrun

/-! ## Fast-column (`Tiling2FastColumns`) & `--also` shared-root R2 discharge -/

/-- Decidable congruence predicate matching `Scripts/CheckTiling2FixedRoot.congrB`:
two terminal systems share `logBlowup`, circuit count, preprocessed-index presence, preprocessed
widths, and preprocessed heights, so `FixedRootStream.fixedRootStreamed_congr` equates their
streamed roots and allows a single `tiling2-fixed-root-check ... --also ...` run to discharge both
`"compact-lb5"` and `"balanced-lb5"`. -/
def tiling2FixedRootCongrB (sys sys' : System Goldilocks Digest) : Bool :=
  sys.fri.logBlowup == sys'.fri.logBlowup && sys.circuits.size == sys'.circuits.size &&
  (List.range sys.circuits.size).all fun ci =>
    (sys.preprocessedIndices.getD ci none).isNone ==
      (sys'.preprocessedIndices.getD ci none).isNone &&
    (sys.circuits.getD ci default).preprocessedWidth ==
      (sys'.circuits.getD ci default).preprocessedWidth &&
    (sys.circuits.getD ci default).preprocessedHeight ==
      (sys'.circuits.getD ci default).preprocessedHeight

theorem tiling2FixedRootCongrB_spec {sys sys' : System Goldilocks Digest}
    (h : tiling2FixedRootCongrB sys sys' = true) :
    sys.fri.logBlowup = sys'.fri.logBlowup ∧
    sys.circuits.size = sys'.circuits.size ∧
    ∀ ci < sys.circuits.size,
      (sys.preprocessedIndices.getD ci none).isNone =
        (sys'.preprocessedIndices.getD ci none).isNone ∧
      (sys.circuits.getD ci default).preprocessedWidth =
        (sys'.circuits.getD ci default).preprocessedWidth ∧
      (sys.circuits.getD ci default).preprocessedHeight =
        (sys'.circuits.getD ci default).preprocessedHeight := by
  simp only [tiling2FixedRootCongrB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1.1, h.1.2, fun ci hci =>
    ⟨(h.2 ci hci).1.1, (h.2 ci hci).1.2, (h.2 ci hci).2⟩⟩

/-- **Shared-root `--also` transfer for `tiling2FixedRootB`:** when a streamed root run succeeds on
`sys` (`commit`), any congruent system `sys'` (`tiling2FixedRootCongrB sys sys' = true`) with the
same commitment `commit' = commit` and passing its cheap shape/pow2 checks satisfies
`tiling2FixedRootB` at the exact same `specs` and `col` without re-running the streamed NTT/Merkle
computation. -/
theorem tiling2FixedRootB_transfer_of_congrB {p : FixedRootStream.StreamPar}
    {sys sys' : System Goldilocks Digest} {commit commit' : Option (Array Digest)}
    {specs : List TilingFixedSpec} {col : ℕ → ℕ → Array Goldilocks}
    (hrun : tiling2FixedRootB p sys commit specs col = true)
    (hcongr : tiling2FixedRootCongrB sys sys' = true)
    (hshape' : tiling2FixedShapeB sys' specs = true)
    (hpow2' : tiling2FixedPow2B sys' sys'.fri.logBlowup = true)
    (hcommit : commit' = commit) :
    tiling2FixedRootB p sys' commit' specs col = true := by
  obtain ⟨hlb, hn, hc⟩ := tiling2FixedRootCongrB_spec hcongr
  simp only [tiling2FixedRootB, Bool.and_eq_true, decide_eq_true_eq] at hrun ⊢
  refine ⟨⟨hshape', hpow2'⟩, ?_⟩
  rw [hcommit, hrun.2, FixedRootStream.fixedRootStreamed_congr p
    (fun ci => Nat.log2 (specs.getD ci default).rows) col hlb hn
    (fun ci hci => ⟨(hc ci hci).1, (hc ci hci).2.1⟩)]

/-- **Fast-column `--also` fixed-root discharge:** from a single `Tiling2FastColumns` streamed root
run on `sys` (`tiling2FastOkB S = true`, `tiling2FixedRootB ... = true`) plus the cheap `--also`
Booleans on `sys'`, discharges both `KeyChecks.fixedTraceOk sys'` and
`commit' = some #[FixedKeygen.fixedRoot sys' (tiling2MixedFixedTrace S H HT wideUnits tables)]`. -/
theorem tiling2FixedRootB_root_fast_transfer {p : FixedRootStream.StreamPar}
    {sys sys' : System Goldilocks Digest} {commit commit' : Option (Array Digest)}
    {S : Periodic.Sharded Fp} {H HT : ℕ → ℕ}
    {wideUnits : List (Periodic.WideUnit Fp)} {tables : List (Periodic.Compact Fp)}
    (hok : Tiling2FastColumns.tiling2FastOkB S = true)
    (hrun : tiling2FixedRootB p sys commit
      (tiling2MixedFixedSpecs S H HT wideUnits tables)
      (Tiling2FastColumns.col (Tiling2FastColumns.mk S H HT wideUnits tables)) = true)
    (hcongr : tiling2FixedRootCongrB sys sys' = true)
    (hshape' : tiling2FixedShapeB sys' (tiling2MixedFixedSpecs S H HT wideUnits tables) = true)
    (hpow2' : tiling2FixedPow2B sys' sys'.fri.logBlowup = true)
    (hcommit : commit' = commit) :
    KeyChecks.fixedTraceOk sys' (tiling2MixedFixedTrace S H HT wideUnits tables) = true ∧
    commit' = some #[FixedKeygen.fixedRoot sys' (tiling2MixedFixedTrace S H HT wideUnits tables)] := by
  have hrun' := tiling2FixedRootB_transfer_of_congrB hrun hcongr hshape' hpow2' hcommit
  exact ⟨tiling2FixedRootB_fixedTraceOk hrun', tiling2FixedRootB_root_fast hok hrun'⟩

/-- Construct a `TerminalFixedRootWitness` directly from the exact two Booleans evaluated by
`Scripts/CheckTiling2FixedRoot.lean` (`tiling2FastOkB` + `tiling2FixedRootB` with
`Tiling2FastColumns`). -/
def terminalFixedRootWitness_of_fastRootRun {profile : String} {pinnedVkDigest : Digest}
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar}
    {S : Periodic.Sharded Fp} {H HT : ℕ → ℕ}
    {wideUnits : List (Periodic.WideUnit Fp)} {tables : List (Periodic.Compact Fp)}
    (hpin : Blake3.hash key₀ = pinnedVkDigest)
    (hk : outerKeyCheckPinnedVk profile key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hok : Tiling2FastColumns.tiling2FastOkB S = true)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit
      (tiling2MixedFixedSpecs S H HT wideUnits tables)
      (Tiling2FastColumns.col (Tiling2FastColumns.mk S H HT wideUnits tables)) = true) :
    TerminalFixedRootWitness profile pinnedVkDigest where
  key₀ := key₀
  k := k
  sys := sys
  T := tiling2MixedFixedTrace S H HT wideUnits tables
  hpin := hpin
  hk := hk
  hdec := hdec
  hsys := hsys
  hT := tiling2FixedRootB_fixedTraceOk hrun
  hRoot := tiling2FixedRootB_root_fast hok hrun

/-- Construct a `TerminalFixedRootWitness` for an `--also` key (e.g., `"balanced-lb5"`) from a
single fast streamed root run on a congruent key (`"compact-lb5"`), avoiding a second ~3h
streamed root computation during Wave-R2. -/
def terminalFixedRootWitness_of_fastRootRun_also {profile : String} {pinnedVkDigest : Digest}
    {sys : System Goldilocks Digest} {commit : Option (Array Digest)}
    {key₀' : ByteArray} {k' : Key} {sys' : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar}
    {S : Periodic.Sharded Fp} {H HT : ℕ → ℕ}
    {wideUnits : List (Periodic.WideUnit Fp)} {tables : List (Periodic.Compact Fp)}
    (hpin' : Blake3.hash key₀' = pinnedVkDigest)
    (hk' : outerKeyCheckPinnedVk profile key₀' = true)
    (hdec' : decodeKey key₀' = some k') (hsys' : k'.toSystem = some sys')
    (hok : Tiling2FastColumns.tiling2FastOkB S = true)
    (hrun : tiling2FixedRootB p sys commit
      (tiling2MixedFixedSpecs S H HT wideUnits tables)
      (Tiling2FastColumns.col (Tiling2FastColumns.mk S H HT wideUnits tables)) = true)
    (hcongr : tiling2FixedRootCongrB sys sys' = true)
    (hshape' : tiling2FixedShapeB sys' (tiling2MixedFixedSpecs S H HT wideUnits tables) = true)
    (hpow2' : tiling2FixedPow2B sys' sys'.fri.logBlowup = true)
    (hcommit : k'.preprocessedCommit = commit) :
    TerminalFixedRootWitness profile pinnedVkDigest :=
  let h := tiling2FixedRootB_root_fast_transfer hok hrun hcongr hshape' hpow2' hcommit
  { key₀ := key₀'
    k := k'
    sys := sys'
    T := tiling2MixedFixedTrace S H HT wideUnits tables
    hpin := hpin'
    hk := hk'
    hdec := hdec'
    hsys := hsys'
    hT := h.1
    hRoot := h.2 }

/-- **`verifyEp1ClaimTiling2CompactPinned` discharged by one `CheckTiling2FixedRoot` fast run.** -/
theorem verifyEp1ClaimTiling2CompactPinned_sound_of_fastRootRun (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar}
    {S : Periodic.Sharded Fp} {H HT : ℕ → ℕ}
    {wideUnits : List (Periodic.WideUnit Fp)} {tables : List (Periodic.Compact Fp)}
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hk : outerKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hok : Tiling2FastColumns.tiling2FastOkB S = true)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit
      (tiling2MixedFixedSpecs S H HT wideUnits tables)
      (Tiling2FastColumns.col (Tiling2FastColumns.mk S H HT wideUnits tables)) = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "compact-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys
            (tiling2MixedFixedTrace S H HT wideUnits tables)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1ClaimTiling2CompactPinned_sound_of_committedKey bs h hpin hk hdec hsys
    (tiling2FixedRootB_fixedTraceOk hrun) (tiling2FixedRootB_root_fast hok hrun)

/-- **`verifyEp1ClaimTiling2BalancedPinned` discharged by one `CheckTiling2FixedRoot` fast run.** -/
theorem verifyEp1ClaimTiling2BalancedPinned_sound_of_fastRootRun (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar}
    {S : Periodic.Sharded Fp} {H HT : ℕ → ℕ}
    {wideUnits : List (Periodic.WideUnit Fp)} {tables : List (Periodic.Compact Fp)}
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hk : outerKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hok : Tiling2FastColumns.tiling2FastOkB S = true)
    (hrun : tiling2FixedRootB p sys k.preprocessedCommit
      (tiling2MixedFixedSpecs S H HT wideUnits tables)
      (Tiling2FastColumns.col (Tiling2FastColumns.mk S H HT wideUnits tables)) = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P key₀ k sys
            (tiling2MixedFixedTrace S H HT wideUnits tables)) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) :=
  verifyEp1ClaimTiling2BalancedPinned_sound_of_committedKey bs h hpin hk hdec hsys
    (tiling2FixedRootB_fixedTraceOk hrun) (tiling2FixedRootB_root_fast hok hrun)

/-- **`verifyEp1ClaimTiling2BalancedPinned` discharged from the `"compact-lb5"` fast root run via
`--also` congruence transfer:** proves both transparent 4-hop claim-binding verifiers are
discharged from a single `tiling2-fixed-root-check ... --also outer-stark-balanced-lb5.vk` run. -/
theorem verifyEp1ClaimTiling2BalancedPinned_sound_of_compactFastRootRun (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true)
    {sys : System Goldilocks Digest} {commit : Option (Array Digest)}
    {key₀' : ByteArray} {k' : Key} {sys' : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar}
    {S : Periodic.Sharded Fp} {H HT : ℕ → ℕ}
    {wideUnits : List (Periodic.WideUnit Fp)} {tables : List (Periodic.Compact Fp)}
    (hpin' : Blake3.hash key₀' = pinnedTiling2BalancedVkDigest)
    (hk' : outerKeyCheckPinnedVk "balanced-lb5" key₀' = true)
    (hdec' : decodeKey key₀' = some k') (hsys' : k'.toSystem = some sys')
    (hok : Tiling2FastColumns.tiling2FastOkB S = true)
    (hrun : tiling2FixedRootB p sys commit
      (tiling2MixedFixedSpecs S H HT wideUnits tables)
      (Tiling2FastColumns.col (Tiling2FastColumns.mk S H HT wideUnits tables)) = true)
    (hcongr : tiling2FixedRootCongrB sys sys' = true)
    (hshape' : tiling2FixedShapeB sys' (tiling2MixedFixedSpecs S H HT wideUnits tables) = true)
    (hpow2' : tiling2FixedPow2B sys' sys'.fri.logBlowup = true)
    (hcommit : k'.preprocessedCommit = commit) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀' ∧ ∃ P, outerProfileStrict false "balanced-lb5" = some P ∧
          P.verifyCompactSingleBytes key₀' (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          OuterSoundImportedBits124 P key₀' k' sys'
            (tiling2MixedFixedTrace S H HT wideUnits tables)) ∨
        (vkBytes ≠ key₀' ∧ Blake3.hash vkBytes = Blake3.hash key₀')) := by
  have htr := tiling2FixedRootB_root_fast_transfer hok hrun hcongr hshape' hpow2' hcommit
  exact verifyEp1ClaimTiling2BalancedPinned_sound_of_committedKey bs h hpin' hk' hdec' hsys'
    htr.1 htr.2

/-! ## Axiom fences -/

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1ClaimTiling2CompactPinned_sound_of_rootRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_sound_of_rootRun

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1ClaimTiling2BalancedPinned_sound_of_rootRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_sound_of_rootRun

/-- info: 'Ix.Cert.ProgramBridge.terminalOuterSoundBits124_of_rootRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalOuterSoundBits124_of_rootRun

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1Tiling2CompactPinned_sound_of_rootRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_sound_of_rootRun

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1Tiling2BalancedPinned_sound_of_rootRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_sound_of_rootRun

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1Tiling2CompactPinned_sound_of_rootRun_specColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2CompactPinned_sound_of_rootRun_specColumns

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1Tiling2BalancedPinned_sound_of_rootRun_specColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1Tiling2BalancedPinned_sound_of_rootRun_specColumns

/-- info: 'Ix.Cert.ProgramBridge.tiling2FixedRootB_transfer_of_congrB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2FixedRootB_transfer_of_congrB

/-- info: 'Ix.Cert.ProgramBridge.tiling2FixedRootB_root_fast_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2FixedRootB_root_fast_transfer

/-- info: 'Ix.Cert.ProgramBridge.terminalFixedRootWitness_of_fastRootRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalFixedRootWitness_of_fastRootRun

/-- info: 'Ix.Cert.ProgramBridge.terminalFixedRootWitness_of_fastRootRun_also' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalFixedRootWitness_of_fastRootRun_also

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1ClaimTiling2CompactPinned_sound_of_fastRootRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_sound_of_fastRootRun

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1ClaimTiling2BalancedPinned_sound_of_fastRootRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_sound_of_fastRootRun

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1ClaimTiling2BalancedPinned_sound_of_compactFastRootRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_sound_of_compactFastRootRun

end Ix.Cert.ProgramBridge

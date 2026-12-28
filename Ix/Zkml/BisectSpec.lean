/-
  `Ix.Zkml.BisectSpec`: Formal `Ix-Bisect` Interactive Dispute State Machine & Soundness Proofs.

  Formalizes the `⌈log2 L⌉`-round interactive binary bisection dispute protocol over
  committed `layerMerkleRoot` boundaries `[h_0, h_1, ..., h_L]` (`5–7` rounds for 32–80
  transformer layers vs `opML`'s `~30` MIPS FPVM rounds), settled by a single-layer
  `IxCCAiurZkml` Pure-`v7` + `CertiWHIR` ZK (`F9 05`) fraud proof that hides private weights.

  Core machine-checked theorems:
  - `bisect_terminates_in_log_rounds`: every dispute run converges in at most `⌈log2 L⌉`
    rounds (exact `k` rounds when `L = 2^k`: `5` for 32 layers, `6` for 64, `≤ 7` for 80).
  - `bisect_isolates_divergent_layer`: whenever `h_0 = h'_0` (agreed input) and
    `h_L ≠ h'_L` (disputed output), the honest challenger isolates a concrete layer `ℓ < L`
    where `h_ℓ = h'_ℓ` and `h_{ℓ+1} ≠ h'_{ℓ+1}` (and uniquely isolates `ℓ*` when corruption
    begins at layer `ℓ*`), while an honest defender isolates a true layer transition against
    any arbitrary challenger strategy.
  - `bisect_single_layer_zk_verdict_sound` & `bisect_single_layer_zk_verdict_complete`:
    settling the isolated layer `ℓ` via a single-layer ZK proof over public boundary digests
    `(modelCommitId, configHash, ℓ, h_ℓ, h_{ℓ+1})` is both sound against every dishonest
    defender and complete for every honest defender while never exposing private weights.

  Zero `sorry`, zero `native_decide`/`bv_decide`, Mathlib-free Lean 4, standard axioms only.
-/

module

public import Ix.Crypto.Blake2b512
public import Ix.Zkml.LayerMerkle
public import Ix.Zkml.Receipt

set_option autoImplicit false

@[expose] public section

namespace Ix.Zkml

open Ix.Crypto.Blake2b512

/-! ## Interactive Bisection State Machine -/

/-- Branch selected by the challenger after inspecting the defender's revealed midpoint digest. -/
inductive BisectBranch where
  /-- Challenger disagrees with defender at `mid`: recurse into left half `[lo, mid]`. -/
  | goLeft
  /-- Challenger agrees with defender at `mid`: recurse into right half `[mid, hi]`. -/
  | goRight
  deriving BEq, DecidableEq, Repr

/-- State of an active `Ix-Bisect` dispute over `[lo, hi] ⊆ [0, numLayers]`. -/
structure BisectState where
  numLayers : Nat
  lo : Nat
  hi : Nat
  round : Nat
  loDigest : Digest64
  hiDefDigest : Digest64
  hiChalDigest : Digest64
  deriving BEq, DecidableEq, Repr

namespace BisectState

/-- Canonical bisection midpoint `lo + (hi - lo) / 2`.
Satisfies `lo < mid < hi` whenever `hi - lo ≥ 2`, splitting `w = hi - lo` into
left width `⌊w / 2⌋` and right width `⌈w / 2⌉ = (w + 1) / 2`. -/
@[inline] def midpoint (s : BisectState) : Nat :=
  s.lo + (s.hi - s.lo) / 2

/-- True iff the dispute interval has narrowed to a single layer (`hi - lo ≤ 1`). -/
@[inline] def isResolved (s : BisectState) : Bool :=
  s.hi - s.lo ≤ 1

/-- Construct the initial dispute state spanning `[0, numLayers]`. -/
def initial (numLayers : Nat) (inputDigest defOutDigest chalOutDigest : Digest64) : BisectState :=
  {
    numLayers := numLayers
    lo := 0
    hi := numLayers
    round := 0
    loDigest := inputDigest
    hiDefDigest := defOutDigest
    hiChalDigest := chalOutDigest
  }

end BisectState

/-- Outcome of running the interactive bisection protocol to completion. -/
inductive BisectOutcome where
  /-- Dispute converged to a single layer `[final.lo, final.hi]` with `final.hi = final.lo + 1`. -/
  | isolated (final : BisectState)
  /-- Defender failed to open `mid` against `layerMerkleRoot` at `round` (immediate challenger win). -/
  | defenderForfeit (round mid : Nat) (err : Option LayerMerkleError)
  /-- Initial dispute parameters were malformed (`numLayers = 0` or `defOut == chalOut`). -/
  | invalidInitialDispute
  deriving BEq, DecidableEq, Repr

/-- Defender midpoint reply oracle: given `mid`, returns `(defDigest_mid, opening_mid)` or `none` (timeout). -/
abbrev DefenderOracle := Nat → Option (Digest64 × LayerOpening)

/-- Challenger branch decision oracle: given `(mid, defMidDigest)`, returns `(branch, chalMidDigest)`. -/
abbrev ChallengerOracle := Nat → Digest64 → BisectBranch × Digest64

/-- Honest defender oracle backed by committed boundary array `boundaries` (`size = numLayers + 1`). -/
def honestDefenderOf (boundaries : Array Digest64) : DefenderOracle := fun mid =>
  if h : mid < boundaries.size then
    match openLayer boundaries mid with
    | some op => some (boundaries[mid]'h, op)
    | none => none
  else
    none

/-- Honest challenger strategy: agrees at `mid` → inspect right half `[mid, hi]`;
disagrees at `mid` → inspect left half `[lo, mid]`. -/
def honestChallenger (chalTrace : Nat → Digest64) : ChallengerOracle := fun mid defMid =>
  let chalMid := chalTrace mid
  if defMid = chalMid then (.goRight, chalMid) else (.goLeft, chalMid)

/-- Execute one bisection round from unresolved state `s` (`hi - lo ≥ 2`).
Verifies the defender's Merkle opening at `mid` against `(expectedRoot, s.numLayers + 1)`
fail-closed before advancing the interval. -/
def bisectStep (expectedRoot : Digest64) (s : BisectState)
    (defender : DefenderOracle) (challenger : ChallengerOracle) :
    Except (Nat × Nat × Option LayerMerkleError) BisectState :=
  let mid := s.midpoint
  match defender mid with
  | none => .error (s.round, mid, none)
  | some (defMid, opening) =>
    if opening.leafIdx != mid then
      .error (s.round, mid, some (.leafIndexOutOfBounds opening.leafIdx (s.numLayers + 1)))
    else
      match verifyLayerOpening expectedRoot (s.numLayers + 1) defMid opening with
      | .error e => .error (s.round, mid, some e)
      | .ok () =>
        let (branch, chalMid) := challenger mid defMid
        match branch with
        | .goLeft =>
          .ok { s with
            hi := mid
            round := s.round + 1
            hiDefDigest := defMid
            hiChalDigest := chalMid
          }
        | .goRight =>
          .ok { s with
            lo := mid
            round := s.round + 1
            loDigest := defMid
          }

/-- Total interactive bisection loop terminating structurally on interval width `s.hi - s.lo`. -/
def runBisectAux (expectedRoot : Digest64) (s : BisectState)
    (defender : DefenderOracle) (challenger : ChallengerOracle) : BisectOutcome :=
  if _h : s.hi - s.lo ≤ 1 then
    .isolated s
  else
    match bisectStep expectedRoot s defender challenger with
    | .error (r, mid, err) => .defenderForfeit r mid err
    | .ok s' =>
      if _hlt : s'.hi - s'.lo < s.hi - s.lo then
        runBisectAux expectedRoot s' defender challenger
      else
        .invalidInitialDispute
termination_by s.hi - s.lo

/-- Top-level `Ix-Bisect` dispute runner starting from `[0, numLayers]`.
Requires `numLayers ≥ 1` and `defOutDigest ≠ chalOutDigest` (disputed output). -/
def runBisect (expectedRoot : Digest64) (numLayers : Nat)
    (inputDigest defOutDigest chalOutDigest : Digest64)
    (defender : DefenderOracle) (challenger : ChallengerOracle) : BisectOutcome :=
  if numLayers = 0 ∨ defOutDigest = chalOutDigest then
    .invalidInitialDispute
  else
    runBisectAux expectedRoot
      (BisectState.initial numLayers inputDigest defOutDigest chalOutDigest)
      defender challenger

/-! ## Step & Width Lemmas -/

private theorem bisectStep_width_and_bounds {expectedRoot : Digest64}
    {s s' : BisectState} {defender : DefenderOracle} {challenger : ChallengerOracle}
    (hge2 : 2 ≤ s.hi - s.lo) (hhi : s.hi ≤ s.numLayers)
    (hstep : bisectStep expectedRoot s defender challenger = .ok s') :
    s'.numLayers = s.numLayers ∧
    s'.round = s.round + 1 ∧
    s.lo ≤ s'.lo ∧ s'.lo < s'.hi ∧ s'.hi ≤ s.hi ∧ s'.hi ≤ s.numLayers ∧
    s'.hi - s'.lo ≤ (s.hi - s.lo + 1) / 2 ∧
    s'.hi - s'.lo < s.hi - s.lo ∧
    ((s'.lo = s.lo ∧ s'.hi = s.midpoint) ∨ (s'.lo = s.midpoint ∧ s'.hi = s.hi)) := by
  unfold bisectStep at hstep
  dsimp only at hstep
  cases hdef : defender s.midpoint with
  | none => simp [hdef] at hstep
  | some pair =>
    rcases pair with ⟨defMid, opening⟩
    simp only [hdef] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · cases hch : challenger s.midpoint defMid with
        | mk br chalMid =>
          simp only [hch] at hstep
          cases br <;> simp only [Except.ok.injEq] at hstep <;> subst hstep <;>
            (dsimp only; unfold BisectState.midpoint; refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              first | omega | (left; exact ⟨rfl, rfl⟩) | (right; exact ⟨rfl, rfl⟩))

private theorem runBisectAux_terminates_bound
    (expectedRoot : Digest64) (s : BisectState)
    (defender : DefenderOracle) (challenger : ChallengerOracle)
    (hlo : s.lo < s.hi) (hhi : s.hi ≤ s.numLayers) :
    match runBisectAux expectedRoot s defender challenger with
    | .isolated final =>
      final.numLayers = s.numLayers ∧
      s.lo ≤ final.lo ∧ final.hi = final.lo + 1 ∧ final.hi ≤ s.hi ∧
      final.round ≤ s.round + log2Ceil (s.hi - s.lo)
    | .defenderForfeit r _ _ =>
      r < s.round + log2Ceil (s.hi - s.lo)
    | .invalidInitialDispute => False := by
  induction hw : s.hi - s.lo using Nat.strongRecOn generalizing s with
  | ind w ih =>
    rw [runBisectAux.eq_def]
    by_cases h1 : s.hi - s.lo ≤ 1
    · simp only [h1, ↓reduceDIte]
      exact ⟨trivial, Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
    · simp only [h1, ↓reduceDIte]
      have hge2 : 2 ≤ s.hi - s.lo := by omega
      have hlog_eq : log2Ceil w = 1 + log2Ceil ((s.hi - s.lo + 1) / 2) := by
        rw [← hw]; exact log2Ceil_of_gt_one (by omega)
      cases hst : bisectStep expectedRoot s defender challenger with
      | error err =>
        rcases err with ⟨r, mid, merr⟩
        have hr : r = s.round := by
          unfold bisectStep at hst
          cases hdef : defender s.midpoint with
          | none => simp [hdef] at hst; exact hst.1.symm
          | some pair =>
            rcases pair with ⟨dm, op⟩
            simp only [hdef] at hst
            split at hst
            · simp at hst; exact hst.1.symm
            · split at hst
              · simp at hst; exact hst.1.symm
              · cases hch : challenger s.midpoint dm with
                | mk br cm => cases br <;> simp [hch] at hst
        simp only [hr]
        omega
      | ok s' =>
        have hb := bisectStep_width_and_bounds hge2 hhi hst
        obtain ⟨hnum, hround, hlo_le, hlt', hhi_le, hhi_n, hhalf, hstrict, _⟩ := hb
        simp only [hstrict, ↓reduceDIte]
        have hrec := ih (s'.hi - s'.lo) (by omega) s' hlt' (by rw [hnum]; exact hhi_n) rfl
        have hmono : log2Ceil (s'.hi - s'.lo) ≤ log2Ceil ((s.hi - s.lo + 1) / 2) :=
          log2Ceil_mono hhalf
        cases hres : runBisectAux expectedRoot s' defender challenger with
        | isolated final =>
          rw [hres] at hrec
          obtain ⟨fn, flo, fhi, fhi_le, fround⟩ := hrec
          refine ⟨by omega, by omega, fhi, by omega, by omega⟩
        | defenderForfeit r mid merr =>
          rw [hres] at hrec
          omega
        | invalidInitialDispute =>
          rw [hres] at hrec
          exact hrec

/-! ## Headline Theorem 1: `⌈log2 L⌉`-Round Termination -/

/-- **`bisect_terminates_in_log_rounds`**:
For EVERY layer count `L ≥ 1` and ANY (even adversarial!) defender and challenger
strategies, `Ix-Bisect` converges in at most `⌈log2 L⌉` rounds (`5` for 32 layers,
`6` for 64 layers, `7` for 80 layers — vs `opML`'s `~30` MIPS FPVM rounds):
- either converging to a single layer `ℓ < L` (`final.hi = ℓ + 1`) with `final.round ≤ log2Ceil L`,
- or catching a defender Merkle-opening forfeit strictly before round `log2Ceil L`. -/
theorem bisect_terminates_in_log_rounds
    (expectedRoot : Digest64) (L : Nat) (hL : 1 ≤ L)
    (inputDigest defOutDigest chalOutDigest : Digest64)
    (hdispute : defOutDigest ≠ chalOutDigest)
    (defender : DefenderOracle) (challenger : ChallengerOracle) :
    match runBisect expectedRoot L inputDigest defOutDigest chalOutDigest defender challenger with
    | .isolated final =>
      final.numLayers = L ∧
      final.lo < L ∧
      final.hi = final.lo + 1 ∧
      final.round ≤ log2Ceil L
    | .defenderForfeit r _ _ =>
      r < log2Ceil L
    | .invalidInitialDispute => False := by
  unfold runBisect
  have hcond : ¬ (L = 0 ∨ defOutDigest = chalOutDigest) := by
    intro h
    rcases h with h0 | heq
    · omega
    · exact hdispute heq
  simp only [hcond, ↓reduceIte]
  have haux := runBisectAux_terminates_bound expectedRoot
    (BisectState.initial L inputDigest defOutDigest chalOutDigest)
    defender challenger (by simp [BisectState.initial]; omega) (by simp [BisectState.initial])
  cases hres : runBisectAux expectedRoot
      (BisectState.initial L inputDigest defOutDigest chalOutDigest) defender challenger with
  | isolated final =>
    rw [hres] at haux
    simp only [BisectState.initial, Nat.sub_zero, Nat.zero_add] at haux
    obtain ⟨fn, _, fhi, fhi_le, fround⟩ := haux
    exact ⟨fn, by omega, fhi, fround⟩
  | defenderForfeit r mid merr =>
    rw [hres] at haux
    simp only [BisectState.initial, Nat.sub_zero, Nat.zero_add] at haux
    exact haux
  | invalidInitialDispute =>
    rw [hres] at haux
    exact haux

/-- Exact round count for power-of-two model depths (`L = 2^k`): every non-forfeiting
`Ix-Bisect` dispute converges in **exact `k` rounds** (e.g., exact `5` rounds for 32 layers). -/
private theorem runBisectAux_exact_rounds_pow2
    (expectedRoot : Digest64) (k : Nat) (s : BisectState)
    (defender : DefenderOracle) (challenger : ChallengerOracle)
    (hw : s.hi - s.lo = 2 ^ k) (hhi : s.hi ≤ s.numLayers) :
    ∀ final, runBisectAux expectedRoot s defender challenger = .isolated final →
      final.round = s.round + k := by
  induction k generalizing s with
  | zero =>
    intro final hres
    rw [runBisectAux.eq_def] at hres
    have h1 : s.hi - s.lo ≤ 1 := by simp at hw; omega
    simp only [h1, ↓reduceDIte, BisectOutcome.isolated.injEq] at hres
    subst hres; omega
  | succ k ih =>
    intro final hres
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hge2 : 2 ≤ s.hi - s.lo := by rw [hw, Nat.pow_succ]; omega
    have hnot1 : ¬ (s.hi - s.lo ≤ 1) := by omega
    rw [runBisectAux.eq_def] at hres
    simp only [hnot1, ↓reduceDIte] at hres
    cases hst : bisectStep expectedRoot s defender challenger with
    | error _ => simp [hst] at hres
    | ok s' =>
      simp only [hst] at hres
      have hb := bisectStep_width_and_bounds hge2 hhi hst
      obtain ⟨hnum, hround, _, _, _, hhi_n, _, hstrict, hsplit⟩ := hb
      simp only [hstrict, ↓reduceDIte] at hres
      have hw' : s'.hi - s'.lo = 2 ^ k := by
        rcases hsplit with ⟨hlo', hhi'⟩ | ⟨hlo', hhi'⟩
        · rw [hlo', hhi']; unfold BisectState.midpoint; rw [hw, Nat.pow_succ]; omega
        · rw [hlo', hhi']; unfold BisectState.midpoint; rw [hw, Nat.pow_succ]; omega
      have hrec := ih s' hw' (by rw [hnum]; exact hhi_n) final hres
      omega

theorem bisect_exact_rounds_pow2
    (expectedRoot : Digest64) (k : Nat)
    (inputDigest defOutDigest chalOutDigest : Digest64)
    (hdispute : defOutDigest ≠ chalOutDigest)
    (defender : DefenderOracle) (challenger : ChallengerOracle)
    (final : BisectState)
    (hres : runBisect expectedRoot (2 ^ k) inputDigest defOutDigest chalOutDigest defender challenger =
      .isolated final) :
    final.round = k := by
  unfold runBisect at hres
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hcond : ¬ (2 ^ k = 0 ∨ defOutDigest = chalOutDigest) := by
    intro h
    rcases h with h0 | heq
    · omega
    · exact hdispute heq
  simp only [hcond, ↓reduceIte] at hres
  have := runBisectAux_exact_rounds_pow2 expectedRoot k
    (BisectState.initial (2 ^ k) inputDigest defOutDigest chalOutDigest)
    defender challenger (by simp [BisectState.initial]) (by simp [BisectState.initial])
    final hres
  simpa [BisectState.initial] using this

/-! ## Headline Theorem 2: Divergent Layer Isolation -/

/-- A `DefenderOracle` is Merkle-bound to `boundaries` if every opening it returns that
passes `verifyLayerOpening` at index `mid` reveals `boundaries[mid]` (collision resistance
of `layerMerkleRoot` over `BLAKE2b-512`). -/
def MerkleBoundTo (expectedRoot : Digest64) (boundaries : Array Digest64)
    (defender : DefenderOracle) : Prop :=
  ∀ mid d op,
    defender mid = some (d, op) →
    op.leafIdx = mid →
    verifyLayerOpening expectedRoot boundaries.size d op = .ok () →
    ∃ h : mid < boundaries.size, d = boundaries[mid]'h

/-- The honest defender backed by `boundaries` is unconditionally `MerkleBoundTo boundaries`
(no collision-resistance assumption needed for the honest defender!). -/
theorem honestDefender_merkleBound (boundaries : Array Digest64) :
    MerkleBoundTo (layerMerkleRoot boundaries) boundaries (honestDefenderOf boundaries) := by
  intro mid d op hdef _ _
  unfold honestDefenderOf at hdef
  split at hdef
  · next hlt =>
    cases hop : openLayer boundaries mid with
    | none => simp [hop] at hdef
    | some op' =>
      simp [hop] at hdef
      exact ⟨hlt, hdef.1.symm⟩
  · cases hdef

private theorem runBisectAux_honestChallenger_invariant
    (expectedRoot : Digest64) (boundaries : Array Digest64) (chalTrace : Nat → Digest64)
    (defender : DefenderOracle) (hbound : MerkleBoundTo expectedRoot boundaries defender)
    (s : BisectState)
    (hsize : boundaries.size = s.numLayers + 1)
    (hlo_lt : s.lo < s.hi) (hhi_le : s.hi ≤ s.numLayers)
    (hlo_eq : s.loDigest = boundaries[s.lo]'(by omega))
    (hlo_agree : boundaries[s.lo]'(by omega) = chalTrace s.lo)
    (hhi_eq : s.hiDefDigest = boundaries[s.hi]'(by omega))
    (hhi_chal : s.hiChalDigest = chalTrace s.hi)
    (hhi_disagree : boundaries[s.hi]'(by omega) ≠ chalTrace s.hi) :
    ∀ final, runBisectAux expectedRoot s defender (honestChallenger chalTrace) = .isolated final →
      ∃ (hlo' : final.lo < boundaries.size) (hhi' : final.lo + 1 < boundaries.size),
        final.lo < s.numLayers ∧
        final.hi = final.lo + 1 ∧
        final.loDigest = boundaries[final.lo]'hlo' ∧
        final.hiDefDigest = boundaries[final.lo + 1]'hhi' ∧
        boundaries[final.lo]'hlo' = chalTrace final.lo ∧
        boundaries[final.lo + 1]'hhi' ≠ chalTrace (final.lo + 1) := by
  induction hw : s.hi - s.lo using Nat.strongRecOn generalizing s with
  | ind w ih =>
    intro final hres
    rw [runBisectAux.eq_def] at hres
    by_cases h1 : s.hi - s.lo ≤ 1
    · simp only [h1, ↓reduceDIte, BisectOutcome.isolated.injEq] at hres
      subst hres
      have hhi_eq_succ : s.hi = s.lo + 1 := by omega
      refine ⟨by omega, by omega, by omega, hhi_eq_succ, hlo_eq, ?_, hlo_agree, ?_⟩
      · simpa [hhi_eq_succ] using hhi_eq
      · simpa [hhi_eq_succ] using hhi_disagree
    · simp only [h1, ↓reduceDIte] at hres
      have hge2 : 2 ≤ s.hi - s.lo := by omega
      cases hst : bisectStep expectedRoot s defender (honestChallenger chalTrace) with
      | error _ => simp [hst] at hres
      | ok s' =>
        simp only [hst] at hres
        have hb := bisectStep_width_and_bounds hge2 hhi_le hst
        obtain ⟨hnum', _, _, hlt', _, hhi_n', _, hstrict, _⟩ := hb
        simp only [hstrict, ↓reduceDIte] at hres
        -- Unpack the defender's verified opening at `mid`.
        unfold bisectStep at hst
        dsimp only at hst
        cases hdef : defender s.midpoint with
        | none => simp [hdef] at hst
        | some pair =>
          rcases pair with ⟨defMid, opening⟩
          simp only [hdef] at hst
          split at hst
          · cases hst
          · next hidx =>
            have hidx_eq : opening.leafIdx = s.midpoint := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hidx
              exact hidx
            cases hv : verifyLayerOpening expectedRoot (s.numLayers + 1) defMid opening with
            | error _ => simp [hv] at hst
            | ok _ =>
              simp only [hv] at hst
              rw [← hsize] at hv
              have ⟨hmid_lt, hmid_eq⟩ := hbound s.midpoint defMid opening hdef hidx_eq hv
              unfold honestChallenger at hst
              dsimp only at hst
              by_cases hagree : defMid = chalTrace s.midpoint
              · simp only [hagree, ↓reduceIte, Except.ok.injEq] at hst
                subst hst
                have hrec := ih (s.hi - s.midpoint) (by unfold BisectState.midpoint; omega)
                  { s with lo := s.midpoint, round := s.round + 1, loDigest := chalTrace s.midpoint }
                  hsize (by dsimp only; unfold BisectState.midpoint; omega) hhi_le
                  (by rw [← hagree]; exact hmid_eq) (by rw [← hmid_eq]; exact hagree)
                  hhi_eq hhi_chal hhi_disagree rfl final hres
                exact hrec
              · simp only [hagree, ↓reduceIte, Except.ok.injEq] at hst
                subst hst
                have hrec := ih (s.midpoint - s.lo) (by unfold BisectState.midpoint; omega)
                  { s with hi := s.midpoint, round := s.round + 1, hiDefDigest := defMid, hiChalDigest := chalTrace s.midpoint }
                  hsize (by dsimp only; unfold BisectState.midpoint; omega)
                  (by dsimp only; unfold BisectState.midpoint; omega)
                  hlo_eq hlo_agree hmid_eq rfl (by rw [← hmid_eq]; exact hagree) rfl final hres
                exact hrec

/-- **`bisect_isolates_divergent_layer`**:
Whenever the defender's committed boundaries `defBoundaries` (`size = L + 1`, `L ≥ 1`)
agree with the challenger's trace on the input (`h_0 == h'_0`) and disagree on the output
(`h_L != h'_L`), running `Ix-Bisect` with the honest challenger strategy against ANY
Merkle-bound defender strategy either catches a Merkle-opening forfeit OR isolates a
concrete layer `ℓ < L` in at most `⌈log2 L⌉` rounds such that:
- `defBoundaries[ℓ] = chalTrace ℓ` (agreed layer input),
- `defBoundaries[ℓ + 1] ≠ chalTrace (ℓ + 1)` (disputed layer output), and
- `final.loDigest = defBoundaries[ℓ] ∧ final.hiDefDigest = defBoundaries[ℓ + 1]`. -/
theorem bisect_isolates_divergent_layer
    (defBoundaries : Array Digest64) (L : Nat) (hL : 1 ≤ L)
    (hsize : defBoundaries.size = L + 1)
    (chalTrace : Nat → Digest64)
    (h0 : defBoundaries[0]'(by omega) = chalTrace 0)
    (hL_neq : defBoundaries[L]'(by omega) ≠ chalTrace L)
    (defender : DefenderOracle)
    (hbound : MerkleBoundTo (layerMerkleRoot defBoundaries) defBoundaries defender) :
    match runBisect (layerMerkleRoot defBoundaries) L
        (defBoundaries[0]'(by omega)) (defBoundaries[L]'(by omega)) (chalTrace L)
        defender (honestChallenger chalTrace) with
    | .isolated final =>
      ∃ (hlo : final.lo < defBoundaries.size) (hhi : final.lo + 1 < defBoundaries.size),
        final.lo < L ∧
        final.hi = final.lo + 1 ∧
        final.round ≤ log2Ceil L ∧
        final.loDigest = defBoundaries[final.lo]'hlo ∧
        final.hiDefDigest = defBoundaries[final.lo + 1]'hhi ∧
        defBoundaries[final.lo]'hlo = chalTrace final.lo ∧
        defBoundaries[final.lo + 1]'hhi ≠ chalTrace (final.lo + 1)
    | .defenderForfeit r _ _ => r < log2Ceil L
    | .invalidInitialDispute => False := by
  have hterm := bisect_terminates_in_log_rounds (layerMerkleRoot defBoundaries) L hL
    (defBoundaries[0]'(by omega)) (defBoundaries[L]'(by omega)) (chalTrace L) hL_neq
    defender (honestChallenger chalTrace)
  unfold runBisect at hterm ⊢
  have hcond : ¬ (L = 0 ∨ defBoundaries[L]'(by omega) = chalTrace L) := by
    intro h
    rcases h with h0 | heq
    · omega
    · exact hL_neq heq
  simp only [hcond, ↓reduceIte] at hterm ⊢
  cases hres : runBisectAux (layerMerkleRoot defBoundaries)
      (BisectState.initial L (defBoundaries[0]'(by omega)) (defBoundaries[L]'(by omega)) (chalTrace L))
      defender (honestChallenger chalTrace) with
  | isolated final =>
    rw [hres] at hterm
    have hiso := runBisectAux_honestChallenger_invariant
      (layerMerkleRoot defBoundaries) defBoundaries chalTrace defender hbound
      (BisectState.initial L (defBoundaries[0]'(by omega)) (defBoundaries[L]'(by omega)) (chalTrace L))
      hsize (by simp [BisectState.initial]; omega) (by simp [BisectState.initial])
      rfl h0 rfl rfl hL_neq final hres
    obtain ⟨hlo, hhi, hlt, hsucc, hld, hhd, hag, hdis⟩ := hiso
    exact ⟨hlo, hhi, hlt, hsucc, hterm.2.2.2, hld, hhd, hag, hdis⟩
  | defenderForfeit r mid merr =>
    rw [hres] at hterm
    exact hterm
  | invalidInitialDispute =>
    rw [hres] at hterm
    exact hterm

/-- When corruption begins at a single unique layer `ℓ* < L` (`∀ i ≤ ℓ*, def[i] = chal[i]`
and `∀ i > ℓ*, def[i] ≠ chal[i]`), the isolated layer `ℓ` is **uniquely `ℓ = ℓ*`**. -/
theorem bisect_isolates_unique_corrupted_layer
    (defBoundaries : Array Digest64) (target : Nat)
    (chalTrace : Nat → Digest64)
    (hprefix : ∀ i, (hi : i < defBoundaries.size) → i ≤ target → defBoundaries[i]'hi = chalTrace i)
    (hsuffix : ∀ i, (hi : i < defBoundaries.size) → target < i → defBoundaries[i]'hi ≠ chalTrace i)
    (ell : Nat) (hlo : ell < defBoundaries.size) (hhi : ell + 1 < defBoundaries.size)
    (hag : defBoundaries[ell]'hlo = chalTrace ell)
    (hdis : defBoundaries[ell + 1]'hhi ≠ chalTrace (ell + 1)) :
    ell = target := by
  by_cases hlt : ell < target
  · exfalso
    exact hdis (hprefix (ell + 1) hhi (by omega))
  · by_cases hgt : target < ell
    · exfalso
      exact hsuffix ell hlo hgt hag
    · omega

/-- Honest defender invariant: against **ANY** (even arbitrarily malicious) challenger
strategy, the honest defender backed by `defBoundaries` NEVER forfeits and ALWAYS isolates
an adjacent pair `(defBoundaries[ℓ], defBoundaries[ℓ + 1])` in at most `⌈log2 L⌉` rounds. -/
private theorem runBisectAux_honestDefender_never_forfeits
    (boundaries : Array Digest64) (challenger : ChallengerOracle) (s : BisectState)
    (hsize : boundaries.size = s.numLayers + 1)
    (hlo_lt : s.lo < s.hi) (hhi_le : s.hi ≤ s.numLayers)
    (hlo_eq : s.loDigest = boundaries[s.lo]'(by omega))
    (hhi_eq : s.hiDefDigest = boundaries[s.hi]'(by omega)) :
    ∃ final,
      runBisectAux (layerMerkleRoot boundaries) s (honestDefenderOf boundaries) challenger =
        .isolated final ∧
      final.lo < s.numLayers ∧
      final.hi = final.lo + 1 ∧
      final.round ≤ s.round + log2Ceil (s.hi - s.lo) ∧
      ∃ (hlo' : final.lo < boundaries.size) (hhi' : final.lo + 1 < boundaries.size),
        final.loDigest = boundaries[final.lo]'hlo' ∧
        final.hiDefDigest = boundaries[final.lo + 1]'hhi' := by
  induction hw : s.hi - s.lo using Nat.strongRecOn generalizing s with
  | ind w ih =>
    rw [runBisectAux.eq_def]
    by_cases h1 : s.hi - s.lo ≤ 1
    · simp only [h1, ↓reduceDIte]
      have hsucc : s.hi = s.lo + 1 := by omega
      exact ⟨s, rfl, by omega, hsucc, by omega, by omega, by omega, hlo_eq, by simpa [hsucc] using hhi_eq⟩
    · simp only [h1, ↓reduceDIte]
      have hge2 : 2 ≤ s.hi - s.lo := by omega
      have hmid_lt : s.midpoint < boundaries.size := by unfold BisectState.midpoint; omega
      obtain ⟨op, hop, hver⟩ := layerMerkle_open_verify_sound boundaries s.midpoint hmid_lt
      have hop_idx : op.leafIdx = s.midpoint := by
        unfold openLayer at hop
        simp only [hmid_lt, ↓reduceIte, Option.some.injEq] at hop
        rw [← hop]
      have hdef : honestDefenderOf boundaries s.midpoint = some (boundaries[s.midpoint]'hmid_lt, op) := by
        unfold honestDefenderOf
        simp [hmid_lt, hop]
      have hver' : verifyLayerOpening (layerMerkleRoot boundaries) (s.numLayers + 1)
          (boundaries[s.midpoint]'hmid_lt) op = .ok () := by
        rwa [← hsize]
      have hlog_eq : log2Ceil w = 1 + log2Ceil ((s.hi - s.lo + 1) / 2) := by
        rw [← hw]; exact log2Ceil_of_gt_one (by omega)
      cases hch : challenger s.midpoint (boundaries[s.midpoint]'hmid_lt) with
      | mk br chalMid =>
        let sLeft : BisectState :=
          { s with hi := s.midpoint, round := s.round + 1, hiDefDigest := boundaries[s.midpoint]'hmid_lt, hiChalDigest := chalMid }
        let sRight : BisectState :=
          { s with lo := s.midpoint, round := s.round + 1, loDigest := boundaries[s.midpoint]'hmid_lt }
        have hstep : bisectStep (layerMerkleRoot boundaries) s (honestDefenderOf boundaries) challenger =
            .ok (match br with | .goLeft => sLeft | .goRight => sRight) := by
          unfold bisectStep
          cases br <;> simp [hdef, hop_idx, hver', hch, sLeft, sRight]
        rw [hstep]
        cases br
        · dsimp only
          have hstrict : sLeft.hi - sLeft.lo < s.hi - s.lo := by
            dsimp only [sLeft]; unfold BisectState.midpoint; omega
          simp only [hstrict, ↓reduceDIte]
          have hrec := ih (sLeft.hi - sLeft.lo) (by omega) sLeft
            hsize (by dsimp only [sLeft]; unfold BisectState.midpoint; omega)
            (by dsimp only [sLeft]; unfold BisectState.midpoint; omega)
            hlo_eq rfl rfl
          rcases hrec with ⟨final, hres, hlt, hsucc, hround, hlo', hhi', hld, hhd⟩
          have hmono : log2Ceil (sLeft.hi - sLeft.lo) ≤ log2Ceil ((s.hi - s.lo + 1) / 2) :=
            log2Ceil_mono (by dsimp only [sLeft]; unfold BisectState.midpoint; omega)
          have hround' : final.round ≤ s.round + 1 + log2Ceil (sLeft.hi - sLeft.lo) := hround
          exact ⟨final, hres, hlt, hsucc, by omega, hlo', hhi', hld, hhd⟩
        · dsimp only
          have hstrict : sRight.hi - sRight.lo < s.hi - s.lo := by
            dsimp only [sRight]; unfold BisectState.midpoint; omega
          simp only [hstrict, ↓reduceDIte]
          have hrec := ih (sRight.hi - sRight.lo) (by omega) sRight
            hsize (by dsimp only [sRight]; unfold BisectState.midpoint; omega) hhi_le
            rfl hhi_eq rfl
          rcases hrec with ⟨final, hres, hlt, hsucc, hround, hlo', hhi', hld, hhd⟩
          have hmono : log2Ceil (sRight.hi - sRight.lo) ≤ log2Ceil ((s.hi - s.lo + 1) / 2) :=
            log2Ceil_mono (by dsimp only [sRight]; unfold BisectState.midpoint; omega)
          have hround' : final.round ≤ s.round + 1 + log2Ceil (sRight.hi - sRight.lo) := hround
          exact ⟨final, hres, hlt, hsucc, by omega, hlo', hhi', hld, hhd⟩

/-! ## Headline Theorem 3: Single-Layer ZK Settlement Soundness & Completeness -/

/-- Public statement for single-layer `IxCCAiurZkml` Pure-`v7` + `CertiWHIR` ZK (`F9 05`)
dispute settlement. Notice private model weights `W` NEVER appear in `SingleLayerStatement` —
they remain private inside the prover's witness, bound only via `modelCommitId`! -/
structure SingleLayerStatement where
  modelCommitId : Digest64
  configHash : Digest64
  layerIdx : Nat
  inputDigest : Digest64
  outputDigest : Digest64
  deriving BEq, DecidableEq, Repr

/-- Abstract sound & complete single-layer ZK proof system (instantiated by `IxCCAiurZkml`
Pure-`v7` + `CertiWHIR` ZK `F9 05` over deterministic `IxNN` layer semantics). -/
structure SingleLayerZkSystem (Proof : Type) where
  /-- Exact deterministic layer transition function bound to `(modelCommitId, configHash)`. -/
  layerTransition : Digest64 → Digest64 → Nat → Digest64 → Digest64
  /-- Executable single-layer ZK verifier (`verify-v7` / `verify-whir`). -/
  verify : SingleLayerStatement → Proof → Bool
  /-- Soundness: an accepted ZK proof implies exact deterministic layer transition. -/
  sound : ∀ stmt p, verify stmt p = true →
    layerTransition stmt.modelCommitId stmt.configHash stmt.layerIdx stmt.inputDigest = stmt.outputDigest
  /-- Completeness: any true layer transition admits a valid ZK proof (hiding private weights). -/
  complete : ∀ stmt,
    layerTransition stmt.modelCommitId stmt.configHash stmt.layerIdx stmt.inputDigest = stmt.outputDigest →
    ∃ p, verify stmt p = true

/-- Canonical deterministic trace generated by iteratively applying `zk.layerTransition`. -/
def canonicalTrace {Proof : Type} (zk : SingleLayerZkSystem Proof)
    (modelCommitId configHash inputDigest : Digest64) : Nat → Digest64
  | 0     => inputDigest
  | i + 1 => zk.layerTransition modelCommitId configHash i
      (canonicalTrace zk modelCommitId configHash inputDigest i)

/-- Final settlement verdict after `Ix-Bisect` isolates a single layer `ℓ`. -/
inductive DisputeVerdict where
  | defenderWins
  | challengerWins (reason : String)
  deriving BEq, DecidableEq, Repr

/-- Executable single-layer dispute settlement verifier.
Fail-closed checks:
1. Admits ONLY `VerificationTier.ixBisect` receipts (rejects `IxSlpAudit` and `FullZk`);
2. Verifies `final.hi = final.lo + 1` and `final.lo < receipt.numLayers.toNat`;
3. Verifies Merkle openings of `final.lo` (`final.loDigest`) and `final.lo + 1` (`final.hiDefDigest`)
   against `receipt.layerMerkleRoot` with `expectedTotalLeaves = receipt.numLayers.toNat + 1`;
4. Verifies boundary anchor openings `h_0 = receipt.inputHash` and `h_L = receipt.outputHash`;
5. Verifies the single-layer ZK proof for `⟨modelCommitId, configHash, final.lo, final.loDigest, final.hiDefDigest⟩`. -/
def settleDispute {Proof : Type} (zk : SingleLayerZkSystem Proof)
    (receipt : IxInferenceReceipt) (final : BisectState)
    (open0 openL openLo openHi : LayerOpening) (proof : Proof) : DisputeVerdict :=
  match admitReceipt .bisectDispute receipt with
  | .error _ => .challengerWins "receipt tier not IxBisect"
  | .ok () =>
    let L := receipt.numLayers.toNat
    if L == 0 || final.hi != final.lo + 1 || final.lo ≥ L then
      .challengerWins "invalid isolated interval"
    else if open0.leafIdx != 0 || openL.leafIdx != L ||
            openLo.leafIdx != final.lo || openHi.leafIdx != final.lo + 1 then
      .challengerWins "opening leaf index mismatch"
    else
      match verifyLayerOpening receipt.layerMerkleRoot (L + 1) receipt.inputHash open0,
            verifyLayerOpening receipt.layerMerkleRoot (L + 1) receipt.outputHash openL,
            verifyLayerOpening receipt.layerMerkleRoot (L + 1) final.loDigest openLo,
            verifyLayerOpening receipt.layerMerkleRoot (L + 1) final.hiDefDigest openHi with
      | .ok (), .ok (), .ok (), .ok () =>
        let stmt : SingleLayerStatement := {
          modelCommitId := receipt.modelCommitId
          configHash := receipt.configHash
          layerIdx := final.lo
          inputDigest := final.loDigest
          outputDigest := final.hiDefDigest
        }
        if zk.verify stmt proof then
          .defenderWins
        else
          .challengerWins "single-layer ZK fraud proof rejected"
      | _, _, _, _ => .challengerWins "layerMerkleRoot opening verification failed"

/-- **`bisect_single_layer_zk_verdict_sound`**:
If a dishonest defender issues an `IxBisect` receipt committing `defBoundaries` whose
input matches (`defBoundaries[0] = inputHash`) but whose output disagrees with the canonical
deterministic trace (`defBoundaries[L] ≠ trueTrace L`), and the challenger runs the honest
bisection strategy against any Merkle-bound defender:
1. Either the defender forfeits during bisection in `< ⌈log2 L⌉` rounds, OR
2. Bisection isolates a layer `ℓ < L` in `≤ ⌈log2 L⌉` rounds for which **NO single-layer
   ZK proof `proof` can cause `settleDispute` to return `.defenderWins`**! -/
theorem bisect_single_layer_zk_verdict_sound {Proof : Type}
    (zk : SingleLayerZkSystem Proof)
    (receipt : IxInferenceReceipt)
    (defBoundaries : Array Digest64)
    (hL : 1 ≤ receipt.numLayers.toNat)
    (hsize : defBoundaries.size = receipt.numLayers.toNat + 1)
    (hroot : receipt.layerMerkleRoot = layerMerkleRoot defBoundaries)
    (h0 : defBoundaries[0]'(by omega) = receipt.inputHash)
    (hL_out : defBoundaries[receipt.numLayers.toNat]'(by omega) = receipt.outputHash)
    (hdishonest : receipt.outputHash ≠
      canonicalTrace zk receipt.modelCommitId receipt.configHash receipt.inputHash
        receipt.numLayers.toNat)
    (defender : DefenderOracle)
    (hbound : MerkleBoundTo receipt.layerMerkleRoot defBoundaries defender) :
    let trueTrace := canonicalTrace zk receipt.modelCommitId receipt.configHash receipt.inputHash
    match runBisect receipt.layerMerkleRoot receipt.numLayers.toNat
        receipt.inputHash receipt.outputHash (trueTrace receipt.numLayers.toNat)
        defender (honestChallenger trueTrace) with
    | .isolated final =>
      final.round ≤ log2Ceil receipt.numLayers.toNat ∧
      ∀ open0 openL openLo openHi (proof : Proof),
        settleDispute zk receipt final open0 openL openLo openHi proof ≠ .defenderWins
    | .defenderForfeit r _ _ => r < log2Ceil receipt.numLayers.toNat
    | .invalidInitialDispute => False := by
  dsimp only
  let L := receipt.numLayers.toNat
  let trueTrace := canonicalTrace zk receipt.modelCommitId receipt.configHash receipt.inputHash
  have h0_tr : defBoundaries[0]'(by omega) = trueTrace 0 := by
    rw [h0]; rfl
  have hL_neq : defBoundaries[L]'(by omega) ≠ trueTrace L := by
    rw [hL_out]; exact hdishonest
  rw [hroot] at hbound
  have hiso := bisect_isolates_divergent_layer defBoundaries L hL hsize trueTrace
    h0_tr hL_neq defender hbound
  have hrun_eq :
      runBisect receipt.layerMerkleRoot L receipt.inputHash receipt.outputHash (trueTrace L)
        defender (honestChallenger trueTrace) =
      runBisect (layerMerkleRoot defBoundaries) L
        (defBoundaries[0]'(by omega)) (defBoundaries[L]'(by omega)) (trueTrace L)
        defender (honestChallenger trueTrace) := by
    rw [hroot, h0, hL_out]
  rw [hrun_eq]
  cases hres : runBisect (layerMerkleRoot defBoundaries) L
      (defBoundaries[0]'(by omega)) (defBoundaries[L]'(by omega)) (trueTrace L)
      defender (honestChallenger trueTrace) with
  | isolated final =>
    rw [hres] at hiso
    obtain ⟨hlo_lt, hhi_lt, hlt_L, hsucc, hrounds, hlo_dig, hhi_dig, hag, hdis⟩ := hiso
    refine ⟨hrounds, ?_⟩
    intro open0 openL openLo openHi proof hwin
    unfold settleDispute at hwin
    cases hadm : admitReceipt .bisectDispute receipt with
    | error _ => simp [hadm] at hwin
    | ok _ =>
      simp only [hadm] at hwin
      split at hwin
      · cases hwin
      · split at hwin
        · cases hwin
        · split at hwin
          · next hzk_ok =>
            split at hwin
            · next htrue =>
              have htrans := zk.sound
                ⟨receipt.modelCommitId, receipt.configHash, final.lo, final.loDigest, final.hiDefDigest⟩
                proof htrue
              -- Since `final.loDigest = defBoundaries[final.lo] = trueTrace final.lo`,
              -- `layerTransition ... final.lo final.loDigest = trueTrace (final.lo + 1)`.
              have hstep_true :
                  zk.layerTransition receipt.modelCommitId receipt.configHash final.lo
                    final.loDigest = trueTrace (final.lo + 1) := by
                rw [hlo_dig, hag]; rfl
              rw [hstep_true, hhi_dig] at htrans
              exact hdis htrans.symm
            · cases hwin
          · cases hwin
  | defenderForfeit r mid merr =>
    rw [hres] at hiso
    exact hiso
  | invalidInitialDispute =>
    rw [hres] at hiso
    exact hiso

/-- **`bisect_single_layer_zk_verdict_complete`**:
If an honest defender issues a valid `IxBisect` receipt committing the canonical deterministic
trace `defBoundaries` (`∀ i ≤ L, defBoundaries[i] = trueTrace i`), then against **ANY**
(even arbitrarily malicious!) challenger strategy `challenger` asserting `chalOut ≠ outputHash`:
1. `Ix-Bisect` converges to a single layer `final` in at most `⌈log2 L⌉` rounds (zero forfeits), AND
2. There exist canonical Merkle openings and a single-layer ZK proof `proof` (hiding private
   weights!) such that `settleDispute` returns **`.defenderWins`**. -/
theorem bisect_single_layer_zk_verdict_complete {Proof : Type}
    (zk : SingleLayerZkSystem Proof)
    (receipt : IxInferenceReceipt)
    (defBoundaries : Array Digest64)
    (htier : receipt.tier = .ixBisect)
    (hL : 1 ≤ receipt.numLayers.toNat)
    (hsize : defBoundaries.size = receipt.numLayers.toNat + 1)
    (hroot : receipt.layerMerkleRoot = layerMerkleRoot defBoundaries)
    (hhonest : ∀ i, (hi : i < defBoundaries.size) →
      defBoundaries[i]'hi =
        canonicalTrace zk receipt.modelCommitId receipt.configHash receipt.inputHash i)
    (hout : receipt.outputHash = defBoundaries[receipt.numLayers.toNat]'(by omega))
    (chalOutDigest : Digest64) (hdispute : receipt.outputHash ≠ chalOutDigest)
    (challenger : ChallengerOracle) :
    ∃ (final : BisectState) (open0 openL openLo openHi : LayerOpening) (proof : Proof),
      runBisect receipt.layerMerkleRoot receipt.numLayers.toNat
        receipt.inputHash receipt.outputHash chalOutDigest
        (honestDefenderOf defBoundaries) challenger = .isolated final ∧
      final.round ≤ log2Ceil receipt.numLayers.toNat ∧
      settleDispute zk receipt final open0 openL openLo openHi proof = .defenderWins := by
  have h0_eq : receipt.inputHash = defBoundaries[0]'(by omega) := by
    have := hhonest 0 (by omega)
    simpa [canonicalTrace] using this.symm
  have hrun := runBisectAux_honestDefender_never_forfeits defBoundaries challenger
    (BisectState.initial receipt.numLayers.toNat receipt.inputHash receipt.outputHash chalOutDigest)
    hsize (by simp [BisectState.initial]; omega) (by simp [BisectState.initial])
    (by simp [BisectState.initial, h0_eq]) (by simp [BisectState.initial, hout])
  rcases hrun with ⟨final, hres, hlt, hsucc, hround, hlo', hhi', hlo_dig, hhi_dig⟩
  obtain ⟨op0, hop0, hv0⟩ := layerMerkle_open_verify_sound defBoundaries 0 (by omega)
  obtain ⟨opL, hopL, hvL⟩ := layerMerkle_open_verify_sound defBoundaries receipt.numLayers.toNat (by omega)
  obtain ⟨opLo, hopLo, hvLo⟩ := layerMerkle_open_verify_sound defBoundaries final.lo hlo'
  obtain ⟨opHi, hopHi, hvHi⟩ := layerMerkle_open_verify_sound defBoundaries (final.lo + 1) hhi'
  have htrans :
      zk.layerTransition receipt.modelCommitId receipt.configHash final.lo final.loDigest =
        final.hiDefDigest := by
    rw [hlo_dig, hhi_dig, hhonest final.lo hlo', hhonest (final.lo + 1) hhi']
    rfl
  obtain ⟨proof, hproof⟩ := zk.complete
    ⟨receipt.modelCommitId, receipt.configHash, final.lo, final.loDigest, final.hiDefDigest⟩
    htrans
  refine ⟨final, op0, opL, opLo, opHi, proof, ?_, by simpa [BisectState.initial] using hround, ?_⟩
  · unfold runBisect
    have hcond : ¬ (receipt.numLayers.toNat = 0 ∨ receipt.outputHash = chalOutDigest) := by
      intro h
      rcases h with h0 | heq
      · omega
      · exact hdispute heq
    simp only [hcond, ↓reduceIte, hroot]
    exact hres
  · have hidx0 : op0.leafIdx = 0 := by
      unfold openLayer at hop0; simp [show 0 < defBoundaries.size by omega] at hop0; rw [← hop0]
    have hidxL : opL.leafIdx = receipt.numLayers.toNat := by
      unfold openLayer at hopL; simp [show receipt.numLayers.toNat < defBoundaries.size by omega] at hopL; rw [← hopL]
    have hidxLo : opLo.leafIdx = final.lo := by
      unfold openLayer at hopLo; simp [hlo'] at hopLo; rw [← hopLo]
    have hidxHi : opHi.leafIdx = final.lo + 1 := by
      unfold openLayer at hopHi; simp [hhi'] at hopHi; rw [← hopHi]
    have hv0' : verifyLayerOpening receipt.layerMerkleRoot (receipt.numLayers.toNat + 1) receipt.inputHash op0 = .ok () := by
      rw [hroot, ← hsize, h0_eq]; exact hv0
    have hvL' : verifyLayerOpening receipt.layerMerkleRoot (receipt.numLayers.toNat + 1) receipt.outputHash opL = .ok () := by
      rw [hroot, ← hsize, hout]; exact hvL
    have hvLo' : verifyLayerOpening receipt.layerMerkleRoot (receipt.numLayers.toNat + 1) final.loDigest opLo = .ok () := by
      rw [hroot, ← hsize, hlo_dig]; exact hvLo
    have hvHi' : verifyLayerOpening receipt.layerMerkleRoot (receipt.numLayers.toNat + 1) final.hiDefDigest opHi = .ok () := by
      rw [hroot, ← hsize, hhi_dig]; exact hvHi
    unfold settleDispute
    have hadm : admitReceipt .bisectDispute receipt = .ok () := by simp [admitReceipt, htier]
    have hLnz : receipt.numLayers.toNat ≠ 0 := by omega
    have hnotge : ¬ (receipt.numLayers.toNat ≤ final.lo) := by
      simp only [BisectState.initial] at hlt; omega
    simp [hadm, hLnz, hsucc, hnotge, hidx0, hidxL, hidxLo, hidxHi, hv0', hvL', hvLo', hvHi', hproof]

end Ix.Zkml

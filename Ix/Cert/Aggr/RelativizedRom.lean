import Ix.Cert.Aggr.MultiStarkAggrPcd
import CryptixProofs.CertiFRI.P3.DigestCard

set_option autoImplicit false
set_option exponentiation.threshold 300

/-! # Simultaneous Relativized-ROM Recursion Engine (`Ix.Cert.Aggr.RelativizedRom`)

Provides a named, adversary-independent, depth-independent PCD soundness engine in the relativized
random-oracle model (ROM), built directly over `Cryptix.CertiFRI.Oracle` (`OracleComp`, `Log`, `Outcome`,
`prob`) and `Ix.Cert.Aggr.Recursion` (`RomVerifier`, `RecSystem`, `CallsLogged`, `Accepts`,
`AcceptedSound`, `nodeAt`).

## Overview

1. **Simultaneous knowledge soundness (`BadLog`, `SimKnowledgeSound`, `SimKnowledgeSoundLoad`,
   `SimKnowledgeSoundAfter`, `SimKnowledgeSoundAfterLoad`):**
   `BadLog V Good l` states that the log `l` already supports a self-contained accepting
   verification `Outcome (V.verifyM n) l true l` (making no fresh queries) of some node `n` whose
   extracted witness fails `Good l n`.
   * Standard `KnowledgeSoundAfter` implies `SimKnowledgeSoundAfter` via `prob_le_experiment_after`
     and classical witness selection (`simKnowledgeSoundAfter_of_knowledgeSoundAfter`), with no
     branching-factor or tree-size loss.
   * CertiFRI's simultaneous tight weak-verifier theorem
     (`verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`)
     directly supplies `SimKnowledgeSoundLoad` for `twoKeyVerifierWeak` and `twoKeyGood`
     (`twoKeyWeak_simKnowledgeSoundLoad`), preserving the exact load-bounded 123-bit rate without
     rerunning setup.
2. **Relativized oracle consistency & the single-query unlogged-call bound:**
   * `OracleConsistent T G` asserts that every `(x, y)` resolved by `T.dlookup` satisfies `G x = y`.
   * `Relativized R` asks that for every node `n` accepted by `R.verifier` against an oracle
     agreeing with `l` (`Accepts R.verifier l n`) with a valid extracted witness (`R.Good l n`),
     every child `c ∈ R.children l n` whose recorded call table `R.calls l n c` is logged in `l`
     (`CallsLogged`, reused from `Ix.Cert.Aggr.Recursion`) is accepted by `R.verifier.verifyM c`
     from `l` without making a fresh query (`Outcome (R.verifier.verifyM c) l true l`).
     Guarding `Relativized.stays` by `Accepts R.verifier l n` (rather than bare `R.Good l n`) is
     essential because `twoKeyGood` holds vacuously outside the dispatched key families.
   * `prob_unlogged_le_inv_card` drops the deterministic `CallsLogged` precondition in favor of
     oracle consistency against the lazily sampled oracle extending `l` (`resolveTree`): on any
     outcome `(a, l)` with an unlogged pair, a single unlogged pair `(q*, a*)` is fixed purely from
     `(a, l)` before the remaining tree queries are resolved; if `l.dlookup q* = some a'` with
     `a' ≠ a*` then consistency fails immediately, and if `l.dlookup q* = none` then the event
     `G q* = a*` occurs with probability at most `1 / Fintype.card (Y q*) ≤ 1 / M` (`1 / 2 ^ 256`
     for `ByteAns` via `Cryptix.CertiFRI.P3.card_digest`), with zero factor in depth `d`, branching factor
     `B`, or node count `N`.
3. **Named, adversary-independent PCD soundness (`relativized_pcd_sound_of_sim`):**
   * The extractor is fixed and named:
     `RelativizedValid R l n := Outcome (R.verifier.verifyM n) l true l ∧ R.Good l n`, paired with
     `pruneLeaves Leaf R.children`. There is no existential `∃ Valid ch` quantifier and no adversary
     dependence.
   * `all_relativizedValid_of_not_badLog` proves by induction on depth `d` that outside `BadLog`
     and unlogged calls, every node reachable at depth `≤ d` satisfies `RelativizedValid R l n`,
     with no branching-factor, node-count, or depth loss.
   * `relativized_pcd_sound_of_sim` (and `relativized_pcd_sound_of_sim_load`,
     `relativized_pcd_sound_of_knowledgeSoundAfter`, `relativized_pcd_sound_logged_of_sim_load`)
     combine this with `AcceptedSound` and `prob_unlogged_le_inv_card` against all query- and
     load-bounded adversaries.
4. **Two-key weak-verifier instantiation (`twoKeyWeak_relativized_pcd_bits_123`):**
   * Instantiates `relativized_pcd_sound_of_sim` on `twoKeyRecSystemWeak` (and the entry-gated
     `twoKeyEntryRecSystemWeak` via `SimKnowledgeSoundLoad.gate`), yielding the explicit bound
     `((NS + Q) + R.verifier.queries + max (W true) (W false)) / 2 ^ 123 + 1 / 2 ^ 256`
     (and without `+ 1 / 2 ^ 256` under `ValidTreeCallsLogged`), parametric in `Relativized R` and
     `AcceptedSound`.
   * **Remaining heuristic:** This file proves soundness in the relativized ROM, where in-circuit
     BLAKE3 calls inside `ix_aggr` (and recursive child-verification circuits) are modeled as oracle
     gates querying the random oracle `G` and recorded in `R.calls l n c`. Replacing those
     in-circuit oracle gates with the concrete keyed BLAKE3 hash function is the sole remaining
     heuristic; it is not provable in the random-oracle model.
5. **Non-vacuity & negative controls:**
   * `honestChain_relativized_pcd_nonvacuous`: nontrivial oracle-querying system over `Digest`
     instantiating all hypotheses of `relativized_pcd_sound_of_sim` with acceptance and oracle
     consistency holding with probability `1` and failure bound `1 / 2 ^ 256 < 1` (`0 < 1` in the
     logged form).
   * `acceptsGuard_necessary`: exhibits a system satisfying `Relativized` whose unguarded `stays`
     clause fails on an unaccepted node.
   * `not_relativized_acceptAllChildCheck` (paired with `relativized_honestChildCheck`): replacing
     the in-circuit child check with `fun _ => true` refutes `Relativized`.

All declarations list their type and hypothesis binders explicitly (no section `variable`s).
-/

namespace Ix.Cert.Aggr.RelativizedRom

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.MultiStarkAggrPcd
open Ix.Cert.MultiStark.Pinned
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
  (fixedCheckWeakOf
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAcceptedWith)
open Cryptix.CertiFRI.Stark (Profile System)

/-! ## 1. Simultaneous Knowledge Soundness -/

/-- The log `l` supports a self-contained accepting verification (`Outcome (V.verifyM n) l true l`,
making no fresh queries) of some node `n` whose extracted witness is invalid (`¬ Good l n`). -/
def BadLog {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    (V : RomVerifier Y Node) (Good : Log Y → Node → Prop) (l : Log Y) : Prop :=
  ∃ n : Node, Outcome (V.verifyM n) l true l ∧ ¬ Good l n

/-- Adding a pure gate `g` can only shrink `BadLog`. -/
theorem badLog_of_gate {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    {V : RomVerifier Y Node} {Good : Log Y → Node → Prop} (g : Node → Bool) {l : Log Y}
    (h : BadLog (V.gate g) Good l) : BadLog V Good l := by
  obtain ⟨n, hn, hng⟩ := h
  obtain ⟨b, _, hb, hpure⟩ := outcome_bind.mp hn
  obtain ⟨hbt, rfl⟩ := hpure
  obtain ⟨rfl, -⟩ := Bool.and_eq_true_iff.mp hbt.symm
  exact ⟨n, hb, hng⟩

/-- **Simultaneous knowledge soundness (query-bounded)**: for every oracle computation `E` making at
most `Q` queries, the probability that its final log contains an accepted, witness-invalid node
(`BadLog V Good l`) is at most `κ Q`. -/
def SimKnowledgeSound {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] {Node : Type}
    (V : RomVerifier Y Node) (Good : Log Y → Node → Prop) (κ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (E : OracleComp Y A) (Q : ℕ), E.QueryBound Q →
    prob (fun _ l => BadLog V Good l) E [] ≤ κ Q

/-- **Simultaneous knowledge soundness (query- and load-bounded)**: for every oracle computation `E`
making at most `Q` queries and having `wt i`-cost at most `W i` for each `i`, the probability that
its final log satisfies `BadLog V Good l` is at most `κ Q W`. -/
def SimKnowledgeSoundLoad {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)]
    {Node ι : Type} (V : RomVerifier Y Node) (Good : Log Y → Node → Prop)
    (wt : ι → X → ℕ) (κ : ℕ → (ι → ℕ) → ℝ) : Prop :=
  ∀ (A : Type) (E : OracleComp Y A) (Q : ℕ) (W : ι → ℕ), E.QueryBound Q →
    (∀ i, E.QueryCost (wt i) (W i)) →
    prob (fun _ l => BadLog V Good l) E [] ≤ κ Q W

/-- **Simultaneous knowledge soundness after a setup (query-bounded)**: for every adversary `adv`
running after `setup` with at most `Q` queries and every root map `root`, the probability that the
final log of the root experiment satisfies `BadLog V Good l` is at most `κ Q`. -/
def SimKnowledgeSoundAfter {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)]
    {Node K : Type} (setup : OracleComp Y K) (V : RomVerifier Y Node)
    (Good : Log Y → Node → Prop) (κ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ), (∀ k, (adv k).QueryBound Q) →
    ∀ root : K × A → Node,
      prob (fun _ l => BadLog V Good l) (experiment V (afterSetup setup adv) root) [] ≤ κ Q

/-- **Simultaneous knowledge soundness after a setup (query- and load-bounded)**: analogue of
`RootKnowledgeAfterLoad` with the single-root failure event replaced by `BadLog V Good l`. -/
def SimKnowledgeSoundAfterLoad {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)]
    {Node K ι : Type} (setup : OracleComp Y K) (V : RomVerifier Y Node)
    (Good : Log Y → Node → Prop) (wt : ι → X → ℕ) (κ : ℕ → (ι → ℕ) → ℝ) : Prop :=
  ∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ) (W : ι → ℕ), (∀ k, (adv k).QueryBound Q) →
    ∀ root : K × A → Node, LoadBounded wt W A adv root →
      prob (fun _ l => BadLog V Good l) (experiment V (afterSetup setup adv) root) [] ≤ κ Q W

/-- Adding a pure gate `g` preserves `SimKnowledgeSoundLoad` at the same error bound. -/
theorem SimKnowledgeSoundLoad.gate {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)]
    {Node ι : Type} {V : RomVerifier Y Node} {Good : Log Y → Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ} (g : Node → Bool)
    (h : SimKnowledgeSoundLoad V Good wt κ) :
    SimKnowledgeSoundLoad (V.gate g) Good wt κ :=
  fun A E Q W hQ hW =>
    (prob_mono (fun _ _ hb => badLog_of_gate g hb) E []).trans (h A E Q W hQ hW)

/-- Query-bounded simultaneous knowledge soundness implies the setup-and-load form with empty load
index type. -/
theorem simKnowledgeSoundAfterLoad_of_simAfter {X : Type} {Y : X → Type} [DecidableEq X]
    [∀ x, Fintype (Y x)] {Node K : Type} {setup : OracleComp Y K} {V : RomVerifier Y Node}
    {Good : Log Y → Node → Prop} {κ : ℕ → ℝ}
    (h : SimKnowledgeSoundAfter setup V Good κ) :
    SimKnowledgeSoundAfterLoad setup V Good (fun (_ : Empty) _ => 0) (fun Q _ => κ Q) :=
  fun A adv Q _ hQ root _ => h A adv Q hQ root

/-- Unrestricted query-bounded simultaneous knowledge soundness implies the post-setup form at
`(NS + Q) + V.queries` queries, given `hS : setup.QueryBound NS`. -/
theorem simKnowledgeSoundAfter_of_sim {X : Type} {Y : X → Type} [DecidableEq X]
    [∀ x, Fintype (Y x)] {Node K : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {V : RomVerifier Y Node} {Good : Log Y → Node → Prop}
    {κ : ℕ → ℝ} (h : SimKnowledgeSound V Good κ) :
    SimKnowledgeSoundAfter setup V Good fun Q => κ ((NS + Q) + V.queries) :=
  fun _ _ _ hQ root =>
    h _ _ _ (queryBound_experiment V (queryBound_afterSetup hS hQ) root)

/-- Unrestricted load-bounded simultaneous knowledge soundness implies the post-setup load-bounded
form, charging `NS * B i + W i + V.queries * B i` per weight `wt i ≤ B i`. -/
theorem simKnowledgeSoundAfterLoad_of_simLoad {X : Type} {Y : X → Type} [DecidableEq X]
    [∀ x, Fintype (Y x)] {Node K ι : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {V : RomVerifier Y Node} {Good : Log Y → Node → Prop}
    {wt : ι → X → ℕ} {B : ι → ℕ} (hB : ∀ i x, wt i x ≤ B i)
    {κ : ℕ → (ι → ℕ) → ℝ} (h : SimKnowledgeSoundLoad V Good wt κ) :
    SimKnowledgeSoundAfterLoad setup V Good wt fun Q W =>
      κ ((NS + Q) + V.queries) (fun i => NS * B i + W i + V.queries * B i) :=
  fun _ _ _ _ hQ root hW =>
    h _ _ _ _
      (queryBound_experiment V (queryBound_afterSetup hS hQ) root)
      (fun i => queryCost_experiment_afterSetup V hS (hB i) (hW i) root)

/-- **Simultaneous knowledge soundness from single-node `KnowledgeSoundAfter`.** Because
`OracleComp` adversaries are computationally unbounded, a classical reduction reruns `setup` and
the root experiment with their log via `prob_le_experiment_after` and outputs a witnessing node of
`BadLog V Good l` whenever one exists. -/
theorem simKnowledgeSoundAfter_of_knowledgeSoundAfter
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K : Type} {setup : OracleComp Y K} {NS : ℕ} (hS : setup.QueryBound NS)
    {V : RomVerifier Y Node} {Good : Log Y → Node → Prop} {κ : ℕ → ℝ}
    (hKS : KnowledgeSoundAfter setup V Good κ) :
    SimKnowledgeSoundAfter setup V Good fun Q => κ (NS + (Q + V.queries)) := by
  intro A adv Q hQ root
  let E₁ : K → OracleComp Y ((K × A) × Bool) := fun k =>
    experiment V ((adv k).bind fun a => .pure (k, a)) root
  have hL : (rerun setup E₁).QueryBound (NS + (Q + V.queries)) :=
    queryBound_rerun hS fun k => queryBound_experiment V (queryBound_bind_pure (hQ k) _) root
  let pick : K → ((K × A) × Bool) × Log Y → Node := fun _ bt =>
    @dite _ (BadLog V Good bt.2) (Classical.propDecidable _)
      (fun h => h.choose) (fun _ => root bt.1.1)
  rw [experiment_afterSetup]
  refine (prob_le_experiment_after V setup E₁ pick
    (fun k bt l => ¬ Good l (pick k bt))
    (fun _ l => BadLog V Good l)
    fun k _ r l _ _ hbad => ?_).trans
    (hKS _ (rerun setup E₁) _ hL fun p => pick p.1 p.2)
  dsimp only [pick]
  rw [dite_eq_left hbad]
  exact hbad.choose_spec

/-- **Simultaneous knowledge soundness from single-node `KnowledgeSound`** via
`prob_le_experiment_logged`. -/
theorem simKnowledgeSound_of_knowledgeSound
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node : Type} [Nonempty Node] {V : RomVerifier Y Node} {Good : Log Y → Node → Prop}
    {κ : ℕ → ℝ} (hKS : KnowledgeSound V Good κ) :
    SimKnowledgeSound V Good κ := by
  intro A E Q hQ
  let d₀ : Node := Classical.choice inferInstance
  let pick : A → Log Y → Node := fun _ l =>
    @dite _ (BadLog V Good l) (Classical.propDecidable _) (fun h => h.choose) (fun _ => d₀)
  refine (prob_le_experiment_logged V E pick (fun l n => ¬ Good l n) (fun _ l => BadLog V Good l)
    fun _ l _ hbad => ?_).trans (hKS _ (logged E []) Q (queryBound_logged hQ []) fun r => pick r.1 r.2)
  dsimp only [pick]
  rw [dite_eq_left hbad]
  exact hbad.choose_spec

/-! ## 2. Named Extractor, Oracle Consistency, `Relativized`, and the Unlogged-Query Bound -/

/-- **Named, adversary-independent node validity**: `R.verifier.verifyM n` accepts from the log `l`
without making any fresh query, and `R.Good l n` holds of its extracted witness. -/
def RelativizedValid {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    (R : RecSystem Y Node) (l : Log Y) (n : Node) : Prop :=
  Outcome (R.verifier.verifyM n) l true l ∧ R.Good l n

/-- Every `RelativizedValid` node is accepted against an oracle agreeing with `l` and satisfies
`R.Good l n`. -/
theorem relativizedValid_accepts_good {X : Type} {Y : X → Type} [DecidableEq X]
    [∀ x, Nonempty (Y x)] {Node : Type} {R : RecSystem Y Node} {l : Log Y} {n : Node}
    (h : RelativizedValid R l n) : Accepts R.verifier l n ∧ R.Good l n :=
  ⟨accepts_of_outcome h.1, h.2⟩

/-- Every `(query, answer)` entry resolved by `T.dlookup` agrees with the oracle `G`. -/
def OracleConsistent {X : Type} {Y : X → Type} [DecidableEq X]
    (T : Log Y) (G : ∀ x, Y x) : Prop :=
  ∀ x y, T.dlookup x = some y → G x = y

/-- **Relativized child-verification soundness.** Whenever a node `n` is accepted by `R.verifier`
against an oracle agreeing with `l` (`Accepts R.verifier l n`) and its extracted witness is valid
(`R.Good l n`), every child `c ∈ R.children l n` whose recorded oracle-gate table `R.calls l n c` is
already logged in `l` (`CallsLogged`) is accepted by `R.verifier.verifyM c` from `l` without making
any fresh query. -/
structure Relativized {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    (R : RecSystem Y Node) : Prop where
  /-- An accepted, witness-valid parent verifies every child whose oracle table is logged,
  making no fresh queries from `l`. -/
  stays : ∀ l n, Accepts R.verifier l n → R.Good l n →
    ∀ c ∈ R.children l n, CallsLogged (R.calls l n c) l →
    Outcome (R.verifier.verifyM c) l true l

/-- Every edge table `R.calls l n c` of every `RelativizedValid` node `n` at depth `< d` in the
`l`-extracted tree rooted at `n₀` agrees with the oracle `G`. -/
def ValidTreeOracleConsistent {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    (R : RecSystem Y Node) (l : Log Y) (n₀ : Node) (d : ℕ) (G : ∀ x, Y x) : Prop :=
  ∀ (p : List ℕ) (n : Node), p.length < d → nodeAt R.children l n₀ p = some n →
    RelativizedValid R l n → ∀ c ∈ R.children l n, OracleConsistent (R.calls l n c) G

/-- Every edge table `R.calls l n c` at depth `< d` in the `l`-extracted tree rooted at `n₀`
agrees with the oracle `G`. -/
def TreeOracleConsistent {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    (R : RecSystem Y Node) (l : Log Y) (n₀ : Node) (d : ℕ) (G : ∀ x, Y x) : Prop :=
  ∀ (p : List ℕ) (n : Node), p.length < d → nodeAt R.children l n₀ p = some n →
    ∀ c ∈ R.children l n, OracleConsistent (R.calls l n c) G

/-- Unconditional tree oracle consistency implies consistency on `RelativizedValid` nodes. -/
theorem TreeOracleConsistent.valid {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    {R : RecSystem Y Node} {l : Log Y} {n₀ : Node} {d : ℕ} {G : ∀ x, Y x}
    (h : TreeOracleConsistent R l n₀ d G) : ValidTreeOracleConsistent R l n₀ d G :=
  fun p n hp hn _ => h p n hp hn

/-- Every edge table `R.calls l n c` of every `RelativizedValid` node `n` at depth `< d` in the
`l`-extracted tree rooted at `n₀` is logged in `l`. -/
def ValidTreeCallsLogged {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    (R : RecSystem Y Node) (l : Log Y) (n₀ : Node) (d : ℕ) : Prop :=
  ∀ (p : List ℕ) (n : Node), p.length < d → nodeAt R.children l n₀ p = some n →
    RelativizedValid R l n → ∀ c ∈ R.children l n, CallsLogged (R.calls l n c) l

/-- Every edge table `R.calls l n c` at depth `< d` in the `l`-extracted tree rooted at `n₀` is
logged in `l`. -/
def TreeCallsLogged {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    (R : RecSystem Y Node) (l : Log Y) (n₀ : Node) (d : ℕ) : Prop :=
  ∀ (p : List ℕ) (n : Node), p.length < d → nodeAt R.children l n₀ p = some n →
    ∀ c ∈ R.children l n, CallsLogged (R.calls l n c) l

/-- Unconditional tree call logging implies logging on `RelativizedValid` nodes. -/
theorem TreeCallsLogged.valid {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    {R : RecSystem Y Node} {l : Log Y} {n₀ : Node} {d : ℕ}
    (h : TreeCallsLogged R l n₀ d) : ValidTreeCallsLogged R l n₀ d :=
  fun p n hp hn _ => h p n hp hn

/-- All `(query, answer)` entries in `R.calls l n c` along edges from nodes at depth `< d` in the
`l`-extracted tree rooted at `n₀`. -/
def treeCalls {X : Type} {Y : X → Type} {Node : Type}
    (R : RecSystem Y Node) (l : Log Y) : Node → ℕ → Log Y
  | _, 0 => []
  | n, d + 1 => (R.children l n).flatMap fun c => R.calls l n c ++ treeCalls R l c d

private theorem mem_of_dlookup_eq_some {X : Type} {Y : X → Type} [DecidableEq X] :
    ∀ {l : Log Y} {x : X} {y : Y x}, l.dlookup x = some y → ⟨x, y⟩ ∈ l
  | [], _, _, h => by simp at h
  | ⟨a, _⟩ :: rest, x, y, h => by
    by_cases hxa : x = a
    · subst hxa
      simp only [List.dlookup_cons_eq, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp [List.dlookup, Ne.symm hxa] at h
      exact List.mem_cons_of_mem _ (mem_of_dlookup_eq_some h)

/-- Every entry of an edge table `R.calls l n c` at depth `< d` belongs to `treeCalls R l n₀ d`. -/
theorem mem_treeCalls_of_nodeAt {X : Type} {Y : X → Type} {Node : Type}
    {R : RecSystem Y Node} {l : Log Y} :
    ∀ {d : ℕ} {n₀ n c : Node} {p : List ℕ} {e : Sigma Y},
      p.length < d → nodeAt R.children l n₀ p = some n →
      c ∈ R.children l n → e ∈ R.calls l n c → e ∈ treeCalls R l n₀ d
  | 0, _, _, _, _, _, hp, _, _, _ => by omega
  | d + 1, n₀, n, c, [], e, _, hm, hc, he => by
    simp only [nodeAt, Option.some.injEq] at hm
    subst hm
    simp only [treeCalls, List.mem_flatMap, List.mem_append]
    exact ⟨c, hc, Or.inl he⟩
  | d + 1, n₀, n, c, i :: p, e, hp, hm, hc, he => by
    simp only [nodeAt] at hm
    cases hi : (R.children l n₀)[i]? with
    | none => simp [hi] at hm
    | some c₀ =>
      simp only [hi] at hm
      simp only [List.length_cons] at hp
      simp only [treeCalls, List.mem_flatMap, List.mem_append]
      exact ⟨c₀, List.mem_of_getElem? hi, Or.inr (mem_treeCalls_of_nodeAt (by omega) hm hc he)⟩

/-- Lazily query every key appearing in `T`, preserving previously logged answers and sampling fresh
keys uniformly. -/
def queryAll {X : Type} {Y : X → Type} : Log Y → OracleComp Y Unit
  | [] => .pure ()
  | e :: rest => (query e.1).bind fun _ => queryAll rest

/-- After running `queryAll T`, every key appearing in `T` has an answer in the resulting log. -/
theorem outcome_queryAll_mem {X : Type} {Y : X → Type} [DecidableEq X] :
    ∀ {T l l' : Log Y} {u : Unit}, Outcome (queryAll T) l u l' →
      ∀ e ∈ T, ∃ y : Y e.1, l'.dlookup e.1 = some y
  | [], _, _, _, _, _, he => by cases he
  | ⟨_, _⟩ :: _, _, _, _, h, e, he => by
    obtain ⟨y₁, _, hq, hrest⟩ := outcome_bind.mp h
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨y₁, dlookup_of_prefix hq.dlookup_query hrest.prefix⟩
    · exact outcome_queryAll_mem hrest e hmem

/-- Run `c` from the empty log while recording its final log `l`, then execute `post a l` against
the same lazily sampled random oracle, returning `(a, l)`. -/
def resolveWith {X : Type} {Y : X → Type} [DecidableEq X] {α β : Type}
    (c : OracleComp Y α) (post : α → Log Y → OracleComp Y β) : OracleComp Y (α × Log Y) :=
  (logged c []).bind fun al => (post al.1 al.2).bind fun _ => .pure al

/-- Run `c` from the empty log to obtain `(a, l)`, then lazily query every oracle key in
`treeCalls R l (root a) d` so that the resulting log `l'` resolves all edge tables at depth `< d`
against the same random oracle. -/
def resolveTree {X : Type} {Y : X → Type} [DecidableEq X] {Node α : Type}
    (R : RecSystem Y Node) (d : ℕ) (root : α → Node) (c : OracleComp Y α) :
    OracleComp Y (α × Log Y) :=
  resolveWith c fun a l => queryAll (treeCalls R l (root a) d)

/-- Decompose an outcome of `resolveWith c post` into an outcome `(a, l)` of `c` and an outcome of
`post a l` extending `l` to `l'`. -/
theorem outcome_resolveWith {X : Type} {Y : X → Type} [DecidableEq X] {α β : Type}
    {c : OracleComp Y α} {post : α → Log Y → OracleComp Y β} {al : α × Log Y} {l' : Log Y}
    (h : Outcome (resolveWith c post) [] al l') :
    Outcome c [] al.1 al.2 ∧ ∃ b : β, Outcome (post al.1 al.2) al.2 b l' := by
  obtain ⟨⟨a, l⟩, l₁, hlog, hpost⟩ := outcome_bind.mp h
  obtain ⟨hl, hc⟩ := outcome_logged hlog
  simp only at hl hc
  subst hl
  obtain ⟨b, l₂, hb, hpure⟩ := outcome_bind.mp hpost
  obtain ⟨rfl, rfl⟩ := hpure
  exact ⟨hc, b, hb⟩

/-- Any event depending solely on the first-phase result and log `(a, l)` has the same probability
in `resolveWith c post` as in `c`. -/
theorem prob_resolveWith_fst
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {α β : Type} (E : α → Log Y → Prop) (c : OracleComp Y α)
    (post : α → Log Y → OracleComp Y β) :
    prob (fun al _ => E al.1 al.2) (resolveWith c post) [] = prob E c [] := by
  rw [resolveWith, prob_bind, ← prob_logged E c []]
  refine expect_congr_of_outcome fun ⟨a, l'⟩ l hal => ?_
  obtain ⟨hl, -⟩ := outcome_logged hal
  simp only at hl
  subst hl
  rw [prob_bind_pure]
  unfold prob
  by_cases hE : E a l'
  · simpa [hE] using expect_const (1 : ℝ) (post a l') l'
  · simpa [hE] using expect_const (0 : ℝ) (post a l') l'

/-- Starting from a log `l` that has no entry for `q`, any oracle computation `post` ends in a log
mapping `q` to a fixed target `a : Y q` with probability at most `1 / Fintype.card (Y q)`. -/
theorem prob_dlookup_eq_of_fresh
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {β : Type} :
    ∀ (post : OracleComp Y β) (l : Log Y) (q : X) (a : Y q), l.dlookup q = none →
      prob (fun _ l' => l'.dlookup q = some a) post l ≤ 1 / (Fintype.card (Y q) : ℝ)
  | .pure _, l, q, a, hq => by
    rw [prob_eq_zero_of_outcome fun _ l' hl => by
      obtain ⟨rfl, rfl⟩ := hl
      simp [hq]]
    positivity
  | .queryBind x k, l, q, a, hq => by
    cases hx : l.dlookup x with
    | some y =>
      rw [prob_queryBind_of_lookup hx]
      exact prob_dlookup_eq_of_fresh (k y) l q a hq
    | none =>
      rw [prob_queryBind_of_fresh hx]
      by_cases hxq : x = q
      · subst hxq
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        classical
        calc ∑ y : Y x, prob (fun _ l' => l'.dlookup x = some a) (k y) (l ++ [⟨x, y⟩])
            ≤ ∑ y : Y x, (if y = a then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun y _ => ?_
              split
              · exact prob_le_one _ _ _
              · next hne =>
                refine (prob_eq_zero_of_outcome fun _ l' hl' hlook => ?_).le
                have hxy : (l ++ [(⟨x, y⟩ : Sigma Y)]).dlookup x = some y := by
                  rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq]
                have hsame := dlookup_of_prefix hxy hl'.prefix
                rw [hsame, Option.some.injEq] at hlook
                exact hne hlook
          _ = 1 := by simp
      · have hcard_ne : (Fintype.card (Y x) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        calc (∑ y : Y x, prob (fun _ l' => l'.dlookup q = some a) (k y) (l ++ [⟨x, y⟩])) /
              Fintype.card (Y x)
            ≤ (∑ _y : Y x, (1 / (Fintype.card (Y q) : ℝ))) / Fintype.card (Y x) := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_)
                (Nat.cast_nonneg _)
              refine prob_dlookup_eq_of_fresh (k y) (l ++ [⟨x, y⟩]) q a ?_
              simp [List.dlookup_append, hq, List.dlookup, hxq]
          _ = 1 / (Fintype.card (Y q) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_ne]

/-- Classically choose a single unlogged `(query, answer)` pair from `P a l`, purely as a function
of the first-phase outcome `(a, l)`. -/
noncomputable def pickUnlogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l : Log Y) : Option (Sigma Y) :=
  @dite _ (∃ e : Sigma Y, P a l e ∧ l.dlookup e.1 ≠ some e.2) (Classical.propDecidable _)
    (fun h => some h.choose) (fun _ => none)

/-- Query the single chosen unlogged pair `pickUnlogged P a l` once and report whether the oracle
returned its claimed answer. -/
noncomputable def probeUnlogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l : Log Y) : OracleComp Y Bool :=
  match pickUnlogged P a l with
  | none => .pure false
  | some ⟨q, y⟩ => (query q).bind fun y' => .pure (@decide (y' = y) (Classical.propDecidable _))

/-- `probeUnlogged` makes at most one oracle query. -/
theorem queryBound_probeUnlogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l : Log Y) :
    (probeUnlogged P a l).QueryBound 1 := by
  unfold probeUnlogged
  cases pickUnlogged P a l with
  | none => exact trivial
  | some _ => exact fun _ => trivial

/-- **Generic unlogged-pair bound.** For any family of claimed pairs `P a l : Sigma Y → Prop`
depending purely on the outcome `(a, l)` of `E₀` and any continuation `post a l`, the probability
that every pair in `P a l` is recorded consistently in the final log `l'` while at least one pair is
absent from (or disagrees with) `l` is at most `1 / M` whenever every `Y x` has cardinality at least
`M > 0`. No factor for the number of pairs enters. -/
theorem prob_unlogged_pairs_le_inv_card
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {α β : Type} (E₀ : OracleComp Y α) (post : α → Log Y → OracleComp Y β)
    (P : α → Log Y → Sigma Y → Prop) {M : ℕ} (hM : 0 < M)
    (hcard : ∀ x, M ≤ Fintype.card (Y x)) :
    prob (fun al l' =>
        (∀ e, P al.1 al.2 e → l'.dlookup e.1 = some e.2) ∧
        ¬ (∀ e, P al.1 al.2 e → al.2.dlookup e.1 = some e.2))
      (resolveWith E₀ post) [] ≤ 1 / (M : ℝ) := by
  rw [resolveWith]
  refine prob_bind_le fun ⟨a, l⟩ l₁ hal => ?_
  obtain ⟨hl, -⟩ := outcome_logged hal
  simp only at hl
  subst hl
  rw [prob_bind_pure]
  by_cases hall : ∀ e, P a l e → l.dlookup e.1 = some e.2
  · rw [prob_eq_zero_of_outcome fun _ _ _ h => h.2 hall]
    positivity
  · have hex : ∃ e : Sigma Y, P a l e ∧ l.dlookup e.1 ≠ some e.2 := by
      simpa [not_forall] using hall
    let eStar : Sigma Y := Classical.choose hex
    have heP : P a l eStar := (Classical.choose_spec hex).1
    have hene : l.dlookup eStar.1 ≠ some eStar.2 := (Classical.choose_spec hex).2
    cases hq : l.dlookup eStar.1 with
    | some _ =>
      rw [prob_eq_zero_of_outcome fun _ l' hl' h => by
        have hpre := dlookup_of_prefix hq hl'.prefix
        rw [h.1 eStar heP] at hpre
        exact hene (hq.trans hpre.symm)]
      positivity
    | none =>
      refine (prob_mono (fun _ l' h => h.1 eStar heP) (post a l) l).trans ?_
      refine (prob_dlookup_eq_of_fresh (post a l) l eStar.1 eStar.2 hq).trans ?_
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr (hcard eStar.1))

/-- **Single-query probe bound**: picking one unlogged pair `pickUnlogged P a l` purely from `(a, l)`
and querying it once hits its claimed answer with probability at most `1 / M`. -/
theorem prob_probeUnlogged_le_inv_card
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {α : Type} (E₀ : OracleComp Y α) (P : α → Log Y → Sigma Y → Prop) {M : ℕ} (hM : 0 < M)
    (hcard : ∀ x, M ≤ Fintype.card (Y x)) :
    prob (fun b _ => b = true) ((logged E₀ []).bind fun al => probeUnlogged P al.1 al.2) [] ≤
      1 / (M : ℝ) := by
  refine prob_bind_le fun ⟨a, l⟩ l₁ hal => ?_
  obtain ⟨hl, -⟩ := outcome_logged hal
  simp only at hl
  subst hl
  unfold probeUnlogged
  by_cases hex : ∃ e : Sigma Y, P a l e ∧ l.dlookup e.1 ≠ some e.2
  · rw [show pickUnlogged P a l = some hex.choose from by
      unfold pickUnlogged; exact dite_eq_left hex]
    have hene : l.dlookup hex.choose.1 ≠ some hex.choose.2 := hex.choose_spec.2
    cases hq : l.dlookup hex.choose.1 with
    | some _ =>
      rw [prob_bind_pure, prob_eq_zero_of_outcome fun y' l' hl' hdec => by
        have hy : y' = hex.choose.2 := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        subst hy
        have hdl := hl'.dlookup_query
        rw [dlookup_of_prefix hq hl'.prefix] at hdl
        exact hene (hq.trans hdl)]
      positivity
    | none =>
      refine (prob_bind_pure _ _ _ _).le.trans ?_
      refine (prob_mono_of_outcome (E' := fun _ l' => l'.dlookup hex.choose.1 = some hex.choose.2)
        fun y' _ hl' hdec => ?_).trans ?_
      · have hy : y' = hex.choose.2 := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        exact hy ▸ hl'.dlookup_query
      · exact (prob_dlookup_eq_of_fresh (query hex.choose.1) l hex.choose.1 hex.choose.2 hq).trans
          (one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr (hcard hex.choose.1)))
  · rw [show pickUnlogged P a l = none from by
      unfold pickUnlogged; exact dite_eq_right hex]
    rw [prob_eq_zero_of_outcome fun _ _ hl => by obtain ⟨rfl, rfl⟩ := hl; decide]
    positivity

/-- The claimed `(query, answer)` pairs of `RelativizedValid` nodes at depth `< d`. -/
private def validTreePairs {X : Type} {Y : X → Type} [DecidableEq X] {Node α : Type}
    (R : RecSystem Y Node) (root : α → Node) (d : ℕ) (a : α) (l : Log Y) (e : Sigma Y) : Prop :=
  ∃ (p : List ℕ) (n : Node), p.length < d ∧ nodeAt R.children l (root a) p = some n ∧
    RelativizedValid R l n ∧ ∃ c ∈ R.children l n, (R.calls l n c).dlookup e.1 = some e.2

/-- The claimed `(query, answer)` pairs of all nodes at depth `< d`. -/
private def allTreePairs {X : Type} {Y : X → Type} [DecidableEq X] {Node α : Type}
    (R : RecSystem Y Node) (root : α → Node) (d : ℕ) (a : α) (l : Log Y) (e : Sigma Y) : Prop :=
  ∃ (p : List ℕ) (n : Node), p.length < d ∧ nodeAt R.children l (root a) p = some n ∧
    ∃ c ∈ R.children l n, (R.calls l n c).dlookup e.1 = some e.2

/-- **Unlogged-query bound (for `ValidTreeOracleConsistent`).** After running `E₀` to `(a, l)` and
lazily resolving every key of `treeCalls R l (root a) d` into `l'`, the probability that there
exists an oracle `G` agreeing with `l'` on which `ValidTreeOracleConsistent` holds while
`ValidTreeCallsLogged` fails on `l` is at most `1 / M` (zero factor in `d`, branching factor, or
tree size). -/
theorem prob_unlogged_le_inv_card
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node α : Type} (E₀ : OracleComp Y α) (R : RecSystem Y Node) (root : α → Node)
    (d : ℕ) {M : ℕ} (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x)) :
    prob (fun al l' =>
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R al.2 (root al.1) d G) ∧
        ¬ ValidTreeCallsLogged R al.2 (root al.1) d)
      (resolveTree R d root E₀) [] ≤ 1 / (M : ℝ) := by
  refine (prob_mono_of_outcome fun ⟨a, l⟩ l' hout ⟨⟨G, hG, hcon⟩, hunlog⟩ => ?_).trans
    (prob_unlogged_pairs_le_inv_card E₀ (fun a l => queryAll (treeCalls R l (root a) d))
      (validTreePairs R root d) hM hcard)
  obtain ⟨-, ⟨_, hq⟩⟩ := outcome_resolveWith hout
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨p, n, hp, hn, hvn, c, hc, hxy⟩
    have hGx : G x = y := hcon p n hp hn hvn c hc x y hxy
    have hmem : (⟨x, y⟩ : Sigma Y) ∈ treeCalls R l (root a) d :=
      mem_treeCalls_of_nodeAt hp hn hc (mem_of_dlookup_eq_some hxy)
    obtain ⟨y', hy'⟩ := outcome_queryAll_mem hq ⟨x, y⟩ hmem
    have hyEq : y' = y := (hG x y' hy').symm.trans hGx
    exact hyEq ▸ hy'
  · exact fun hall => hunlog fun p n hp hn hvn c hc x y hxy =>
      hall ⟨x, y⟩ ⟨p, n, hp, hn, hvn, c, hc, hxy⟩

/-- **Unlogged-query bound (for `TreeOracleConsistent`).** Same `1 / M` bound over all nodes at
depth `< d`. -/
theorem prob_tree_unlogged_le_inv_card
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node α : Type} (E₀ : OracleComp Y α) (R : RecSystem Y Node) (root : α → Node)
    (d : ℕ) {M : ℕ} (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x)) :
    prob (fun al l' =>
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          TreeOracleConsistent R al.2 (root al.1) d G) ∧
        ¬ TreeCallsLogged R al.2 (root al.1) d)
      (resolveTree R d root E₀) [] ≤ 1 / (M : ℝ) := by
  refine (prob_mono_of_outcome fun ⟨a, l⟩ l' hout ⟨⟨G, hG, hcon⟩, hunlog⟩ => ?_).trans
    (prob_unlogged_pairs_le_inv_card E₀ (fun a l => queryAll (treeCalls R l (root a) d))
      (allTreePairs R root d) hM hcard)
  obtain ⟨-, ⟨_, hq⟩⟩ := outcome_resolveWith hout
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨p, n, hp, hn, c, hc, hxy⟩
    have hGx : G x = y := hcon p n hp hn c hc x y hxy
    have hmem : (⟨x, y⟩ : Sigma Y) ∈ treeCalls R l (root a) d :=
      mem_treeCalls_of_nodeAt hp hn hc (mem_of_dlookup_eq_some hxy)
    obtain ⟨y', hy'⟩ := outcome_queryAll_mem hq ⟨x, y⟩ hmem
    have hyEq : y' = y := (hG x y' hy').symm.trans hGx
    exact hyEq ▸ hy'
  · exact fun hall => hunlog fun p n hp hn c hc x y hxy =>
      hall ⟨x, y⟩ ⟨p, n, hp, hn, c, hc, hxy⟩

/-- Specialization of `prob_unlogged_le_inv_card` to `ByteAns` (`Fintype.card Digest = 2 ^ 256`). -/
theorem prob_unlogged_digest_le
    {Node α : Type} (E₀ : OracleComp ByteAns α) (R : RecSystem ByteAns Node)
    (root : α → Node) (d : ℕ) :
    prob (fun al l' =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R al.2 (root al.1) d G) ∧
        ¬ ValidTreeCallsLogged R al.2 (root al.1) d)
      (resolveTree R d root E₀) [] ≤ 1 / (2 : ℝ) ^ 256 := by
  have h := prob_unlogged_le_inv_card E₀ R root d (M := 2 ^ 256) (by positivity)
    (fun _ => card_digest.ge)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

/-! ## 3. Deterministic Induction and Named, Adversary-Independent PCD Soundness -/

/-- **Deterministic depth-independent induction.** Whenever the root `n₀` is verified from `l`
without fresh queries, `l` is not a `BadLog`, `R` is `Relativized`, and every `RelativizedValid`
node at depth `< d` has its child call tables logged in `l` (`ValidTreeCallsLogged`), every node
reachable at depth `≤ d` satisfies `RelativizedValid R l n`. -/
theorem all_relativizedValid_of_not_badLog
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Nonempty (Y x)] {Node : Type}
    {R : RecSystem Y Node} (hRel : Relativized R) {l : Log Y} {n₀ : Node} {d : ℕ}
    (hroot : Outcome (R.verifier.verifyM n₀) l true l)
    (hnb : ¬ BadLog R.verifier R.Good l)
    (hlog : ValidTreeCallsLogged R l n₀ d) :
    ∀ (p : List ℕ) (n : Node), p.length ≤ d → nodeAt R.children l n₀ p = some n →
      RelativizedValid R l n := by
  have valid_of_stays : ∀ m, Outcome (R.verifier.verifyM m) l true l → RelativizedValid R l m :=
    fun m hm => ⟨hm, by_contra fun hng => hnb ⟨m, hm, hng⟩⟩
  suffices ∀ (k : ℕ) (p : List ℕ) (n : Node), k ≤ d → p.length = k →
      nodeAt R.children l n₀ p = some n → RelativizedValid R l n from
    fun p n hp hn => this p.length p n hp rfl hn
  intro k
  induction k with
  | zero =>
    intro p n _ hp hn
    obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hp
    simp only [nodeAt, Option.some.injEq] at hn
    exact hn ▸ valid_of_stays n₀ hroot
  | succ k ih =>
    intro p n hkd hp hn
    have hne : p ≠ [] := by rintro rfl; simp at hp
    obtain ⟨q, i, rfl⟩ := exists_snoc_of_ne_nil hne
    obtain ⟨m, hm, hmem⟩ := nodeAt_snoc hn
    have hqlen : q.length = k := by simp at hp; omega
    have hvm : RelativizedValid R l m := ih q m (by omega) hqlen hm
    have hcalls : CallsLogged (R.calls l m n) l := hlog q m (by omega) hm hvm n hmem
    exact valid_of_stays n (hRel.stays l m (accepts_of_outcome hvm.1) hvm.2 n hmem hcalls)

/-- **Core all-nodes validity bound (logged form).** Directly in `experiment`, if `R` is
`Relativized` and satisfies `SimKnowledgeSoundAfterLoad`, the probability that the root is accepted,
`ValidTreeCallsLogged` holds up to depth `d`, and any node at depth `≤ d` fails `RelativizedValid`
is at most `min 1 (κ Q W)`. -/
theorem relativized_pcd_all_valid_logged_of_sim_load
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K ι : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ}
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) (d : ℕ) :
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged R l (root r.1) d ∧
        ∃ p : List ℕ, p.length ≤ d ∧ ∃ n : Node,
          nodeAt R.children l (root r.1) p = some n ∧ ¬ RelativizedValid R l n)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤ min 1 (κ Q W) := by
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono_of_outcome (E' := fun _ l => BadLog R.verifier R.Good l)
    fun r l hr ⟨hacc, hlog, p, hp, n, hn, hnv⟩ => ?_).trans (hSim A adv Q W hQ root hW)
  by_contra hnb
  exact hnv (all_relativizedValid_of_not_badLog hRel (root_stays_after hr hacc) hnb hlog p n hp hn)

/-- **Core all-nodes validity bound (oracle-consistent form, `CallsLogged` dropped).** For any
depth `d`, any branching factor, and any node count, the probability that the root is accepted,
`ValidTreeOracleConsistent` holds relative to an oracle `G` agreeing with the resolved log `l'`, and
any node at depth `≤ d` fails `RelativizedValid` is at most `min 1 (κ Q W) + 1 / M`. -/
theorem relativized_pcd_all_valid_of_sim_load
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K ι : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) (d : ℕ) :
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
        ∃ p : List ℕ, p.length ≤ d ∧ ∃ n : Node,
          nodeAt R.children rl.2 (root rl.1.1) p = some n ∧ ¬ RelativizedValid R rl.2 n)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ Q W) + 1 / (M : ℝ) := by
  let E₀ := experiment R.verifier (afterSetup setup adv) root
  refine (prob_le_add_of_outcome
    (E₁ := fun rl _ => BadLog R.verifier R.Good rl.2)
    (E₂ := fun rl l' =>
      (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
        ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
      ¬ ValidTreeCallsLogged R rl.2 (root rl.1.1) d)
    fun ⟨r, l⟩ l' hout ⟨hacc, hcon, p, hp, n, hn, hnv⟩ => ?_).trans ?_
  · refine add_le_add ?_ (prob_unlogged_le_inv_card E₀ R (fun r => root r.1) d hM hcard)
    rw [resolveTree, prob_resolveWith_fst (E := fun _ l => BadLog R.verifier R.Good l)]
    exact le_min (prob_le_one _ _ _) (hSim A adv Q W hQ root hW)
  · obtain ⟨hr, -⟩ := outcome_resolveWith hout
    by_cases hlog : ValidTreeCallsLogged R l (root r.1) d
    · refine Or.inl ?_
      by_contra hnb
      exact hnv (all_relativizedValid_of_not_badLog hRel (root_stays_after hr hacc) hnb hlog
        p n hp hn)
    · exact Or.inr ⟨hcon, hlog⟩

/-- Deterministic lift from `RelativizedValid` on all paths of length `≤ d` (together with
`AcceptedSound`) to `¬ TreeFails (pruneLeaves Leaf R.children)`. -/
private theorem not_treeFails_of_all_valid
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Nonempty (Y x)] {Node : Type}
    {R : RecSystem Y Node} {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    {TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop} {d : ℕ}
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {l : Log Y} {n₀ : Node}
    (hall : ∀ p n, p.length ≤ d → nodeAt R.children l n₀ p = some n → RelativizedValid R l n) :
    ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l :=
  hNotFails l n₀
    (fun p n hp hm => hall p n hp (nodeAt_pruneLeaves hm))
    (fun l' n hv hL => hAcc.leaf l' n (accepts_of_outcome hv.1) hv.2 hL)
    (fun l' n hv hL => by
      rw [pruneLeaves_of_not_leaf hL]
      exact hAcc.inner l' n (accepts_of_outcome hv.1) hv.2 hL)
    (fun _ _ hL => pruneLeaves_of_leaf hL)

/-- **Named, adversary-independent PCD soundness (logged, load-bounded form).** Directly in
`experiment`, with the explicit named extractor `(RelativizedValid R, pruneLeaves Leaf R.children)`,
under `ValidTreeCallsLogged` the probability of `TreeFails` at any depth `d` is at most
`min 1 (κ Q W)`. -/
theorem relativized_pcd_sound_logged_of_sim_load
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K ι : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ}
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged R l (root r.1) d ∧
        TreeFails (pruneLeaves Leaf R.children) (root r.1) d l)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤ min 1 (κ Q W) := by
  refine (prob_mono (fun r l ⟨hacc, hlog, hF⟩ => ?_) _ []).trans
    (relativized_pcd_all_valid_logged_of_sim_load hRel hSim adv hQ root hW d)
  refine ⟨hacc, hlog, ?_⟩
  by_contra hno
  exact not_treeFails_of_all_valid hAcc hNotFails
    (fun p n hp hn => by_contra fun hnv => hno ⟨p, hp, n, hn, hnv⟩) hF

/-- **Named, adversary-independent PCD soundness (post-setup load-bounded form).** Replaces
`ValidTreeCallsLogged` with oracle consistency (`ValidTreeOracleConsistent`) in the resolved
experiment `resolveTree`, paying an additive `1 / M` with zero dependence on depth `d`, branching
factor, or node count. -/
theorem relativized_pcd_sound_of_sim_load
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K ι : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ Q W) + 1 / (M : ℝ) := by
  refine (prob_mono (fun rl l' ⟨hacc, hcon, hF⟩ => ?_) _ []).trans
    (relativized_pcd_all_valid_of_sim_load hM hcard hRel hSim adv hQ root hW d)
  refine ⟨hacc, hcon, ?_⟩
  by_contra hno
  exact not_treeFails_of_all_valid hAcc hNotFails
    (fun p n hp hn => by_contra fun hnv => hno ⟨p, hp, n, hn, hnv⟩) hF

/-- **Named, adversary-independent PCD soundness from `SimKnowledgeSoundLoad`.** Given an explicit
setup query bound `hS : setup.QueryBound NS`, per-weight cap `hB : ∀ i x, wt i x ≤ B i`,
`Relativized R`, `SimKnowledgeSoundLoad`, and `AcceptedSound`, every adversary making at most `Q`
queries with load at most `W` fails `TreeFails` on the named extractor tree
`(RelativizedValid R, pruneLeaves Leaf R.children)` at arbitrary depth `d` with probability at most
`min 1 (κ ((NS + Q) + R.verifier.queries) (fun i => NS * B i + W i + R.verifier.queries * B i)) + 1 / M`. -/
theorem relativized_pcd_sound_of_sim
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K ι : Type} {setup : OracleComp Y K} {NS : ℕ} (hS : setup.QueryBound NS)
    {R : RecSystem Y Node} {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {wt : ι → X → ℕ} {B : ι → ℕ} (hB : ∀ i x, wt i x ≤ B i)
    {κ : ℕ → (ι → ℕ) → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundLoad R.verifier R.Good wt κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ ((NS + Q) + R.verifier.queries)
        (fun i => NS * B i + W i + R.verifier.queries * B i)) + 1 / (M : ℝ) :=
  relativized_pcd_sound_of_sim_load hM hcard hRel
    (simKnowledgeSoundAfterLoad_of_simLoad hS hB hSim) hAcc TreeFails d hNotFails adv hQ root hW

/-- **Named, adversary-independent PCD soundness from `SimKnowledgeSound` (query-only form).** -/
theorem relativized_pcd_sound_of_sim_query
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K : Type} {setup : OracleComp Y K} {NS : ℕ} (hS : setup.QueryBound NS)
    {R : RecSystem Y Node} {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {κ : ℕ → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : Relativized R)
    (hSim : SimKnowledgeSound R.verifier R.Good κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) :
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ ((NS + Q) + R.verifier.queries)) + 1 / (M : ℝ) :=
  relativized_pcd_sound_of_sim_load hM hcard hRel
    (simKnowledgeSoundAfterLoad_of_simAfter (simKnowledgeSoundAfter_of_sim hS hSim))
    hAcc TreeFails d hNotFails adv hQ root (W := fun _ => 0) (fun i => Empty.elim i)

/-- **Named, adversary-independent PCD soundness from single-node `KnowledgeSoundAfter`.**
Converts `hKS` into `SimKnowledgeSoundAfter` via `prob_le_experiment_after` (using the explicit
setup query bound `hS : setup.QueryBound NS`), avoiding any `B ^ (k + 1)`, `d`, or `N` factor. -/
theorem relativized_pcd_sound_of_knowledgeSoundAfter
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K : Type} {setup : OracleComp Y K} {NS : ℕ} (hS : setup.QueryBound NS)
    {R : RecSystem Y Node} {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {κ : ℕ → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : Relativized R)
    (hKS : KnowledgeSoundAfter setup R.verifier R.Good κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) :
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ (NS + (Q + R.verifier.queries))) + 1 / (M : ℝ) :=
  relativized_pcd_sound_of_sim_load hM hcard hRel
    (simKnowledgeSoundAfterLoad_of_simAfter (simKnowledgeSoundAfter_of_knowledgeSoundAfter hS hKS))
    hAcc TreeFails d hNotFails adv hQ root (W := fun _ => 0) (fun i => Empty.elim i)

/-! ## 4. Two-Key Weak-Verifier Instantiation -/

/-- Entry-gated analogue of `twoKeyRecSystemWeak`: adds `aggrEntryGate kA kV idxA` so that accepted
aggregation-family nodes carry the `ix_aggr` entry claim at `idxA`. -/
noncomputable def twoKeyEntryRecSystemWeak (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode :=
  (twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls).gate (aggrEntryGate kA kV idxA)

/-- **Simultaneous load-bounded knowledge soundness of `twoKeyVerifierWeak`.** Backed directly by
CertiFRI's `verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`:
for any computation `E` with at most `Qc` queries and transcript loads `Wc`, `BadLog` occurs with
probability at most `∑ i, keyTightErr ... Qc (Wc i)`. -/
theorem twoKeyWeak_simKnowledgeSoundLoad {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    (msgsOf : ByteArray → ByteArray)
    (hwA : kA.wireOk = true) (hckA : (keyWith kA default).check = true)
    (hksA : (keyWith kA default).toPinnedSystem = some sysA) (hTA : fixedTraceOk sysA TA = true)
    (hmaA : PA.multiArity = false) (hblA : PA.fri.logBlowup = 2)
    (hqnA : 128 ≤ PA.fri.numQueries) (hqpowA : PA.fri.queryPowBits = 20)
    (hcpowA : PA.fri.commitPowBits ≤ 64) (hadmA : sysA.admissible = true)
    (hpinOkA : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 5 PA.bounds sysA = true)
    (hmainOkA : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysA = true)
    (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true) (s₀ : Digest)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV) (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2)
    (hqnV : 128 ≤ PV.fri.numQueries) (hqpowV : PV.fri.queryPowBits = 20)
    (hcpowV : PV.fri.commitPowBits ≤ 64) (hadmV : sysV.admissible = true)
    (hpinOkV : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainOkV : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysV = true)
    (hplainCV : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysV = true) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) (nodeQueries PA sysA TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) (nodeQueries PV sysV TV) vV),
      SimKnowledgeSoundLoad (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV)
        (twoKeyGood PA PV kA kV sysA sysV TA TV) (twoKeyLoad PA PV)
        fun Qc Wc => ∑ i : Bool,
          keyTightErr (bif i then PA else PV) (bif i then sysA else sysV) (bif i then TA else TV)
            Qc (Wc i) := by
  obtain ⟨vA, hvA, hA⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vV, hvV, hV⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV s₀
  refine ⟨vA, hvA, vV, hvV, fun A E Qc Wc hE hL => ?_⟩
  let bad : Bool → Log ByteAns → Prop := fun i l =>
    if i then LogInvalidAcceptedWith (fun _ => 0) PA kA vA
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kA sysA TA PA.bounds (569 / 1024) l d pb) l
    else LogInvalidAcceptedWith (fun _ => 0) PV kV vV
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024) l d pb) l
  refine (prob_mono (E' := fun _ l => ∃ i : Bool, bad i l) (fun _ l ⟨n, hst, hbad⟩ => ?_) E []).trans
    (prob_exists_key_le (fun i _ l => bad i l) E [] fun i => ?_)
  · cases i
    · exact hV A E Qc (Wc false) hE (hL false)
    · exact hA A E Qc (Wc true) hE (hL true)
  · obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
      (Good := twoKeyGoods PA PV kA kV sysA sysV TA TV) hbad
    have hst' := RomVerifier.dispatch_verifyM
      (V := twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV) (Y := ByteAns) hi
    change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
      (twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV)).verifyM n) l true l at hst
    rw [hst'] at hst
    refine ⟨i, ?_⟩
    cases i
    · exact logInvalidAcceptedWeak_of_fixedNodeWeak hvV
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hst hg
    · exact logInvalidAcceptedWeak_of_fixedNodeWeak hvA
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hst hg

/-- **Two-key weak-verifier arbitrary-depth 123-bit relativized PCD soundness** (parametric in a
pure node gate `g : ByteNode → Bool`, `Relativized`, and `AcceptedSound`).

**Remaining heuristic:** The circuit's in-circuit BLAKE3 calls are modeled as oracle gates querying
the random oracle `G`, recorded in `R.calls l n c` and verified against `G` via
`ValidTreeOracleConsistent` in `resolveTree`. Instantiating those oracle gates with concrete keyed
BLAKE3 is the sole remaining heuristic assumption. -/
theorem twoKeyWeak_gated_relativized_pcd_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (g : ByteNode → Bool)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := (twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls).gate g
        Relativized R →
        ∀ (Holds : ByteNode → Prop) (Witnessed : ByteNode → List ByteNode → Prop),
        AcceptedSound R (IsVmNode kA kV) Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → IsVmNode kA kV n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ IsVmNode kA kV n →
            Witnessed n (pruneLeaves (IsVmNode kA kV) R.children l' n)) →
          (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) R.children l' n = []) →
          ¬ TreeFails (pruneLeaves (IsVmNode kA kV) R.children) n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun rl l' => rl.1.2 = true ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
              TreeFails (pruneLeaves (IsVmNode kA kV) R.children) (root rl.1.1) d rl.2)
            (resolveTree R d (fun r => root r.1)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root)) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
              1 / (2 : ℝ) ^ 256 := by
  obtain ⟨sysA', hsA', -, -, -, hdecA', -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p h => verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hdecA hdecA' h, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, hSim⟩ := twoKeyWeak_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro g children calls R hRel Holds Witnessed hAcc TreeFails d hNotFails A adv Q hQ root W hW NS
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hcore := relativized_pcd_sound_of_sim (R := R) hS
    (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x)
    (M := 2 ^ 256) (by positivity) (fun _ => card_digest.ge)
    hRel (hSim.gate g) hAcc TreeFails d hNotFails adv hQ root hW
  have h123 := twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
    children calls Q W
  have hcardCast : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = 1 / (2 : ℝ) ^ 256 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcardCast] at hcore
  exact hcore.trans (add_le_add h123 le_rfl)

/-- **Two-key weak-verifier arbitrary-depth 123-bit relativized PCD soundness.** Instantiates
`relativized_pcd_sound_of_sim` on `twoKeyRecSystemWeak` against all query- and load-bounded
adversaries, with the named, adversary-independent extractor
`(RelativizedValid R, pruneLeaves (IsVmNode kA kV) R.children)` and zero depth, branching-factor,
or node-count loss.

**Remaining heuristic:** Modeling in-circuit BLAKE3 calls as oracle gates querying the random oracle
`G` (recorded in `R.calls l n c` and enforced by `ValidTreeOracleConsistent` in `resolveTree`).
Replacing those oracle gates with concrete keyed BLAKE3 is outside the random-oracle model. -/
theorem twoKeyWeak_relativized_pcd_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        Relativized R →
        ∀ (Holds : ByteNode → Prop) (Witnessed : ByteNode → List ByteNode → Prop),
        AcceptedSound R (IsVmNode kA kV) Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → IsVmNode kA kV n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ IsVmNode kA kV n →
            Witnessed n (pruneLeaves (IsVmNode kA kV) R.children l' n)) →
          (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) R.children l' n = []) →
          ¬ TreeFails (pruneLeaves (IsVmNode kA kV) R.children) n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun rl l' => rl.1.2 = true ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
              TreeFails (pruneLeaves (IsVmNode kA kV) R.children) (root rl.1.1) d rl.2)
            (resolveTree R d (fun r => root r.1)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root)) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
              1 / (2 : ℝ) ^ 256 := by
  obtain ⟨sysA', hsA', -, -, -, hdecA', -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p h => verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hdecA hdecA' h, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, hSim⟩ := twoKeyWeak_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro children calls R hRel Holds Witnessed hAcc TreeFails d hNotFails A adv Q hQ root W hW NS
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hcore := relativized_pcd_sound_of_sim (R := R) hS
    (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x)
    (M := 2 ^ 256) (by positivity) (fun _ => card_digest.ge)
    hRel hSim hAcc TreeFails d hNotFails adv hQ root hW
  have h123 := twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
    children calls Q W
  have hcardCast : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = 1 / (2 : ℝ) ^ 256 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcardCast] at hcore
  exact hcore.trans (add_le_add h123 le_rfl)

/-- **Entry-gated two-key weak-verifier arbitrary-depth 123-bit relativized PCD soundness**:
specializes `twoKeyWeak_gated_relativized_pcd_bits_123` to `twoKeyEntryRecSystemWeak` (gate
`aggrEntryGate kA kV idxA`). -/
theorem twoKeyEntryWeak_relativized_pcd_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        Relativized R →
        ∀ (Holds : ByteNode → Prop) (Witnessed : ByteNode → List ByteNode → Prop),
        AcceptedSound R (IsVmNode kA kV) Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → IsVmNode kA kV n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ IsVmNode kA kV n →
            Witnessed n (pruneLeaves (IsVmNode kA kV) R.children l' n)) →
          (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) R.children l' n = []) →
          ¬ TreeFails (pruneLeaves (IsVmNode kA kV) R.children) n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun rl l' => rl.1.2 = true ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
              TreeFails (pruneLeaves (IsVmNode kA kV) R.children) (root rl.1.1) d rl.2)
            (resolveTree R d (fun r => root r.1)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root)) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
              1 / (2 : ℝ) ^ 256 := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    twoKeyWeak_gated_relativized_pcd_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
  exact ⟨hvb, vA, hvA, vV, hvV, fun idxA => hmain (aggrEntryGate kA kV idxA)⟩

/-- **Two-key weak-verifier logged-call 123-bit relativized PCD soundness** (no `+ 1 / 2 ^ 256`
term, directly in `experiment` under `ValidTreeCallsLogged`). -/
theorem twoKeyWeak_relativized_pcd_logged_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        Relativized R →
        ∀ (Holds : ByteNode → Prop) (Witnessed : ByteNode → List ByteNode → Prop),
        AcceptedSound R (IsVmNode kA kV) Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → IsVmNode kA kV n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ IsVmNode kA kV n →
            Witnessed n (pruneLeaves (IsVmNode kA kV) R.children l' n)) →
          (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) R.children l' n = []) →
          ¬ TreeFails (pruneLeaves (IsVmNode kA kV) R.children) n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged R l (root r.1) d ∧
              TreeFails (pruneLeaves (IsVmNode kA kV) R.children) (root r.1) d l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, hdecA', -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p h => verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hdecA hdecA' h, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, hSim⟩ := twoKeyWeak_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro children calls R hRel Holds Witnessed hAcc TreeFails d hNotFails A adv Q hQ root W hW NS
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hcore := relativized_pcd_sound_logged_of_sim_load (R := R) hRel
    (simKnowledgeSoundAfterLoad_of_simLoad hS
      (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
      (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) hSim)
    hAcc TreeFails d hNotFails adv hQ root hW
  exact hcore.trans (twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
    children calls Q W)

/-- **Two-key weak-verifier all-nodes validity 123-bit bound** (without fixing `TreeFails` or
`AcceptedSound`): every node reachable at depth `≤ d` satisfies `RelativizedValid R rl.2 n`, except
with probability at most `((NS + Q) + R.verifier.queries + max (W true) (W false)) / 2 ^ 123 + 1 / 2 ^ 256`. -/
theorem twoKeyWeak_relativized_all_valid_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        Relativized R →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun rl l' => rl.1.2 = true ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) d G) ∧
              ∃ p : List ℕ, p.length ≤ d ∧ ∃ n : ByteNode,
                nodeAt R.children rl.2 (root rl.1.1) p = some n ∧ ¬ RelativizedValid R rl.2 n)
            (resolveTree R d (fun r => root r.1)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root)) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
              1 / (2 : ℝ) ^ 256 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  obtain ⟨vA, hvA, vV, hvV, hSim⟩ := twoKeyWeak_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro children calls R hRel A adv Q hQ root W hW d NS
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hcore := relativized_pcd_all_valid_of_sim_load (R := R)
    (M := 2 ^ 256) (by positivity) (fun _ => card_digest.ge) hRel
    (simKnowledgeSoundAfterLoad_of_simLoad hS
      (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
      (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) hSim)
    adv hQ root hW d
  have hcardCast : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = 1 / (2 : ℝ) ^ 256 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcardCast] at hcore
  exact hcore.trans (add_le_add (twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV
    hvA hvV children calls Q W) le_rfl)

/-! ## 5. Non-Vacuity Witness and Negative Controls -/

/-- Single-query oracle returning a 256-bit `Digest`. -/
abbrev DigestAns : Unit → Type := fun _ => Digest

/-- Verifier for the honest chain witness: rejects `none`, and accepts `some (k, d)` iff the oracle
at `()` equals `d`. -/
noncomputable def honestChainVerifier : RomVerifier DigestAns (Option (ℕ × Digest)) where
  verdict G
    | none => false
    | some (_, d) => @decide (d = G ()) (Classical.propDecidable _)
  verifyM
    | none => .pure false
    | some (_, d) => (query ()).bind fun d' => .pure (@decide (d = d') (Classical.propDecidable _))
  queries := 1
  run_eq n G := by cases n <;> simp
  queryBound n := by
    cases n with
    | none => exact trivial
    | some _ => exact fun _ => trivial

/-- Nontrivial oracle-querying recursive system: `none` is a rejected node, `some (0, d)` is a leaf,
and `some (k + 1, d)` is an inner node carrying child `some (k, d)` with recorded call `() ↦ d`. -/
noncomputable def honestChainSystem : RecSystem DigestAns (Option (ℕ × Digest)) where
  verifier := honestChainVerifier
  Good l
    | none => False
    | some (_, d) => l.dlookup () = some d
  children _
    | none => [none]
    | some (0, _) => []
    | some (k + 1, d) => [some (k, d)]
  calls _
    | none, _ => []
    | some (_, d), _ => [⟨(), d⟩]

private theorem honestChain_relativized : Relativized honestChainSystem := by
  refine ⟨fun l n _ hG c hc _ => ?_⟩
  cases n with
  | none => cases hG
  | some kd =>
    rcases kd with ⟨k, d⟩
    cases k with
    | zero => cases hc
    | succ m =>
      simp only [honestChainSystem, List.mem_singleton] at hc
      subst hc
      have hdl : l.dlookup () = some d := hG
      change Outcome (.queryBind () fun d' =>
        .pure (@decide (d = d') (Classical.propDecidable _))) l true l
      rw [outcome_queryBind_of_lookup hdl, outcome_pure]
      exact ⟨(@decide_eq_true _ (Classical.propDecidable _) rfl).symm, rfl⟩

private theorem honestChain_not_badLog (l : Log DigestAns) :
    ¬ BadLog honestChainVerifier honestChainSystem.Good l := by
  rintro ⟨n, hn, hng⟩
  cases n with
  | none => cases hn.1
  | some kd =>
    rcases kd with ⟨k, d⟩
    change Outcome (.queryBind () fun d' =>
      .pure (@decide (d = d') (Classical.propDecidable _))) l true l at hn
    cases hx : l.dlookup () with
    | none =>
      obtain ⟨_, hy⟩ := (outcome_queryBind_of_fresh hx _ _ _).mp hn
      have hlen := hy.prefix.length_le
      simp at hlen
    | some d' =>
      rw [outcome_queryBind_of_lookup hx, outcome_pure] at hn
      have heq : d = d' := @of_decide_eq_true _ (Classical.propDecidable _) hn.1.symm
      exact hng (heq ▸ hx)

private theorem honestChain_simKnowledgeSoundLoad :
    SimKnowledgeSoundLoad honestChainVerifier honestChainSystem.Good
      (fun (_ : Empty) _ => 0) (fun _ _ => 0) :=
  fun _ _ _ _ _ _ => (prob_eq_zero_of_outcome fun _ l _ hb => honestChain_not_badLog l hb).le

private theorem honestChain_acceptedSound :
    AcceptedSound honestChainSystem
      (fun n => match n with | some (0, _) => True | _ => False)
      (fun n => n.isSome = true)
      (fun n cs => n.isSome = true ∧ ∀ c ∈ cs, c.isSome = true) := by
  refine ⟨fun _ n _ hG _ => ?_, fun _ n _ hG _ => ?_⟩
  · cases n with
    | none => cases hG
    | some _ => rfl
  · cases n with
    | none => cases hG
    | some kd =>
      rcases kd with ⟨k, d⟩
      cases k with
      | zero => exact ⟨rfl, fun _ hc => by cases hc⟩
      | succ m =>
        refine ⟨rfl, fun c hc => ?_⟩
        simp only [honestChainSystem, List.mem_singleton] at hc
        subst hc
        rfl

private theorem honestChain_nodeAt_digest {l : Log DigestAns} :
    ∀ {p : List ℕ} {k : ℕ} {d : Digest} {n : Option (ℕ × Digest)},
      nodeAt honestChainSystem.children l (some (k, d)) p = some n → ∃ m, n = some (m, d)
  | [], k, _, _, hn => by
    simp only [nodeAt, Option.some.injEq] at hn
    exact ⟨k, hn.symm⟩
  | i :: p, 0, _, _, hn => by simp [nodeAt, honestChainSystem] at hn
  | i :: p, k + 1, d, n, hn => by
    cases i with
    | zero =>
      simp only [nodeAt, honestChainSystem, List.getElem?_cons_zero] at hn
      exact honestChain_nodeAt_digest hn
    | succ _ => simp [nodeAt, honestChainSystem] at hn

/-- **Honest non-vacuity witness.** Instantiates all hypotheses of `relativized_pcd_sound_of_sim`
(and `relativized_pcd_sound_logged_of_sim_load`) on `honestChainSystem` at depth `d` with the
honest 1-query adversary `query ()` returning `some (d, G ())`. The acceptance and oracle-consistency
premise holds with probability `1`, the relativized failure bound is `1 / 2 ^ 256 < 1`, and the
logged failure bound is `0 < 1`. -/
theorem honestChain_relativized_pcd_nonvacuous (d : ℕ) :
    let Leaf : Option (ℕ × Digest) → Prop :=
      fun n => match n with | some (0, _) => True | _ => False
    let TreeFails : (Log DigestAns → Option (ℕ × Digest) → List (Option (ℕ × Digest))) →
        Option (ℕ × Digest) → ℕ → Log DigestAns → Prop :=
      fun ch n₀ d' l => ∃ p m, p.length ≤ d' ∧ nodeAt ch l n₀ p = some m ∧ Leaf m ∧ m.isSome ≠ true
    let setup : OracleComp DigestAns Unit := .pure ()
    let adv : Unit → OracleComp DigestAns Digest := fun _ => query ()
    let root : Unit × Digest → Option (ℕ × Digest) := fun p => some (d, p.2)
    prob (fun rl l' => rl.1.2 = true ∧
        ∃ G : Unit → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent honestChainSystem rl.2 (root rl.1.1) d G)
      (resolveTree honestChainSystem d (fun r => root r.1)
        (experiment honestChainVerifier (afterSetup setup adv) root)) [] = 1 ∧
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : Unit → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent honestChainSystem rl.2 (root rl.1.1) d G) ∧
        TreeFails (pruneLeaves Leaf honestChainSystem.children) (root rl.1.1) d rl.2)
      (resolveTree honestChainSystem d (fun r => root r.1)
        (experiment honestChainVerifier (afterSetup setup adv) root)) [] ≤ 1 / (2 : ℝ) ^ 256 ∧
    (1 : ℝ) / (2 : ℝ) ^ 256 < 1 ∧
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged honestChainSystem l (root r.1) d ∧
        TreeFails (pruneLeaves Leaf honestChainSystem.children) (root r.1) d l)
      (experiment honestChainVerifier (afterSetup setup adv) root) [] ≤ 0 := by
  intro Leaf TreeFails setup adv root
  have hNotFails : ∀ (l : Log DigestAns) (n₀ : Option (ℕ × Digest)),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf honestChainSystem.children) l n₀ p = some n →
        RelativizedValid honestChainSystem l n) →
      (∀ l' n, RelativizedValid honestChainSystem l' n → Leaf n → n.isSome = true) →
      (∀ l' n, RelativizedValid honestChainSystem l' n → ¬ Leaf n →
        n.isSome = true ∧ ∀ c ∈ pruneLeaves Leaf honestChainSystem.children l' n, c.isSome = true) →
      (∀ l' n, Leaf n → pruneLeaves Leaf honestChainSystem.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf honestChainSystem.children) n₀ d l := by
    rintro l n₀ hall hleaf _ _ ⟨p, m, hp, hm, hL, hne⟩
    exact hne (hleaf l m (hall p m hp hm) hL)
  have hbound := relativized_pcd_sound_of_sim (setup := setup) (NS := 0) trivial
    (R := honestChainSystem) (B := fun _ => 0) (fun i => Empty.elim i)
    (M := 2 ^ 256) (by positivity) (fun _ => card_digest.ge)
    honestChain_relativized honestChain_simKnowledgeSoundLoad honestChain_acceptedSound
    TreeFails d hNotFails adv (Q := 1) (fun _ => queryBound_query ()) root
    (W := fun _ => 0) (fun i => Empty.elim i)
  have hlogBound := relativized_pcd_sound_logged_of_sim_load (setup := setup)
    (R := honestChainSystem) honestChain_relativized
    (simKnowledgeSoundAfterLoad_of_simLoad (setup := setup) (NS := 0) trivial (B := fun _ => 0)
      (fun i => Empty.elim i) honestChain_simKnowledgeSoundLoad)
    honestChain_acceptedSound TreeFails d hNotFails adv (Q := 1)
    (fun _ => queryBound_query ()) root (W := fun _ => 0) (fun i => Empty.elim i)
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · refine prob_eq_one_of_outcome fun ⟨⟨⟨⟨⟩, dVal⟩, b⟩, l⟩ l' hout => ?_
    obtain ⟨hr, ⟨_, hq⟩⟩ := outcome_resolveWith hout
    obtain ⟨⟨⟨⟩, a⟩, l₁, ha, hv⟩ := outcome_bind.mp hr
    obtain ⟨⟨⟩, l₀, hsetup, ha'⟩ := outcome_bind.mp ha
    obtain ⟨-, rfl⟩ := hsetup
    obtain ⟨d', l₁', hd', hpureA⟩ := outcome_bind.mp ha'
    obtain ⟨hpEq, rfl⟩ := hpureA
    obtain rfl : a = d' := congrArg Prod.snd hpEq
    obtain ⟨y₁, hyEq, rfl⟩ := (outcome_queryBind_of_fresh rfl _ _ _).mp hd'
    cases hyEq
    obtain ⟨v, l₂, hv', hpureV⟩ := outcome_bind.mp hv
    obtain ⟨rEq, rfl⟩ := hpureV
    cases rEq
    have hdl : ([(⟨(), dVal⟩ : Sigma DigestAns)]).dlookup () = some dVal := by simp
    change Outcome (.queryBind () fun y =>
      .pure (@decide (dVal = y) (Classical.propDecidable _)))
      ([(⟨(), dVal⟩ : Sigma DigestAns)]) b l at hv'
    rw [outcome_queryBind_of_lookup hdl, outcome_pure] at hv'
    obtain ⟨rfl, rfl⟩ := hv'
    refine ⟨@decide_eq_true _ (Classical.propDecidable _) rfl,
      l'.toFun fun _ => dVal, fun _ _ hxy => Log.toFun_of_dlookup _ hxy, ?_⟩
    intro p n _ hn _ c _ x y hxy
    obtain ⟨m, rfl⟩ := honestChain_nodeAt_digest hn
    cases x
    simp only [honestChainSystem, List.dlookup_cons_eq, Option.some.injEq] at hxy
    subst hxy
    exact Log.toFun_of_dlookup _ (dlookup_of_prefix hdl hq.prefix)
  · refine hbound.trans (le_of_eq ?_)
    norm_num
  · refine hlogBound.trans (le_of_eq ?_)
    norm_num

/-- System mirroring `soundBoolSystem` whose rejected node `false` satisfies `Good` and carries
child `[false]`, showing why the `Accepts R.verifier l n` guard in `Relativized.stays` is needed. -/
def acceptsGuardControl : RecSystem BitAns Bool where
  verifier := acceptTrue
  Good _ _ := True
  children _ b := bif b then [true] else [false]
  calls _ _ _ := []

/-- **The `Accepts` guard in `Relativized.stays` is essential.** `acceptsGuardControl` satisfies
`Relativized`, while the unguarded clause quantifying over bare `R.Good l n` is false at the
unaccepted node `false`. -/
theorem acceptsGuard_necessary :
    Relativized acceptsGuardControl ∧
    ¬ (∀ l n, acceptsGuardControl.Good l n →
        ∀ c ∈ acceptsGuardControl.children l n,
          CallsLogged (acceptsGuardControl.calls l n c) l →
          Outcome (acceptsGuardControl.verifier.verifyM c) l true l) := by
  refine ⟨⟨fun l n ⟨_, _, hacc⟩ _ c hc _ => ?_⟩, fun h => ?_⟩
  · have hn : n = true := hacc
    subst hn
    simp only [acceptsGuardControl, Bool.cond_true, List.mem_singleton] at hc
    subst hc
    exact ⟨rfl, rfl⟩
  · have hf := h [] false trivial false (by simp [acceptsGuardControl])
      (fun _ _ hx => by simp [acceptsGuardControl] at hx)
    cases hf.1

/-- **General refutation of `Relativized`.** If an accepted, witness-valid node carries a child
whose call table is logged, yet the verifier rejects that child against some oracle completing `l`,
then `Relativized R` fails. -/
theorem not_relativized_of_false_child {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}
    {R : RecSystem Y Node} {l : Log Y} {n c : Node}
    (hAcc : Accepts R.verifier l n) (hG : R.Good l n) (hc : c ∈ R.children l n)
    (hlog : CallsLogged (R.calls l n c) l) (f : ∀ x, Y x)
    (hrej : R.verifier.verdict (l.toFun f) c = false) :
    ¬ Relativized R := fun hRel => by
  have hst := hRel.stays l n hAcc hG c hc hlog
  have hrun := (R.verifier.run_eq c (l.toFun f)).symm.trans (hst.run_toFun f)
  rw [hrej] at hrun
  cases hrun

/-- Verifier of a node `(ok, child?)` parameterized by an in-circuit child check `childCheck`.
A leaf `(ok, none)` is accepted iff `ok = true`; an inner node `(ok, some c)` is accepted iff
`ok = true` and `childCheck c = true`. -/
def childCheckVerifier (childCheck : Bool → Bool) : RomVerifier BitAns (Bool × Option Bool) where
  verdict _ n := n.1 && match n.2 with | none => true | some c => childCheck c
  verifyM n := .pure (n.1 && match n.2 with | none => true | some c => childCheck c)
  queries := 0
  run_eq _ _ := rfl
  queryBound _ := trivial

/-- Recursive system parameterized by an in-circuit child check `childCheck`: `Good` holds iff the
node's own flag is `true` and its in-circuit child check accepts its child (when present). -/
def systemWithChildCheck (childCheck : Bool → Bool) : RecSystem BitAns (Bool × Option Bool) where
  verifier := childCheckVerifier childCheck
  Good _ n := n.1 = true ∧ match n.2 with | none => True | some c => childCheck c = true
  children _ n := match n.2 with | none => [] | some c => [(c, none)]
  calls _ _ _ := []

/-- With the genuine child check `id`, `systemWithChildCheck id` satisfies `Relativized`. -/
theorem relativized_honestChildCheck : Relativized (systemWithChildCheck id) := by
  refine ⟨fun _ ⟨_, mc⟩ _ ⟨_, hmc⟩ _ hc _ => ?_⟩
  cases mc with
  | none => cases hc
  | some ch =>
    have hch : ch = true := hmc
    subst hch
    simp only [systemWithChildCheck, List.mem_singleton] at hc
    subst hc
    exact ⟨rfl, rfl⟩

/-- **Accept-all negative control.** Replacing the in-circuit child check with `fun _ => true`
refutes `Relativized`: the parent `(true, some false)` is accepted and witness-valid, with logged
(empty) call table, yet its child `(false, none)` is rejected by the verifier. -/
theorem not_relativized_acceptAllChildCheck :
    ¬ Relativized (systemWithChildCheck fun _ => true) :=
  not_relativized_of_false_child
    (R := systemWithChildCheck fun _ => true) (l := []) (n := (true, some false))
    (c := (false, none))
    ⟨fun _ => false, fun _ _ h => by simp at h, rfl⟩
    ⟨rfl, rfl⟩
    (by simp [systemWithChildCheck])
    (fun _ _ h => by simp [systemWithChildCheck] at h)
    (fun _ => false)
    rfl

/-! ## 6. Closed ROM Soundness Theorems (No `ValidTreeCallsLogged` / `ValidTreeOracleConsistent`)

The theorems below split **strictly** on the `(a, l)`-only logging predicate `PairLogged P a l`
(never peeking at an oracle `G` outside `l`, so `prob_resolveWith_fst` applies without
circularity) and bound the unlogged branch via `prob_unlogged_pairs_le_inv_card` (`≤ 1 / 2 ^ 256`
on `v6` / `Digest`, `≤ 1 / 2 ^ 512` on `v7` / `Digest64`). They eliminate `ValidTreeCallsLogged`
and `ValidTreeOracleConsistent` from user-facing theorem statements while preserving the legacy
definitions above for downstream compatibility (`RelativizedRomSetup`). -/

/-- Every claimed `(query, answer)` pair in `P a l` is already recorded with the same answer in
the first-phase log `l` (`P a l ⊆ l`). Depends strictly on `(a, l)` — never on `G` or `l'`. -/
def PairLogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l : Log Y) : Prop :=
  ∀ e, P a l e → l.dlookup e.1 = some e.2

/-- Every claimed `(query, answer)` pair in `P a l` agrees with the resolved oracle log `l'`. -/
def PairResolved {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l l' : Log Y) : Prop :=
  ∀ e, P a l e → l'.dlookup e.1 = some e.2

/-- All `(query, answer)` entries resolved by `R.calls l n c` across every edge from nodes at depth
`< d` in the `l`-extracted tree rooted at `root a`. Depends strictly on `(a, l)`. -/
def treeClaimedPairs {X : Type} {Y : X → Type} [DecidableEq X] {Node α : Type}
    (R : RecSystem Y Node) (root : α → Node) (d : ℕ) (a : α) (l : Log Y) (e : Sigma Y) : Prop :=
  ∃ (p : List ℕ) (n : Node), p.length < d ∧ nodeAt R.children l (root a) p = some n ∧
    ∃ c ∈ R.children l n, (R.calls l n c).dlookup e.1 = some e.2

/-- **Non-circular `(a, l)`-only split lemma.** For any `(a, l)`-only pair family `P` and event
`Ev`, the probability in `resolveWith E₀ post` that all pairs in `P a l` match the resolved log
`l'` and `Ev a l` holds is at most the probability in `E₀` alone that `P a l ⊆ l` and `Ev a l`,
plus `1 / M`. Splitting strictly on `(a, l)`-only `PairLogged P a l` keeps `prob_resolveWith_fst`
completely non-circular; the unlogged branch is bounded by `prob_unlogged_pairs_le_inv_card`. -/
theorem prob_rom_split_logged_le
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {α β : Type} (E₀ : OracleComp Y α) (post : α → Log Y → OracleComp Y β)
    (P : α → Log Y → Sigma Y → Prop) (Ev : α → Log Y → Prop)
    {M : ℕ} (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x)) :
    prob (fun al l' => PairResolved P al.1 al.2 l' ∧ Ev al.1 al.2) (resolveWith E₀ post) [] ≤
      prob (fun a l => PairLogged P a l ∧ Ev a l) E₀ [] + 1 / (M : ℝ) := by
  refine (prob_le_add_of_outcome
    (E₁ := fun al _ => PairLogged P al.1 al.2 ∧ Ev al.1 al.2)
    (E₂ := fun al l' => PairResolved P al.1 al.2 l' ∧ ¬ PairLogged P al.1 al.2)
    fun al l' _ ⟨hres, hev⟩ => ?_).trans ?_
  · refine add_le_add ?_
      (prob_unlogged_pairs_le_inv_card E₀ post P hM hcard)
    rw [prob_resolveWith_fst (E := fun a l => PairLogged P a l ∧ Ev a l)]
  · by_cases hlog : PairLogged P al.1 al.2
    · exact Or.inl ⟨hlog, hev⟩
    · exact Or.inr ⟨hres, hlog⟩

/-- **Closed generic ROM PCD soundness (`prob_rom_treeFails_le`).** Eliminates both
`ValidTreeCallsLogged` and `ValidTreeOracleConsistent` from the user-facing statement. Splits
strictly on `(a, l)`-only `PairLogged P r l` (never peeking at `G` outside `l`), applies
`prob_resolveWith_fst` to the logged branch (reduced to `BadLog` via `all_relativizedValid_of_not_badLog`
and `hSim`), and bounds the unlogged branch by `1 / M` via `prob_unlogged_pairs_le_inv_card`. -/
theorem prob_rom_treeFails_le
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K ι α_post : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root)
    (P : ((K × A) × Bool) → Log Y → Sigma Y → Prop)
    (post : ((K × A) × Bool) → Log Y → OracleComp Y α_post)
    (hcover : ∀ r l, r.2 = true → PairLogged P r l →
      ∀ (p : List ℕ) (n : Node), p.length < d → nodeAt R.children l (root r.1) p = some n →
        ∀ c ∈ R.children l n, CallsLogged (R.calls l n c) l) :
    prob (fun rl l' =>
        rl.1.2 = true ∧
        PairResolved P rl.1 rl.2 l' ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveWith (experiment R.verifier (afterSetup setup adv) root) post) [] ≤
      min 1 (κ Q W) + 1 / (M : ℝ) := by
  let E₀ := experiment R.verifier (afterSetup setup adv) root
  have hsplit := prob_rom_split_logged_le E₀ post P
    (fun r l => r.2 = true ∧ TreeFails (pruneLeaves Leaf R.children) (root r.1) d l)
    hM hcard
  refine (prob_mono (fun rl l' ⟨hacc, hres, hF⟩ => ⟨hres, hacc, hF⟩) _ []).trans (hsplit.trans ?_)
  refine add_le_add ?_ le_rfl
  refine le_min ((prob_le_one _ _ _)) ?_
  refine (prob_mono_of_outcome (E' := fun _ l => BadLog R.verifier R.Good l)
    fun r l hr ⟨hlog, hacc, hF⟩ => ?_).trans (hSim A adv Q W hQ root hW)
  by_contra hnb
  have hvalidLog : ValidTreeCallsLogged R l (root r.1) d :=
    fun p n hp hn _ c hc => hcover r l hacc hlog p n hp hn c hc
  exact not_treeFails_of_all_valid hAcc hNotFails
    (all_relativizedValid_of_not_badLog hRel (root_stays_after hr hacc) hnb hvalidLog) hF

/-- **Closed ROM PCD soundness specialized to `treeClaimedPairs` in `resolveTree`.** Zero
`ValidTreeCallsLogged`, zero `ValidTreeOracleConsistent`, zero `∃ G` quantifier. -/
theorem prob_rom_treeFails_claimedPairs_le
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K ι : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun rl l' =>
        rl.1.2 = true ∧
        PairResolved (treeClaimedPairs R (fun r => root r.1) d) rl.1 rl.2 l' ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ Q W) + 1 / (M : ℝ) :=
  prob_rom_treeFails_le hM hcard hRel hSim hAcc TreeFails d hNotFails adv hQ root hW
    (treeClaimedPairs R (fun r => root r.1) d)
    (fun r l => queryAll (treeCalls R l (root r.1) d))
    (fun _ _ _ hlog p n hp hn c hc x y hxy =>
      hlog ⟨x, y⟩ ⟨p, n, hp, hn, c, hc, hxy⟩)

/-- **Closed ROM PCD soundness specialized to `treeCalls` in `resolveTree`.** Requires only that
every entry in `treeCalls R l (root r.1) d` matches the resolved oracle log `l'`. -/
theorem prob_rom_treeFails_treeCalls_le
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Node K ι : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun rl l' =>
        rl.1.2 = true ∧
        (∀ e ∈ treeCalls R rl.2 (root rl.1.1) d, l'.dlookup e.1 = some e.2) ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ Q W) + 1 / (M : ℝ) :=
  prob_rom_treeFails_le hM hcard hRel hSim hAcc TreeFails d hNotFails adv hQ root hW
    (fun r l e => e ∈ treeCalls R l (root r.1) d)
    (fun r l => queryAll (treeCalls R l (root r.1) d))
    (fun _ _ _ hlog _p _n hp hn _c hc x y hxy =>
      hlog ⟨x, y⟩ (mem_treeCalls_of_nodeAt hp hn hc (mem_of_dlookup_eq_some hxy)))

/-- **Closed `v6` ROM PCD soundness (`≤ min 1 (κ Q W) + 1 / 2 ^ 256`)** over `ByteAns` (`Digest`). -/
theorem prob_rom_treeFails_v6_le
    {Node K ι : Type} {setup : OracleComp ByteAns K} {R : RecSystem ByteAns Node}
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {wt : ι → DomainSep.KeyedInput → ℕ} {κ : ℕ → (ι → ℕ) → ℝ}
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log ByteAns → Node → List Node) → Node → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log ByteAns) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun rl l' =>
        rl.1.2 = true ∧
        PairResolved (treeClaimedPairs R (fun r => root r.1) d) rl.1 rl.2 l' ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ Q W) + 1 / (2 : ℝ) ^ 256 := by
  have h := prob_rom_treeFails_claimedPairs_le (M := 2 ^ 256) (by positivity)
    (fun _ => card_digest.ge) hRel hSim hAcc TreeFails d hNotFails adv hQ root hW
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Closed `v7` ROM PCD soundness (`≤ min 1 (κ Q W) + 1 / 2 ^ 512`)** over any 512-bit answer
family (in particular `fun _ => Cryptix.CertiFRI.P3.Digest64` via `Cryptix.CertiFRI.P3.card_digest64`). -/
theorem prob_rom_treeFails_v7_le
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    (hcard512 : ∀ x, 2 ^ 512 ≤ Fintype.card (Y x))
    {Node K ι : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ}
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun rl l' =>
        rl.1.2 = true ∧
        PairResolved (treeClaimedPairs R (fun r => root r.1) d) rl.1 rl.2 l' ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ Q W) + 1 / (2 : ℝ) ^ 512 := by
  have h := prob_rom_treeFails_claimedPairs_le (M := 2 ^ 512) (by positivity)
    hcard512 hRel hSim hAcc TreeFails d hNotFails adv hQ root hW
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

/-- **Closed `Digest64` specialization of `prob_rom_treeFails_v7_le`** using
`Cryptix.CertiFRI.P3.card_digest64` (`Fintype.card Digest64 = 2 ^ 512`). -/
theorem prob_rom_treeFails_digest64_le
    {X : Type} {Node K ι : Type} [DecidableEq X]
    {setup : OracleComp (fun _ : X => Cryptix.CertiFRI.P3.Digest64) K}
    {R : RecSystem (fun _ : X => Cryptix.CertiFRI.P3.Digest64) Node}
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ}
    (hRel : Relativized R)
    (hSim : SimKnowledgeSoundAfterLoad setup R.verifier R.Good wt κ)
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    (TreeFails : (Log (fun _ : X => Cryptix.CertiFRI.P3.Digest64) → Node → List Node) →
      Node → ℕ → Log (fun _ : X => Cryptix.CertiFRI.P3.Digest64) → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log (fun _ : X => Cryptix.CertiFRI.P3.Digest64)) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf R.children) n₀ d l)
    {A : Type} (adv : K → OracleComp (fun _ : X => Cryptix.CertiFRI.P3.Digest64) A)
    {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun rl l' =>
        rl.1.2 = true ∧
        PairResolved (treeClaimedPairs R (fun r => root r.1) d) rl.1 rl.2 l' ∧
        TreeFails (pruneLeaves Leaf R.children) (root rl.1.1) d rl.2)
      (resolveTree R d (fun r => root r.1)
        (experiment R.verifier (afterSetup setup adv) root)) [] ≤
      min 1 (κ Q W) + 1 / (2 : ℝ) ^ 512 :=
  prob_rom_treeFails_v7_le (fun _ => Cryptix.CertiFRI.P3.card_digest64.ge)
    hRel hSim hAcc TreeFails d hNotFails adv hQ root hW

/-- **Closed two-key `v6` weak-verifier 123-bit ROM PCD soundness** — zero `ValidTreeCallsLogged`
and zero `ValidTreeOracleConsistent` in the theorem statement. -/
theorem twoKeyWeak_rom_treeFails_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        Relativized R →
        ∀ (Holds : ByteNode → Prop) (Witnessed : ByteNode → List ByteNode → Prop),
        AcceptedSound R (IsVmNode kA kV) Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → IsVmNode kA kV n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ IsVmNode kA kV n →
            Witnessed n (pruneLeaves (IsVmNode kA kV) R.children l' n)) →
          (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) R.children l' n = []) →
          ¬ TreeFails (pruneLeaves (IsVmNode kA kV) R.children) n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun rl l' =>
              rl.1.2 = true ∧
              PairResolved (treeClaimedPairs R (fun r => root r.1) d) rl.1 rl.2 l' ∧
              TreeFails (pruneLeaves (IsVmNode kA kV) R.children) (root rl.1.1) d rl.2)
            (resolveTree R d (fun r => root r.1)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root)) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
              1 / (2 : ℝ) ^ 256 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  obtain ⟨vA, hvA, vV, hvV, hSim⟩ := twoKeyWeak_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro children calls R hRel Holds Witnessed hAcc TreeFails d hNotFails A adv Q hQ root W hW NS
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hcore := prob_rom_treeFails_v6_le (R := R) hRel
    (simKnowledgeSoundAfterLoad_of_simLoad hS
      (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
      (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) hSim)
    hAcc TreeFails d hNotFails adv hQ root hW
  exact hcore.trans (add_le_add (twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV
    hvA hvV children calls Q W) le_rfl)

/-- Non-vacuity witness for `prob_rom_treeFails_claimedPairs_le` (no `ValidTreeCallsLogged` /
`ValidTreeOracleConsistent`): on `honestChainSystem`, acceptance and `PairResolved` hold with
probability `1` while `TreeFails` is bounded by `1 / 2 ^ 256 < 1`. -/
theorem honestChain_rom_treeFails_nonvacuous (d : ℕ) :
    let Leaf : Option (ℕ × Digest) → Prop :=
      fun n => match n with | some (0, _) => True | _ => False
    let TreeFails : (Log DigestAns → Option (ℕ × Digest) → List (Option (ℕ × Digest))) →
        Option (ℕ × Digest) → ℕ → Log DigestAns → Prop :=
      fun ch n₀ d' l => ∃ p m, p.length ≤ d' ∧ nodeAt ch l n₀ p = some m ∧ Leaf m ∧ m.isSome ≠ true
    let setup : OracleComp DigestAns Unit := .pure ()
    let adv : Unit → OracleComp DigestAns Digest := fun _ => query ()
    let root : Unit × Digest → Option (ℕ × Digest) := fun p => some (d, p.2)
    prob (fun rl l' => rl.1.2 = true ∧
        PairResolved (treeClaimedPairs honestChainSystem (fun r => root r.1) d) rl.1 rl.2 l')
      (resolveTree honestChainSystem d (fun r => root r.1)
        (experiment honestChainVerifier (afterSetup setup adv) root)) [] = 1 ∧
    prob (fun rl l' => rl.1.2 = true ∧
        PairResolved (treeClaimedPairs honestChainSystem (fun r => root r.1) d) rl.1 rl.2 l' ∧
        TreeFails (pruneLeaves Leaf honestChainSystem.children) (root rl.1.1) d rl.2)
      (resolveTree honestChainSystem d (fun r => root r.1)
        (experiment honestChainVerifier (afterSetup setup adv) root)) [] ≤ 1 / (2 : ℝ) ^ 256 := by
  intro Leaf TreeFails setup adv root
  have hNotFails : ∀ (l : Log DigestAns) (n₀ : Option (ℕ × Digest)),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves Leaf honestChainSystem.children) l n₀ p = some n →
        RelativizedValid honestChainSystem l n) →
      (∀ l' n, RelativizedValid honestChainSystem l' n → Leaf n → n.isSome = true) →
      (∀ l' n, RelativizedValid honestChainSystem l' n → ¬ Leaf n →
        n.isSome = true ∧ ∀ c ∈ pruneLeaves Leaf honestChainSystem.children l' n, c.isSome = true) →
      (∀ l' n, Leaf n → pruneLeaves Leaf honestChainSystem.children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf honestChainSystem.children) n₀ d l := by
    rintro l n₀ hall hleaf _ _ ⟨p, m, hp, hm, hL, hne⟩
    exact hne (hleaf l m (hall p m hp hm) hL)
  have hbound := prob_rom_treeFails_claimedPairs_le (M := 2 ^ 256) (by positivity)
    (fun _ => card_digest.ge) honestChain_relativized
    (simKnowledgeSoundAfterLoad_of_simLoad (setup := setup) (NS := 0) trivial (B := fun _ => 0)
      (fun i => Empty.elim i) honestChain_simKnowledgeSoundLoad)
    honestChain_acceptedSound TreeFails d hNotFails adv (Q := 1)
    (fun _ => queryBound_query ()) root (W := fun _ => 0) (fun i => Empty.elim i)
  refine ⟨?_, ?_⟩
  · refine prob_eq_one_of_outcome fun ⟨⟨⟨⟨⟩, dVal⟩, b⟩, l⟩ l' hout => ?_
    obtain ⟨hr, ⟨_, hq⟩⟩ := outcome_resolveWith hout
    obtain ⟨⟨⟨⟩, a⟩, l₁, ha, hv⟩ := outcome_bind.mp hr
    obtain ⟨⟨⟩, l₀, hsetup, ha'⟩ := outcome_bind.mp ha
    obtain ⟨-, rfl⟩ := hsetup
    obtain ⟨d', l₁', hd', hpureA⟩ := outcome_bind.mp ha'
    obtain ⟨hpEq, rfl⟩ := hpureA
    obtain rfl : a = d' := congrArg Prod.snd hpEq
    obtain ⟨y₁, hyEq, rfl⟩ := (outcome_queryBind_of_fresh rfl _ _ _).mp hd'
    cases hyEq
    obtain ⟨v, l₂, hv', hpureV⟩ := outcome_bind.mp hv
    obtain ⟨rEq, rfl⟩ := hpureV
    cases rEq
    have hdl : ([(⟨(), dVal⟩ : Sigma DigestAns)]).dlookup () = some dVal := by simp
    change Outcome (.queryBind () fun y =>
      .pure (@decide (dVal = y) (Classical.propDecidable _)))
      ([(⟨(), dVal⟩ : Sigma DigestAns)]) b l at hv'
    rw [outcome_queryBind_of_lookup hdl, outcome_pure] at hv'
    obtain ⟨rfl, rfl⟩ := hv'
    refine ⟨@decide_eq_true _ (Classical.propDecidable _) rfl, ?_⟩
    rintro ⟨x, y⟩ ⟨p, n, _, hn, c, _, hxy⟩
    obtain ⟨m, rfl⟩ := honestChain_nodeAt_digest hn
    cases x
    simp only [honestChainSystem, List.dlookup_cons_eq, Option.some.injEq] at hxy
    subst hxy
    exact dlookup_of_prefix hdl hq.prefix
  · refine hbound.trans (le_of_eq ?_)
    norm_num

end Ix.Cert.Aggr.RelativizedRom

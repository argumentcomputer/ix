import Ix.Cert.Aggr.RelativizedRom
import Ix.Cert.Aggr.FixedCheckM

set_option autoImplicit false
set_option exponentiation.threshold 300

/-! # Post-Setup Relativized-ROM Recursion Engine (`Ix.Cert.Aggr.RelativizedRomSetup`)

Extends `Ix.Cert.Aggr.RelativizedRom` to recursive systems whose verifier checks a key committed
during a setup computation `setup : OracleComp Y K` (such as `twoKeySetup`, which hashes the fixed
traces `TA` and `TV` via `merkleRootComp`).

Because an in-circuit recursive verifier never re-hashes `TA` or `TV`, its per-child call table
`(R k).calls l n c` records only the in-circuit queries of `pinnedBatchCheckWeakM`, while the
fixed-trace root queries live in the setup log `l₀ <+: l`. `RelativizedAfter setup R` accordingly
guards child-verification completeness by `Outcome setup [] k l₀` and `l₀ <+: l`.

## Main results

1. **Post-setup relativized interface & experiments:**
   - `RelativizedAfter setup R`: `Relativized` guarded by a setup outcome `Outcome setup [] k l₀`
     and log prefix `l₀ <+: l`, allowing the recursive system `R : K → RecSystem Y Node` to depend
     on the setup output `k : K`.
   - `RelativizedAfter.of_relativized`: every family satisfying `Relativized (R k)` satisfies
     `RelativizedAfter setup R`.
   - `experimentAfter`, `resolveTreeAfter`, and their equalities `experimentAfter_const`,
     `resolveTreeAfter_const` reducing to `experiment` and `resolveTree` when the verifier or
     system is independent of `k`.
   - `SimKnowledgeSoundDepAfterLoad` and `simKnowledgeSoundDepAfterLoad_of_const`,
     `simKnowledgeSoundDepAfterLoad_of_simLoad_const`.
2. **Depth-independent post-setup PCD soundness:**
   - `prob_unlogged_after_le_inv_card`: single-query `1 / M` bound on oracle-consistent unlogged
     edge tables in `resolveTreeAfter`, with zero dependence on depth, branching factor, or tree
     size.
   - `all_relativizedValid_after_of_not_badLog`,
     `relativized_pcd_all_valid_afterSetup_logged_of_sim_load`,
     `relativized_pcd_all_valid_afterSetup_of_sim_load`.
   - `relativized_pcd_sound_afterSetup_of_sim_load` and
     `relativized_pcd_sound_afterSetup_logged_of_sim_load`: named, adversary-independent PCD
     soundness with extractor `(fun l n => RelativizedValid (R k) l n, pruneLeaves (Leaf k) (R k).children)`.
3. **Concrete two-key entry-gated weak instantiation (123 bits, no existential verifier):**
   - `twoKeyWeakM_gated_relativized_pcd_afterSetup_bits_123` and
     `twoKeyWeakM_gated_relativized_pcd_afterSetup_logged_bits_123`.
   - `twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123`,
     `twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123` (setup-indexed `children` and
     `calls`), and `twoKeyEntryWeakM_relativized_pcd_bits_123`,
     `twoKeyEntryWeakM_relativized_pcd_logged_bits_123` (constant `children` and `calls`), all
     backed by the concrete sequential `fixedCheckWeakM` and `twoKeyWeakM_simKnowledgeSoundLoad`
     with bound `((NS + Q) + queries + max (W true) (W false)) / 2 ^ 123 + 1 / 2 ^ 256` (no depth,
     branching-factor, or tree-size factor, no `ChildKnowledgeAfter`, no existential `verifyM`).
4. **Non-vacuity witness and negative controls:**
   - `setupBoundChain_relativizedAfter_pcd_nonvacuous`: oracle-querying chain whose setup samples
     a 256-bit key (`false ↦ k`) omitted from child call tables (`[⟨true, d⟩]`), satisfying
     `RelativizedAfter` and all PCD hypotheses with acceptance and consistency probability `1` and
     failure bound `1 / 2 ^ 256 < 1` (`0` in the logged variant).
   - `not_relativized_setupBoundSystem`: proves `¬ Relativized (setupBoundSystem k)`, separating
     `RelativizedAfter` from unguarded `Relativized` when setup queries are absent from `calls`.
   - `setupBound_not_outcome_of_setup_mismatch`, `setupBound_not_outcome_of_unlogged_child`,
     `not_relativizedAfter_of_false_child`, `not_relativizedAfter_badChildRoot`, and
     `exists_distinct_digest_setup_controls`: show that both setup-root mismatch (`l₀` root
     disagreement) and unlogged child queries break completeness.

All declarations carry explicit binders (no section `variable`s).
-/

namespace Ix.Cert.Aggr.RelativizedRomSetup

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.MultiStarkAggrPcd
open Ix.Cert.Aggr.RelativizedRom Ix.Cert.Aggr.FixedCheckM
open Ix.Cert.MultiStark.Pinned
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3

/-! ## 1. Post-Setup Relativized Interface and Experiments -/

/-- **Post-setup relativized child-verification soundness.** Whenever `setup` ran from `[]` to
produce `k : K` with setup log `l₀`, `l₀` is a prefix of the current log `l`, a node `n` is
accepted by `(R k).verifier` against an oracle agreeing with `l`, and `(R k).Good l n` holds,
every child `c ∈ (R k).children l n` whose recorded oracle-gate table `(R k).calls l n c` is logged
in `l` (`CallsLogged`) is accepted by `(R k).verifier.verifyM c` from `l` without fresh queries. -/
structure RelativizedAfter {X : Type} {Y : X → Type} [DecidableEq X] {K Node : Type}
    (setup : OracleComp Y K) (R : K → RecSystem Y Node) : Prop where
  /-- Post-setup completeness step from an accepted, witness-valid parent to each logged child. -/
  stays : ∀ k l₀ l n, Outcome setup [] k l₀ → l₀ <+: l →
    Accepts (R k).verifier l n → (R k).Good l n →
    ∀ c ∈ (R k).children l n, CallsLogged ((R k).calls l n c) l →
    Outcome ((R k).verifier.verifyM c) l true l

/-- Any unguarded `Relativized` family satisfies `RelativizedAfter` for every `setup`. -/
theorem RelativizedAfter.of_relativized {X : Type} {Y : X → Type} [DecidableEq X] {K Node : Type}
    {setup : OracleComp Y K} {R : K → RecSystem Y Node}
    (h : ∀ k, RelativizedRom.Relativized (R k)) : RelativizedAfter setup R :=
  ⟨fun k _ l n _ _ hAcc hG c hc hlog => (h k).stays l n hAcc hG c hc hlog⟩

/-- Run `setup` to obtain `k : K`, run `adv k` to obtain `a : A`, and evaluate
`(V k).verifyM (root (k, a))`, returning `((k, a), verdict)`. -/
def experimentAfter {X : Type} {Y : X → Type} {K Node A : Type}
    (V : K → RomVerifier Y Node) (setup : OracleComp Y K) (adv : K → OracleComp Y A)
    (root : K × A → Node) : OracleComp Y ((K × A) × Bool) :=
  setup.bind fun k =>
    (adv k).bind fun a =>
      ((V k).verifyM (root (k, a))).bind fun b => .pure ((k, a), b)

/-- When the verifier does not depend on `k`, `experimentAfter` equals
`experiment V₀ (afterSetup setup adv) root`. -/
theorem experimentAfter_const {X : Type} {Y : X → Type} {K Node A : Type}
    (V₀ : RomVerifier Y Node) (setup : OracleComp Y K) (adv : K → OracleComp Y A)
    (root : K × A → Node) :
    experimentAfter (fun _ => V₀) setup adv root = experiment V₀ (afterSetup setup adv) root := by
  unfold experimentAfter Recursion.experiment afterSetup
  simp only [OracleComp.bind_assoc, OracleComp.pure_bind]

/-- Decompose an outcome of `experimentAfter` into its setup outcome `(r.1.1, l₀)`, adversary
outcome `(r.1.2, l₁)`, verifier outcome `(r.2, l)`, and prefix relation `l₀ <+: l`. -/
theorem outcome_experimentAfter {X : Type} {Y : X → Type} [DecidableEq X] {K Node A : Type}
    {V : K → RomVerifier Y Node} {setup : OracleComp Y K} {adv : K → OracleComp Y A}
    {root : K × A → Node} {r : (K × A) × Bool} {l : Log Y}
    (h : Outcome (experimentAfter V setup adv root) [] r l) :
    ∃ l₀ l₁ : Log Y,
      Outcome setup [] r.1.1 l₀ ∧
      Outcome (adv r.1.1) l₀ r.1.2 l₁ ∧
      Outcome ((V r.1.1).verifyM (root r.1)) l₁ r.2 l ∧
      l₀ <+: l := by
  obtain ⟨k, l₀, hk, h1⟩ := outcome_bind.mp h
  obtain ⟨a, l₁, ha, h2⟩ := outcome_bind.mp h1
  obtain ⟨b, l₂, hb, h3⟩ := outcome_bind.mp h2
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h3
  exact ⟨l₀, l₁, hk, ha, hb, ha.prefix.trans hb.prefix⟩

/-- Run `c` from `[]` to obtain `(a, l)`, then lazily query every oracle key occurring in
`treeCalls (R (keyOf a)) l (root a) d`. -/
def resolveTreeAfter {X : Type} {Y : X → Type} [DecidableEq X] {K Node α : Type}
    (R : K → RecSystem Y Node) (d : ℕ) (keyOf : α → K) (root : α → Node)
    (c : OracleComp Y α) : OracleComp Y (α × Log Y) :=
  resolveWith c fun a l => queryAll (treeCalls (R (keyOf a)) l (root a) d)

/-- When `R` does not depend on `k`, `resolveTreeAfter` equals `resolveTree`. -/
theorem resolveTreeAfter_const {X : Type} {Y : X → Type} [DecidableEq X] {K Node α : Type}
    (R₀ : RecSystem Y Node) (d : ℕ) (keyOf : α → K) (root : α → Node)
    (c : OracleComp Y α) :
    resolveTreeAfter (fun _ => R₀) d keyOf root c = resolveTree R₀ d root c :=
  rfl

/-- **Post-setup simultaneous knowledge soundness for a setup-indexed family `(V, Good)`**: on the
final log of `experimentAfter V setup adv root`, the probability that `BadLog (V k) (Good k) l`
holds (for the actual setup output `k = r.1.1`) is at most `κ Q W`. -/
def SimKnowledgeSoundDepAfterLoad {X : Type} {Y : X → Type} [DecidableEq X]
    [∀ x, Fintype (Y x)] {K Node ι : Type} (setup : OracleComp Y K)
    (V : K → RomVerifier Y Node) (Good : K → Log Y → Node → Prop)
    (wt : ι → X → ℕ) (κ : ℕ → (ι → ℕ) → ℝ) : Prop :=
  ∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ) (W : ι → ℕ), (∀ k, (adv k).QueryBound Q) →
    ∀ root : K × A → Node, LoadBounded wt W A adv root →
      prob (fun r l => BadLog (V r.1.1) (Good r.1.1) l)
        (experimentAfter V setup adv root) [] ≤ κ Q W

/-- A constant `(V₀, Good₀)` satisfying `SimKnowledgeSoundAfterLoad` satisfies
`SimKnowledgeSoundDepAfterLoad`. -/
theorem simKnowledgeSoundDepAfterLoad_of_const {X : Type} {Y : X → Type} [DecidableEq X]
    [∀ x, Fintype (Y x)] {K Node ι : Type} {setup : OracleComp Y K} {V₀ : RomVerifier Y Node}
    {Good₀ : Log Y → Node → Prop} {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ}
    (h : SimKnowledgeSoundAfterLoad setup V₀ Good₀ wt κ) :
    SimKnowledgeSoundDepAfterLoad setup (fun _ => V₀) (fun _ => Good₀) wt κ := by
  intro A adv Q W hQ root hW
  rw [experimentAfter_const]
  exact h A adv Q W hQ root hW

/-- Lift unrestricted `SimKnowledgeSoundLoad` for a constant `(V₀, Good₀)` into
`SimKnowledgeSoundDepAfterLoad` after a setup bounded by `NS` queries. -/
theorem simKnowledgeSoundDepAfterLoad_of_simLoad_const {X : Type} {Y : X → Type} [DecidableEq X]
    [∀ x, Fintype (Y x)] {K Node ι : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {V₀ : RomVerifier Y Node} {Good₀ : Log Y → Node → Prop}
    {wt : ι → X → ℕ} {B : ι → ℕ} (hB : ∀ i x, wt i x ≤ B i)
    {κ : ℕ → (ι → ℕ) → ℝ} (h : SimKnowledgeSoundLoad V₀ Good₀ wt κ) :
    SimKnowledgeSoundDepAfterLoad setup (fun _ => V₀) (fun _ => Good₀) wt fun Q W =>
      κ ((NS + Q) + V₀.queries) (fun i => NS * B i + W i + V₀.queries * B i) :=
  simKnowledgeSoundDepAfterLoad_of_const (simKnowledgeSoundAfterLoad_of_simLoad hS hB h)

/-! ## 2. Unlogged-Query Bound and Post-Setup PCD Soundness -/

private theorem mem_of_dlookup_eq_some {X : Type} {Y : X → Type} [DecidableEq X] :
    ∀ {l : Log Y} {x : X} {y : Y x}, l.dlookup x = some y → ⟨x, y⟩ ∈ l
  | [], _, _, h => by simp at h
  | ⟨a, _⟩ :: rest, x, y, h => by
    by_cases hxa : x = a
    · subst hxa
      simp only [List.dlookup_cons_eq, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · rw [List.dlookup_cons_ne _ _ hxa] at h
      exact List.mem_cons_of_mem _ (mem_of_dlookup_eq_some h)

private def validTreePairsAfter {X : Type} {Y : X → Type} [DecidableEq X] {K Node α : Type}
    (R : K → RecSystem Y Node) (keyOf : α → K) (root : α → Node) (d : ℕ)
    (a : α) (l : Log Y) (e : Sigma Y) : Prop :=
  ∃ (p : List ℕ) (n : Node), p.length < d ∧ nodeAt (R (keyOf a)).children l (root a) p = some n ∧
    RelativizedValid (R (keyOf a)) l n ∧
    ∃ c ∈ (R (keyOf a)).children l n, ((R (keyOf a)).calls l n c).dlookup e.1 = some e.2

/-- **Post-setup unlogged-query bound (`resolveTreeAfter`).** Generalizes
`RelativizedRom.prob_unlogged_le_inv_card` to a setup-indexed family `R : K → RecSystem Y Node`,
paying `1 / M` with zero factor in depth, branching factor, or tree size. -/
theorem prob_unlogged_after_le_inv_card
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {K Node α : Type} (E₀ : OracleComp Y α) (R : K → RecSystem Y Node) (keyOf : α → K)
    (root : α → Node) (d : ℕ) {M : ℕ} (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x)) :
    prob (fun al l' =>
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R (keyOf al.1)) al.2 (root al.1) d G) ∧
        ¬ ValidTreeCallsLogged (R (keyOf al.1)) al.2 (root al.1) d)
      (resolveTreeAfter R d keyOf root E₀) [] ≤ 1 / (M : ℝ) := by
  refine (prob_mono_of_outcome fun ⟨a, l⟩ l' hout ⟨⟨G, hG, hcon⟩, hunlog⟩ => ?_).trans
    (prob_unlogged_pairs_le_inv_card E₀ (fun a l => queryAll (treeCalls (R (keyOf a)) l (root a) d))
      (validTreePairsAfter R keyOf root d) hM hcard)
  obtain ⟨-, ⟨_, hq⟩⟩ := outcome_resolveWith hout
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨p, n, hp, hn, hvn, c, hc, hxy⟩
    have hGx : G x = y := hcon p n hp hn hvn c hc x y hxy
    have hmem : (⟨x, y⟩ : Sigma Y) ∈ treeCalls (R (keyOf a)) l (root a) d :=
      mem_treeCalls_of_nodeAt hp hn hc (mem_of_dlookup_eq_some hxy)
    obtain ⟨y', hy'⟩ := outcome_queryAll_mem hq ⟨x, y⟩ hmem
    have hyEq : y' = y := (hG x y' hy').symm.trans hGx
    exact hyEq ▸ hy'
  · exact fun hall => hunlog fun p n hp hn hvn c hc x y hxy =>
      hall ⟨x, y⟩ ⟨p, n, hp, hn, hvn, c, hc, hxy⟩

/-- **Deterministic post-setup depth-independent induction.** Under `RelativizedAfter setup R` with
`Outcome setup [] k l₀` and `l₀ <+: l`, if the root `n₀` accepts from `l` without fresh queries,
`l` is not a `BadLog` for `R k`, and `ValidTreeCallsLogged (R k) l n₀ d` holds, then every node
reachable at depth `≤ d` satisfies `RelativizedValid (R k) l n`. -/
theorem all_relativizedValid_after_of_not_badLog
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Nonempty (Y x)] {K Node : Type}
    {setup : OracleComp Y K} {R : K → RecSystem Y Node}
    (hRel : RelativizedAfter setup R) {k : K} {l₀ l : Log Y} {n₀ : Node} {d : ℕ}
    (hsetup : Outcome setup [] k l₀) (hpre : l₀ <+: l)
    (hroot : Outcome ((R k).verifier.verifyM n₀) l true l)
    (hnb : ¬ BadLog (R k).verifier (R k).Good l)
    (hlog : ValidTreeCallsLogged (R k) l n₀ d) :
    ∀ (p : List ℕ) (n : Node), p.length ≤ d → nodeAt (R k).children l n₀ p = some n →
      RelativizedValid (R k) l n := by
  have valid_of_stays : ∀ m, Outcome ((R k).verifier.verifyM m) l true l →
      RelativizedValid (R k) l m :=
    fun m hm => ⟨hm, by_contra fun hng => hnb ⟨m, hm, hng⟩⟩
  suffices ∀ (j : ℕ) (p : List ℕ) (n : Node), j ≤ d → p.length = j →
      nodeAt (R k).children l n₀ p = some n → RelativizedValid (R k) l n from
    fun p n hp hn => this p.length p n hp rfl hn
  intro j
  induction j with
  | zero =>
    intro p n _ hp hn
    obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hp
    simp only [nodeAt, Option.some.injEq] at hn
    exact hn ▸ valid_of_stays n₀ hroot
  | succ j ih =>
    intro p n hjd hp hn
    have hne : p ≠ [] := by rintro rfl; simp at hp
    obtain ⟨q, i, rfl⟩ := exists_snoc_of_ne_nil hne
    obtain ⟨m, hm, hmem⟩ := nodeAt_snoc hn
    have hqlen : q.length = j := by simp at hp; omega
    have hvm : RelativizedValid (R k) l m := ih q m (by omega) hqlen hm
    have hcalls : CallsLogged ((R k).calls l m n) l := hlog q m (by omega) hm hvm n hmem
    exact valid_of_stays n
      (hRel.stays k l₀ l m hsetup hpre (accepts_of_outcome hvm.1) hvm.2 n hmem hcalls)

/-- **Post-setup all-nodes validity bound (logged form).** Directly in `experimentAfter`, under
`RelativizedAfter` and `SimKnowledgeSoundDepAfterLoad`, the probability that the root is accepted,
`ValidTreeCallsLogged` holds up to depth `d`, and any node at depth `≤ d` fails `RelativizedValid`
is at most `min 1 (κ Q W)`. -/
theorem relativized_pcd_all_valid_afterSetup_logged_of_sim_load
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {K Node ι : Type} {setup : OracleComp Y K} {R : K → RecSystem Y Node}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ}
    (hRel : RelativizedAfter setup R)
    (hSim : SimKnowledgeSoundDepAfterLoad setup (fun k => (R k).verifier) (fun k => (R k).Good)
      wt κ)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) (d : ℕ) :
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        ∃ p : List ℕ, p.length ≤ d ∧ ∃ n : Node,
          nodeAt (R r.1.1).children l (root r.1) p = some n ∧ ¬ RelativizedValid (R r.1.1) l n)
      (experimentAfter (fun k => (R k).verifier) setup adv root) [] ≤ min 1 (κ Q W) := by
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono_of_outcome
    (E' := fun r l => BadLog (R r.1.1).verifier (R r.1.1).Good l)
    fun r l hr ⟨hacc, hlog, p, hp, n, hn, hnv⟩ => ?_).trans (hSim A adv Q W hQ root hW)
  obtain ⟨l₀, _, hsetup, _, hv, hpre⟩ := outcome_experimentAfter hr
  have hroot : Outcome ((R r.1.1).verifier.verifyM (root r.1)) l true l :=
    (hacc ▸ hv).replay (List.prefix_refl _)
  by_contra hnb
  exact hnv (all_relativizedValid_after_of_not_badLog hRel hsetup hpre hroot hnb hlog p n hp hn)

/-- **Post-setup all-nodes validity bound (oracle-consistent form).** Replaces
`ValidTreeCallsLogged` with `ValidTreeOracleConsistent` in `resolveTreeAfter`, paying `1 / M` with
zero dependence on depth `d`, branching factor, or tree size. -/
theorem relativized_pcd_all_valid_afterSetup_of_sim_load
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {K Node ι : Type} {setup : OracleComp Y K} {R : K → RecSystem Y Node}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : RelativizedAfter setup R)
    (hSim : SimKnowledgeSoundDepAfterLoad setup (fun k => (R k).verifier) (fun k => (R k).Good)
      wt κ)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) (d : ℕ) :
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        ∃ p : List ℕ, p.length ≤ d ∧ ∃ n : Node,
          nodeAt (R rl.1.1.1).children rl.2 (root rl.1.1) p = some n ∧
            ¬ RelativizedValid (R rl.1.1.1) rl.2 n)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experimentAfter (fun k => (R k).verifier) setup adv root)) [] ≤
      min 1 (κ Q W) + 1 / (M : ℝ) := by
  let E₀ := experimentAfter (fun k => (R k).verifier) setup adv root
  refine (prob_le_add_of_outcome
    (E₁ := fun rl _ => BadLog (R rl.1.1.1).verifier (R rl.1.1.1).Good rl.2)
    (E₂ := fun rl l' =>
      (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
        ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
      ¬ ValidTreeCallsLogged (R rl.1.1.1) rl.2 (root rl.1.1) d)
    fun ⟨r, l⟩ l' hout ⟨hacc, hcon, p, hp, n, hn, hnv⟩ => ?_).trans ?_
  · refine add_le_add ?_
      (prob_unlogged_after_le_inv_card E₀ R (fun r => r.1.1) (fun r => root r.1) d hM hcard)
    rw [resolveTreeAfter, prob_resolveWith_fst
      (E := fun (r : (K × A) × Bool) l => BadLog (R r.1.1).verifier (R r.1.1).Good l)]
    exact le_min (prob_le_one _ _ _) (hSim A adv Q W hQ root hW)
  · obtain ⟨hr, -⟩ := outcome_resolveWith hout
    by_cases hlog : ValidTreeCallsLogged (R r.1.1) l (root r.1) d
    · refine Or.inl ?_
      obtain ⟨l₀, _, hsetup, _, hv, hpre⟩ := outcome_experimentAfter hr
      have hroot : Outcome ((R r.1.1).verifier.verifyM (root r.1)) l true l :=
        (hacc ▸ hv).replay (List.prefix_refl _)
      by_contra hnb
      exact hnv (all_relativizedValid_after_of_not_badLog hRel hsetup hpre hroot hnb hlog p n hp hn)
    · exact Or.inr ⟨hcon, hlog⟩

private theorem not_treeFails_after_of_all_valid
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

/-- **Post-setup named, adversary-independent PCD soundness (logged form).** -/
theorem relativized_pcd_sound_afterSetup_logged_of_sim_load
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {K Node ι : Type} {setup : OracleComp Y K} {R : K → RecSystem Y Node}
    {Leaf Holds : K → Node → Prop} {Witnessed : K → Node → List Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ}
    (hRel : RelativizedAfter setup R)
    (hSim : SimKnowledgeSoundDepAfterLoad setup (fun k => (R k).verifier) (fun k => (R k).Good)
      wt κ)
    (hAcc : ∀ k, AcceptedSound (R k) (Leaf k) (Holds k) (Witnessed k))
    (TreeFails : K → (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : K) (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (Leaf k) (R k).children) l n₀ p = some n →
        RelativizedValid (R k) l n) →
      (∀ l' n, RelativizedValid (R k) l' n → Leaf k n → Holds k n) →
      (∀ l' n, RelativizedValid (R k) l' n → ¬ Leaf k n →
        Witnessed k n (pruneLeaves (Leaf k) (R k).children l' n)) →
      (∀ l' n, Leaf k n → pruneLeaves (Leaf k) (R k).children l' n = []) →
      ¬ TreeFails k (pruneLeaves (Leaf k) (R k).children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 (pruneLeaves (Leaf r.1.1) (R r.1.1).children) (root r.1) d l)
      (experimentAfter (fun k => (R k).verifier) setup adv root) [] ≤ min 1 (κ Q W) := by
  refine (prob_mono (fun r l ⟨hacc, hlog, hF⟩ => ?_) _ []).trans
    (relativized_pcd_all_valid_afterSetup_logged_of_sim_load hRel hSim adv hQ root hW d)
  refine ⟨hacc, hlog, ?_⟩
  by_contra hno
  exact not_treeFails_after_of_all_valid (hAcc r.1.1) (hNotFails r.1.1)
    (fun p n hp hn => by_contra fun hnv => hno ⟨p, hp, n, hn, hnv⟩) hF

/-- **Post-setup named, adversary-independent PCD soundness (oracle-consistent form).** Replaces
`ValidTreeCallsLogged` with `ValidTreeOracleConsistent` in `resolveTreeAfter`, paying `1 / M` with
zero dependence on depth `d`, branching factor, or tree size. -/
theorem relativized_pcd_sound_afterSetup_of_sim_load
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {K Node ι : Type} {setup : OracleComp Y K} {R : K → RecSystem Y Node}
    {Leaf Holds : K → Node → Prop} {Witnessed : K → Node → List Node → Prop}
    {wt : ι → X → ℕ} {κ : ℕ → (ι → ℕ) → ℝ} {M : ℕ}
    (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x))
    (hRel : RelativizedAfter setup R)
    (hSim : SimKnowledgeSoundDepAfterLoad setup (fun k => (R k).verifier) (fun k => (R k).Good)
      wt κ)
    (hAcc : ∀ k, AcceptedSound (R k) (Leaf k) (Holds k) (Witnessed k))
    (TreeFails : K → (Log Y → Node → List Node) → Node → ℕ → Log Y → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : K) (l : Log Y) (n₀ : Node),
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (Leaf k) (R k).children) l n₀ p = some n →
        RelativizedValid (R k) l n) →
      (∀ l' n, RelativizedValid (R k) l' n → Leaf k n → Holds k n) →
      (∀ l' n, RelativizedValid (R k) l' n → ¬ Leaf k n →
        Witnessed k n (pruneLeaves (Leaf k) (R k).children l' n)) →
      (∀ l' n, Leaf k n → pruneLeaves (Leaf k) (R k).children l' n = []) →
      ¬ TreeFails k (pruneLeaves (Leaf k) (R k).children) n₀ d l)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ∀ x, Y x, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 (pruneLeaves (Leaf rl.1.1.1) (R rl.1.1.1).children) (root rl.1.1) d
          rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experimentAfter (fun k => (R k).verifier) setup adv root)) [] ≤
      min 1 (κ Q W) + 1 / (M : ℝ) := by
  refine (prob_mono (fun rl l' ⟨hacc, hcon, hF⟩ => ?_) _ []).trans
    (relativized_pcd_all_valid_afterSetup_of_sim_load hM hcard hRel hSim adv hQ root hW d)
  refine ⟨hacc, hcon, ?_⟩
  by_contra hno
  exact not_treeFails_after_of_all_valid (hAcc rl.1.1.1) (hNotFails rl.1.1.1)
    (fun p n hp hn => by_contra fun hnv => hno ⟨p, hp, n, hn, hnv⟩) hF

/-! ## 3. Concrete Two-Key Weak Instantiation (123 Bits, No Existential Verifier) -/

/-- **Concrete gated two-key weak-verifier arbitrary-depth 123-bit post-setup relativized PCD
soundness** (oracle-consistent form, no existential `verifyM`, no `ChildKnowledgeAfter`, no depth,
branching-factor, or tree-size loss). -/
theorem twoKeyWeakM_gated_relativized_pcd_afterSetup_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) (g : ByteNode → Bool)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => (twoKeyRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        (children k) (calls k)).gate g)
    {Holds : Digest × Digest → ByteNode → Prop}
    {Witnessed : Digest × Digest → ByteNode → List ByteNode → Prop}
    (hAcc : ∀ k, AcceptedSound
      ((twoKeyRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        (children k) (calls k)).gate g)
      (IsVmNode kA kV) (Holds k) (Witnessed k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let Rk := (twoKeyRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        (children k) (calls k)).gate g
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) Rk.children) l n₀ p = some n →
        RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n → Holds k n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        Witnessed k n (pruneLeaves (IsVmNode kA kV) Rk.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) Rk.children l' n = []) →
      ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) Rk.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate g
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      (twoKeyRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        (children k) (calls k)).gate g
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 (pruneLeaves (IsVmNode kA kV) (R rl.1.1.1).children) (root rl.1.1) d
          rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  cases Option.some.inj (hsA'.symm.trans hsA)
  cases Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  intro V R NS
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hSim := twoKeyWeakM_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  have hSimDep := simKnowledgeSoundDepAfterLoad_of_simLoad_const hS
    (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) (hSim.gate g)
  have hcore := relativized_pcd_sound_afterSetup_of_sim_load (R := R)
    (Leaf := fun _ => IsVmNode kA kV) (Holds := Holds) (Witnessed := Witnessed)
    (M := 2 ^ 256) (by positivity) (fun _ => card_digest.ge)
    hRel hSimDep hAcc TreeFails d hNotFails adv hQ root hW
  change prob _ (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
    (experimentAfter (fun _ => V) _ adv root)) [] ≤ _ at hcore
  rw [experimentAfter_const] at hcore
  have h123 := twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    (children (default, default)) (calls (default, default)) Q W
  have hcardCast : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = 1 / (2 : ℝ) ^ 256 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcardCast] at hcore
  exact hcore.trans (add_le_add h123 le_rfl)

/-- **Concrete gated two-key weak-verifier arbitrary-depth 123-bit post-setup relativized PCD
soundness (logged form, no `+ 1 / 2 ^ 256`).** -/
theorem twoKeyWeakM_gated_relativized_pcd_afterSetup_logged_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) (g : ByteNode → Bool)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => (twoKeyRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        (children k) (calls k)).gate g)
    {Holds : Digest × Digest → ByteNode → Prop}
    {Witnessed : Digest × Digest → ByteNode → List ByteNode → Prop}
    (hAcc : ∀ k, AcceptedSound
      ((twoKeyRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        (children k) (calls k)).gate g)
      (IsVmNode kA kV) (Holds k) (Witnessed k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let Rk := (twoKeyRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        (children k) (calls k)).gate g
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) Rk.children) l n₀ p = some n →
        RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n → Holds k n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        Witnessed k n (pruneLeaves (IsVmNode kA kV) Rk.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) Rk.children l' n = []) →
      ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) Rk.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate g
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      (twoKeyRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        (children k) (calls k)).gate g
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 (pruneLeaves (IsVmNode kA kV) (R r.1.1).children) (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  cases Option.some.inj (hsA'.symm.trans hsA)
  cases Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  intro V R NS
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hSim := twoKeyWeakM_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  have hSimDep := simKnowledgeSoundDepAfterLoad_of_simLoad_const hS
    (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) (hSim.gate g)
  have hcore := relativized_pcd_sound_afterSetup_logged_of_sim_load (R := R)
    (Leaf := fun _ => IsVmNode kA kV) (Holds := Holds) (Witnessed := Witnessed)
    hRel hSimDep hAcc TreeFails d hNotFails adv hQ root hW
  change prob _ (experimentAfter (fun _ => V) _ adv root) [] ≤ _ at hcore
  rw [experimentAfter_const] at hcore
  exact hcore.trans (twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    (children (default, default)) (calls (default, default)) Q W)

/-- **Concrete entry-gated two-key weak-verifier 123-bit post-setup relativized PCD soundness**
(instantiated on `twoKeyEntryRecSystemWeakM` with setup-indexed `children` and `calls`). -/
theorem twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) (idxA : ℕ)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (children k) (calls k))
    {Holds : Digest × Digest → ByteNode → Prop}
    {Witnessed : Digest × Digest → ByteNode → List ByteNode → Prop}
    (hAcc : ∀ k, AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (children k) (calls k))
      (IsVmNode kA kV) (Holds k) (Witnessed k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (children k) (calls k)
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) Rk.children) l n₀ p = some n →
        RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n → Holds k n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        Witnessed k n (pruneLeaves (IsVmNode kA kV) Rk.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) Rk.children l' n = []) →
      ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) Rk.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (children k) (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 (pruneLeaves (IsVmNode kA kV) (R rl.1.1.1).children) (root rl.1.1) d
          rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  twoKeyWeakM_gated_relativized_pcd_afterSetup_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
    (aggrEntryGate kA kV idxA) children calls hRel hAcc TreeFails d hNotFails adv hQ root hW

/-- **Concrete entry-gated two-key weak-verifier 123-bit post-setup relativized PCD soundness
(logged form, no `+ 1 / 2 ^ 256`).** -/
theorem twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) (idxA : ℕ)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (children k) (calls k))
    {Holds : Digest × Digest → ByteNode → Prop}
    {Witnessed : Digest × Digest → ByteNode → List ByteNode → Prop}
    (hAcc : ∀ k, AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (children k) (calls k))
      (IsVmNode kA kV) (Holds k) (Witnessed k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (children k) (calls k)
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) Rk.children) l n₀ p = some n →
        RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n → Holds k n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        Witnessed k n (pruneLeaves (IsVmNode kA kV) Rk.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) Rk.children l' n = []) →
      ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) Rk.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (children k) (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 (pruneLeaves (IsVmNode kA kV) (R r.1.1).children) (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  twoKeyWeakM_gated_relativized_pcd_afterSetup_logged_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
    (aggrEntryGate kA kV idxA) children calls hRel hAcc TreeFails d hNotFails adv hQ root hW

/-- **Concrete entry-gated two-key weak-verifier 123-bit post-setup relativized PCD soundness**
for setup-independent `children` and `calls`, stated directly over `resolveTree` and `experiment`. -/
theorem twoKeyEntryWeakM_relativized_pcd_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun _ => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls)
    {Holds : ByteNode → Prop} {Witnessed : ByteNode → List ByteNode → Prop}
    (hAcc : AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls)
      (IsVmNode kA kV) Holds Witnessed)
    (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log ByteAns) (n₀ : ByteNode),
      let R := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → IsVmNode kA kV n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ IsVmNode kA kV n →
        Witnessed n (pruneLeaves (IsVmNode kA kV) R.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) R.children l' n = []) →
      ¬ TreeFails (pruneLeaves (IsVmNode kA kV) R.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let R := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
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
        1 / (2 : ℝ) ^ 256 :=
  twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀ idxA
    (fun _ => children) (fun _ => calls) hRel (fun _ => hAcc) (fun _ => TreeFails) d
    (fun _ => hNotFails) adv hQ root hW

/-- **Concrete entry-gated two-key weak-verifier 123-bit post-setup relativized PCD soundness
(logged form, setup-independent `children` and `calls`, no `+ 1 / 2 ^ 256`).** -/
theorem twoKeyEntryWeakM_relativized_pcd_logged_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun _ => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls)
    {Holds : ByteNode → Prop} {Witnessed : ByteNode → List ByteNode → Prop}
    (hAcc : AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls)
      (IsVmNode kA kV) Holds Witnessed)
    (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log ByteAns) (n₀ : ByteNode),
      let R := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → IsVmNode kA kV n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ IsVmNode kA kV n →
        Witnessed n (pruneLeaves (IsVmNode kA kV) R.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) R.children l' n = []) →
      ¬ TreeFails (pruneLeaves (IsVmNode kA kV) R.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let R := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged R l (root r.1) d ∧
        TreeFails (pruneLeaves (IsVmNode kA kV) R.children) (root r.1) d l)
      (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
    idxA (fun _ => children) (fun _ => calls) hRel (fun _ => hAcc) (fun _ => TreeFails) d
    (fun _ => hNotFails) adv hQ root hW

/-! ## 4. Non-Vacuity Witness and Negative Controls -/

/-- Two-slot 256-bit oracle: `false` models the setup key commitment query (omitted from child call
tables), and `true` models the child verifier's own query. -/
abbrev TwoSlotAns : Bool → Type := fun _ => Digest

/-- Setup computation querying the setup slot `false`. -/
def setupSlot : OracleComp TwoSlotAns Digest :=
  OracleComp.query false

/-- Verifier of `Option (ℕ × Digest × Digest)`: rejects `none`, and accepts `some (_, r, d)` iff
the setup slot `false` equals `r` and the child slot `true` equals `d`. -/
def setupBoundVerifier : RomVerifier TwoSlotAns (Option (ℕ × Digest × Digest)) where
  verdict G
    | none => false
    | some (_, r, d) => decide (r = G false) && decide (d = G true)
  verifyM
    | none => .pure false
    | some (_, r, d) =>
      (OracleComp.query false).bind fun r' =>
        if r = r' then
          (OracleComp.query true).bind fun d' => .pure (decide (d = d'))
        else .pure false
  queries := 2
  run_eq n G := by
    cases n with
    | none => rfl
    | some x =>
      rcases x with ⟨_, r, d⟩
      dsimp only
      rw [run_bind, run_query]
      by_cases hr : r = G false
      · simp [hr]
      · simp [hr]
  queryBound n := by
    cases n with
    | none => trivial
    | some x =>
      rcases x with ⟨_, r, _⟩
      dsimp only
      exact (queryBound_query false).bind (m := 1) fun r' => by
        split
        · exact (queryBound_query true).bind (m := 0) fun _ => trivial
        · trivial

/-- Recursive system indexed by the setup output `k : Digest`. Each inner node `some (m + 1, r, d)`
carries child `some (m, r, d)` and logs only `[⟨true, d⟩]`, omitting the setup query `false ↦ k`. -/
def setupBoundSystem (k : Digest) : RecSystem TwoSlotAns (Option (ℕ × Digest × Digest)) where
  verifier := setupBoundVerifier
  Good l
    | none => False
    | some (_, r, d) => r = k ∧ l.dlookup true = some d
  children _
    | none => []
    | some (0, _, _) => []
    | some (m + 1, r, d) => [some (m, r, d)]
  calls _
    | none, _ => []
    | some (_, _, d), _ => [⟨true, d⟩]

private theorem outcome_bind_self {X : Type} {Y : X → Type} [DecidableEq X] {α β : Type}
    {c : OracleComp Y α} {k : α → OracleComp Y β} {l : Log Y} {b : β}
    (h : Outcome (c.bind k) l b l) :
    ∃ a : α, Outcome c l a l ∧ Outcome (k a) l b l := by
  obtain ⟨a, l₁, hc, hk⟩ := outcome_bind.mp h
  obtain ⟨t, ht⟩ := hc.prefix
  have hlen := hk.prefix.length_le
  rw [← ht, List.length_append] at hlen
  have hnil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hnil
  simp only [List.append_nil] at ht
  subst ht
  exact ⟨a, hc, hk⟩

private theorem outcome_query_of_lookup {X : Type} {Y : X → Type} [DecidableEq X]
    {l : Log Y} {x : X} {y : Y x} (h : l.dlookup x = some y) :
    Outcome (OracleComp.query x) l y l :=
  (outcome_queryBind_of_lookup h _ y l).mpr ⟨rfl, rfl⟩

private theorem outcome_setupSlot_eq {k : Digest} {l₀ : Log TwoSlotAns}
    (h : Outcome setupSlot [] k l₀) : l₀ = [⟨false, k⟩] := by
  obtain ⟨y, hy, rfl⟩ := (outcome_queryBind_of_fresh rfl _ _ _).mp h
  cases hy
  rfl

/-- `setupBoundSystem` satisfies `RelativizedAfter setupSlot` even though child call tables omit
the setup query `false`. -/
theorem setupBoundSystem_relativizedAfter : RelativizedAfter setupSlot setupBoundSystem := by
  refine ⟨fun k l₀ l n hsetup hpre _ hG c hc hlog => ?_⟩
  have hl₀ : l₀ = [⟨false, k⟩] := outcome_setupSlot_eq hsetup
  have hfalse : l.dlookup false = some k :=
    dlookup_of_prefix (by simp [hl₀]) hpre
  cases n with
  | none => cases hG
  | some x =>
    rcases x with ⟨step, r, d⟩
    cases step with
    | zero => cases hc
    | succ m =>
      simp only [setupBoundSystem, List.mem_singleton] at hc
      subst hc
      obtain ⟨rfl, htrue⟩ := hG
      have htrue' : l.dlookup true = some d := hlog true d (by simp [setupBoundSystem])
      exact outcome_bind.mpr
        ⟨r, l, (outcome_queryBind_of_lookup hfalse _ _ _).mpr ⟨rfl, rfl⟩, by
          simp only [↓reduceIte]
          exact outcome_bind.mpr
            ⟨d, l, (outcome_queryBind_of_lookup htrue' _ _ _).mpr ⟨rfl, rfl⟩,
              ⟨by simp, rfl⟩⟩⟩

/-- **Separation negative control.** Without the setup prefix guard `l₀ <+: l`,
`setupBoundSystem k` fails `Relativized` because its call table omits the setup query `false`. -/
theorem not_relativized_setupBoundSystem (k d : Digest) :
    ¬ RelativizedRom.Relativized (setupBoundSystem k) := by
  intro hRel
  let l : Log TwoSlotAns := [⟨true, d⟩]
  have hAcc : Accepts (setupBoundSystem k).verifier l (some (1, k, d)) :=
    ⟨fun b => bif b then d else k,
      fun b y hby => by
        cases b
        · simp [l] at hby
        · simp only [l, List.dlookup_cons_eq, Option.some.injEq] at hby
          exact hby,
      by simp [setupBoundSystem, setupBoundVerifier]⟩
  have hG : (setupBoundSystem k).Good l (some (1, k, d)) := ⟨rfl, by simp [l]⟩
  have hlog : CallsLogged ((setupBoundSystem k).calls l (some (1, k, d)) (some (0, k, d))) l :=
    fun _ _ h => h
  have hout := hRel.stays l (some (1, k, d)) hAcc hG (some (0, k, d))
    (by simp [setupBoundSystem]) hlog
  obtain ⟨r', hr', -⟩ := outcome_bind_self hout
  obtain ⟨_, _, hlen⟩ := (outcome_queryBind_of_fresh (by simp [l]) _ _ _).mp hr'
  have := congrArg List.length hlen; simp at this

/-- **Setup-mismatch negative control.** Even when the child slot `true ↦ d` is logged, a node
carrying a setup key `k' ≠ k` disagreeing with `l₀ = [⟨false, k⟩]` fails zero-fresh-query
verification. -/
theorem setupBound_not_outcome_of_setup_mismatch {k k' : Digest} (d : Digest) (hne : k' ≠ k) :
    ¬ Outcome (setupBoundVerifier.verifyM (some (0, k', d)))
        [⟨false, k⟩, ⟨true, d⟩] true [⟨false, k⟩, ⟨true, d⟩] := by
  intro h
  obtain ⟨r', hr', hcont⟩ := outcome_bind_self h
  have hlook : ([⟨false, k⟩, ⟨true, d⟩] : Log TwoSlotAns).dlookup false = some k := by simp
  obtain ⟨rfl, -⟩ := outcome_eq_of_stays (outcome_query_of_lookup hlook) hr'
  simp only [hne, ↓reduceIte] at hcont
  cases hcont.1

/-- **Unlogged-call negative control.** Even when the setup slot `false ↦ k` is logged and matches
the node's key `k`, leaving the child slot `true` unlogged breaks zero-fresh-query verification. -/
theorem setupBound_not_outcome_of_unlogged_child (k d : Digest) :
    ¬ Outcome (setupBoundVerifier.verifyM (some (0, k, d)))
        [⟨false, k⟩] true [⟨false, k⟩] := by
  intro h
  obtain ⟨r', hr', hcont⟩ := outcome_bind_self h
  have hlook : ([⟨false, k⟩] : Log TwoSlotAns).dlookup false = some k := by simp
  obtain ⟨rfl, -⟩ := outcome_eq_of_stays (outcome_query_of_lookup hlook) hr'
  simp only [↓reduceIte] at hcont
  obtain ⟨_, hd', -⟩ := outcome_bind_self hcont
  have hmiss : ([⟨false, r'⟩] : Log TwoSlotAns).dlookup true = none := by simp
  exact (not_outcome_of_unlogged_query
    (G := fun _ => r')
    (fun b y hby => by
      cases b
      · simp only [List.dlookup_cons_eq, Option.some.injEq] at hby; exact hby
      · simp at hby)
    (by simp) hmiss) hd'

/-- **General refutation of `RelativizedAfter`.** -/
theorem not_relativizedAfter_of_false_child {X : Type} {Y : X → Type} [DecidableEq X]
    {K Node : Type} {setup : OracleComp Y K} {R : K → RecSystem Y Node}
    {k : K} {l₀ l : Log Y} {n c : Node}
    (hsetup : Outcome setup [] k l₀) (hpre : l₀ <+: l)
    (hAcc : Accepts (R k).verifier l n) (hG : (R k).Good l n) (hc : c ∈ (R k).children l n)
    (hlog : CallsLogged ((R k).calls l n c) l) (f : ∀ x, Y x)
    (hrej : (R k).verifier.verdict (l.toFun f) c = false) :
    ¬ RelativizedAfter setup R := fun hRel => by
  have hst := hRel.stays k l₀ l n hsetup hpre hAcc hG c hc hlog
  have hrun := ((R k).verifier.run_eq c (l.toFun f)).symm.trans (hst.run_toFun f)
  rw [hrej] at hrun
  cases hrun

/-- **Child-root mismatch refutes `RelativizedAfter`.** Replacing a parent's child with one
carrying a distinct digest `k' ≠ k` breaks `RelativizedAfter setupSlot`. -/
theorem not_relativizedAfter_badChildRoot (badKey : Digest → Digest)
    (hbad : ∃ k, badKey k ≠ k) :
    ¬ RelativizedAfter setupSlot fun k =>
      { setupBoundSystem k with
        children := fun _ n => match n with
          | some (m + 1, _, d) => [some (m, badKey k, d)]
          | _ => [] } := by
  obtain ⟨k, hne⟩ := hbad
  let l₀ : Log TwoSlotAns := [⟨false, k⟩]
  let l : Log TwoSlotAns := [⟨false, k⟩, ⟨true, k⟩]
  refine not_relativizedAfter_of_false_child (k := k) (l₀ := l₀) (l := l)
    (n := some (1, k, k)) (c := some (0, badKey k, k))
    ((outcome_queryBind_of_fresh rfl _ _ _).mpr ⟨k, rfl, rfl⟩)
    (by simp [l₀, l])
    ⟨fun _ => k, fun b y hby => by
      cases b <;> simp [l] at hby <;> exact hby,
      by simp [setupBoundSystem, setupBoundVerifier]⟩
    ⟨rfl, by simp [l]⟩
    (by simp)
    (fun b y hby => by
      cases b
      · simp [setupBoundSystem] at hby
      · simp only [setupBoundSystem, List.dlookup_cons_eq, Option.some.injEq] at hby
        simp [l, hby])
    (fun _ => k) ?_
  have htf : l.toFun (fun _ => k) false = k := Log.toFun_of_dlookup _ (by simp [l])
  simp [setupBoundSystem, setupBoundVerifier, htf, hne]

/-- Concrete existence of distinct 256-bit digests (`|Digest| = 2 ^ 256 > 1`) instantiating the
setup-mismatch and child-root-mismatch negative controls without vacuous digest hypotheses. -/
theorem exists_distinct_digest_setup_controls :
    ∃ k k' : Digest, k ≠ k' ∧
      ¬ Outcome (setupBoundVerifier.verifyM (some (0, k', k)))
          [⟨false, k⟩, ⟨true, k⟩] true [⟨false, k⟩, ⟨true, k⟩] ∧
      ¬ Outcome (setupBoundVerifier.verifyM (some (0, k, k)))
          [⟨false, k⟩] true [⟨false, k⟩] := by
  have hlt : 1 < Fintype.card Digest := by rw [card_digest]; norm_num
  obtain ⟨k, k', hne⟩ := Fintype.exists_pair_of_one_lt_card hlt
  exact ⟨k, k', hne,
    setupBound_not_outcome_of_setup_mismatch k hne.symm,
    setupBound_not_outcome_of_unlogged_child k k⟩

private theorem setupBound_not_badLog_after {k : Digest} {l : Log TwoSlotAns}
    (hfalse : l.dlookup false = some k) :
    ¬ BadLog setupBoundVerifier (setupBoundSystem k).Good l := by
  rintro ⟨n, hn, hng⟩
  cases n with
  | none => cases hn.1
  | some x =>
    rcases x with ⟨_, r, d⟩
    obtain ⟨r', hr', hcont⟩ := outcome_bind_self hn
    obtain ⟨rfl, -⟩ := outcome_eq_of_stays (outcome_query_of_lookup hfalse) hr'
    by_cases hrr' : r = r'
    · subst hrr'
      simp only [↓reduceIte] at hcont
      obtain ⟨d', hd', hpure⟩ := outcome_bind_self hcont
      cases htrue : l.dlookup true with
      | none =>
        obtain ⟨_, _, hlen⟩ := (outcome_queryBind_of_fresh htrue _ _ _).mp hd'
        have := congrArg List.length hlen; simp at this
      | some d'' =>
        obtain ⟨rfl, -⟩ := outcome_eq_of_stays (outcome_query_of_lookup htrue) hd'
        have hdeq : d = d' := of_decide_eq_true hpure.1.symm
        exact hng ⟨rfl, hdeq ▸ htrue⟩
    · simp only [hrr', ↓reduceIte] at hcont
      cases hcont.1

private theorem setupBound_simKnowledgeSoundDepAfterLoad :
    SimKnowledgeSoundDepAfterLoad setupSlot (fun _ => setupBoundVerifier)
      (fun k => (setupBoundSystem k).Good) (fun (_ : Empty) _ => 0) (fun _ _ => 0) := by
  intro A adv Q W _ root _
  refine (prob_eq_zero_of_outcome fun r l hr hbad => ?_).le
  obtain ⟨l₀, _, hsetup, _, _, hpre⟩ := outcome_experimentAfter hr
  have hl₀ := outcome_setupSlot_eq hsetup
  exact setupBound_not_badLog_after (dlookup_of_prefix (by simp [hl₀]) hpre) hbad

private theorem setupBound_acceptedSound (k : Digest) :
    AcceptedSound (setupBoundSystem k)
      (fun n => match n with | some (0, _, _) => True | _ => False)
      (fun n => n.isSome = true)
      (fun n cs => n.isSome = true ∧ ∀ c ∈ cs, c.isSome = true) := by
  refine ⟨fun _ n _ hG _ => ?_, fun _ n _ hG _ => ?_⟩
  · cases n with
    | none => cases hG
    | some _ => rfl
  · cases n with
    | none => cases hG
    | some x =>
      rcases x with ⟨step, r, d⟩
      cases step with
      | zero => exact ⟨rfl, fun _ hc => by cases hc⟩
      | succ m =>
        refine ⟨rfl, fun c hc => ?_⟩
        simp only [setupBoundSystem, List.mem_singleton] at hc
        subst hc
        rfl

private theorem setupBound_nodeAt_eq (k : Digest) {l : Log TwoSlotAns} :
    ∀ {p : List ℕ} {step : ℕ} {r d : Digest} {n : Option (ℕ × Digest × Digest)},
      nodeAt (setupBoundSystem k).children l (some (step, r, d)) p = some n →
        ∃ m, n = some (m, r, d)
  | [], step, _, _, _, hn => by simp only [nodeAt, Option.some.injEq] at hn; exact ⟨step, hn.symm⟩
  | _ :: _, 0, _, _, _, hn => by simp [nodeAt, setupBoundSystem] at hn
  | i :: p, step + 1, r, d, n, hn => by
    cases i with
    | zero =>
      simp only [nodeAt, setupBoundSystem, List.getElem?_cons_zero] at hn
      exact setupBound_nodeAt_eq k hn
    | succ _ => simp [nodeAt, setupBoundSystem] at hn

/-- **Honest non-vacuity witness.** Instantiates every hypothesis of
`relativized_pcd_sound_afterSetup_of_sim_load` and
`relativized_pcd_sound_afterSetup_logged_of_sim_load` on `setupBoundSystem` (whose child call
tables omit the setup query `false`) at arbitrary depth `d`. Acceptance and oracle consistency hold
with probability `1`, the oracle-consistent failure bound is `1 / 2 ^ 256 < 1`, and the logged
failure bound is `0`. -/
theorem setupBoundChain_relativizedAfter_pcd_nonvacuous (d : ℕ) :
    let Leaf : Option (ℕ × Digest × Digest) → Prop :=
      fun n => match n with | some (0, _, _) => True | _ => False
    let TreeFails : (Log TwoSlotAns → Option (ℕ × Digest × Digest) →
        List (Option (ℕ × Digest × Digest))) → Option (ℕ × Digest × Digest) → ℕ →
        Log TwoSlotAns → Prop :=
      fun ch n₀ d' l => ∃ p m, p.length ≤ d' ∧ nodeAt ch l n₀ p = some m ∧ Leaf m ∧ m.isSome ≠ true
    let adv : Digest → OracleComp TwoSlotAns Digest := fun _ => OracleComp.query true
    let root : Digest × Digest → Option (ℕ × Digest × Digest) := fun p => some (d, p.1, p.2)
    prob (fun rl l' => rl.1.2 = true ∧
        ∃ G : Bool → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (setupBoundSystem rl.1.1.1) rl.2 (root rl.1.1) d G)
      (resolveTreeAfter setupBoundSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment setupBoundVerifier (afterSetup setupSlot adv) root)) [] = 1 ∧
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : Bool → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (setupBoundSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails (pruneLeaves Leaf (setupBoundSystem rl.1.1.1).children) (root rl.1.1) d rl.2)
      (resolveTreeAfter setupBoundSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment setupBoundVerifier (afterSetup setupSlot adv) root)) [] ≤ 1 / (2 : ℝ) ^ 256 ∧
    (1 : ℝ) / (2 : ℝ) ^ 256 < 1 ∧
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (setupBoundSystem r.1.1) l (root r.1) d ∧
        TreeFails (pruneLeaves Leaf (setupBoundSystem r.1.1).children) (root r.1) d l)
      (experiment setupBoundVerifier (afterSetup setupSlot adv) root) [] ≤ 0 := by
  intro Leaf TreeFails adv root
  have hNotFails : ∀ (k : Digest) (l : Log TwoSlotAns) (n₀ : Option (ℕ × Digest × Digest)),
      (∀ p n, p.length ≤ d →
        nodeAt (pruneLeaves Leaf (setupBoundSystem k).children) l n₀ p = some n →
        RelativizedValid (setupBoundSystem k) l n) →
      (∀ l' n, RelativizedValid (setupBoundSystem k) l' n → Leaf n → n.isSome = true) →
      (∀ l' n, RelativizedValid (setupBoundSystem k) l' n → ¬ Leaf n →
        n.isSome = true ∧ ∀ c ∈ pruneLeaves Leaf (setupBoundSystem k).children l' n,
          c.isSome = true) →
      (∀ l' n, Leaf n → pruneLeaves Leaf (setupBoundSystem k).children l' n = []) →
      ¬ TreeFails (pruneLeaves Leaf (setupBoundSystem k).children) n₀ d l := by
    rintro k l n₀ hall hleaf _ _ ⟨p, m, hp, hm, hL, hne⟩
    exact hne (hleaf l m (hall p m hp hm) hL)
  have hbound := relativized_pcd_sound_afterSetup_of_sim_load
    (setup := setupSlot) (R := setupBoundSystem) (Leaf := fun _ => Leaf)
    (M := 2 ^ 256) (by positivity) (fun _ => card_digest.ge)
    setupBoundSystem_relativizedAfter setupBound_simKnowledgeSoundDepAfterLoad
    setupBound_acceptedSound (fun _ => TreeFails) d hNotFails adv (Q := 1)
    (fun _ => queryBound_query true) root (W := fun _ => 0) (fun i => Empty.elim i)
  change prob _ (resolveTreeAfter setupBoundSystem d (fun r => r.1.1) (fun r => root r.1)
    (experimentAfter (fun _ => setupBoundVerifier) setupSlot adv root)) [] ≤ _ at hbound
  rw [experimentAfter_const] at hbound
  have hlogBound := relativized_pcd_sound_afterSetup_logged_of_sim_load
    (setup := setupSlot) (R := setupBoundSystem) (Leaf := fun _ => Leaf)
    setupBoundSystem_relativizedAfter setupBound_simKnowledgeSoundDepAfterLoad
    setupBound_acceptedSound (fun _ => TreeFails) d hNotFails adv (Q := 1)
    (fun _ => queryBound_query true) root (W := fun _ => 0) (fun i => Empty.elim i)
  change prob _ (experimentAfter (fun _ => setupBoundVerifier) setupSlot adv root) [] ≤ _
    at hlogBound
  rw [experimentAfter_const] at hlogBound
  refine ⟨?_, by exact hbound.trans (le_of_eq (by norm_num)), by norm_num,
    by exact hlogBound.trans (le_of_eq (by norm_num))⟩
  refine prob_eq_one_of_outcome fun ⟨⟨⟨k, dVal⟩, b⟩, l⟩ l' hout => ?_
  obtain ⟨hr, ⟨_, hq⟩⟩ := outcome_resolveWith hout
  rw [← experimentAfter_const] at hr
  obtain ⟨l₀, l₁, hsetup, hadv, hv, -⟩ := outcome_experimentAfter hr
  dsimp only [root] at hsetup hadv hv
  obtain rfl : l₀ = [⟨false, k⟩] := outcome_setupSlot_eq hsetup
  obtain ⟨y, hy, rfl⟩ := (outcome_queryBind_of_fresh (by simp) _ _ _).mp hadv
  cases hy
  rw [List.singleton_append] at hv
  have hf : ([⟨false, k⟩, ⟨true, dVal⟩] : Log TwoSlotAns).dlookup false = some k := by simp
  have ht : ([⟨false, k⟩, ⟨true, dVal⟩] : Log TwoSlotAns).dlookup true = some dVal := by simp
  obtain ⟨r', l₂, hr', hcont⟩ := outcome_bind.mp hv
  obtain ⟨rfl, rfl⟩ := outcome_eq_of_stays (outcome_query_of_lookup hf) hr'
  simp only [↓reduceIte] at hcont
  obtain ⟨d', l₃, hd', hpure⟩ := outcome_bind.mp hcont
  obtain ⟨rfl, rfl⟩ := outcome_eq_of_stays (outcome_query_of_lookup ht) hd'
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp hpure
  refine ⟨by simp, l'.toFun fun _ => d', fun _ _ hxy => Log.toFun_of_dlookup _ hxy, ?_⟩
  intro p n _ hn _ c _ x y hxy
  obtain ⟨m, rfl⟩ := setupBound_nodeAt_eq r' hn
  cases x
  · simp [setupBoundSystem] at hxy
  · simp only [setupBoundSystem, List.dlookup_cons_eq, Option.some.injEq] at hxy
    subst hxy
    exact Log.toFun_of_dlookup _ (dlookup_of_prefix ht hq.prefix)

end Ix.Cert.Aggr.RelativizedRomSetup

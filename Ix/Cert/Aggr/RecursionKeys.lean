import Ix.Cert.Aggr.RecursionBytes
import Ix.Cert.MultiStark.PinnedVerifier
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixed

set_option autoImplicit false

/-! # Several verifying keys and keys generated with the oracle (`Ix.Cert.Aggr.RecursionKeys`)

A recursive tree mixes proofs under several verifying keys (the aggregation key at internal
nodes, the IxVM key at the leaves), and a key with fixed traces is generated with the oracle: its
commitment is the oracle's Merkle root of the traces. This file extends
`Ix.Cert.Aggr.Recursion` to both.

## Dispatching on the key

`RomVerifier.dispatch idx V` reads the key of a node off the node (`idx`, no oracle) and runs the
verifier `V i` of that key, rejecting a node with no key. Its validity is `dispatchGood`: the
validity of the key's verifier. `knowledgeSound_dispatch`: if every `V i` is knowledge-sound with
error `κ i`, the dispatching verifier is, with error `Q ↦ ∑ i, κ i (Q + N)`, `N` its query bound.
The reduction for the key `i` runs the dispatching experiment with its log and outputs the node it
verified (`prob_le_experiment_logged`): on an accepting run the dispatching verifier ran `V i`,
whose run then adds nothing to the log, so the log of the key's experiment is the log of the
dispatching one.

## Keys generated in the experiment

A key generated with the oracle is generated before the adversary runs: the experiment is
`afterSetup setup adv`, the public computation `setup` (key generation) followed by the adversary
on its result. CertiFRI's knowledge theorems for keys with fixed traces have this shape
(`keyedAdversary`), so they bound only adversaries that start with the key generation, while
`KnowledgeSound` quantifies over all adversaries. `KnowledgeSound` does not follow from them: the
straight-line extractor reads the order of the log, and a run that generates the key after the
adversary has another log.

A reduction runs the root experiment with its log. If the root adversary starts with the key
generation, so does the reduction: it runs `setup`, then runs the whole root experiment again
with its log (`rerun`). The second run of `setup` asks only queries already in the log, so it gets
the same key and the same log (`outcome_logged_self`), and the log the reduction carries is the
log of the experiment. A reduction therefore needs the knowledge bound only for adversaries that
ignore the generated key (they recompute it), at `NS` more queries, `NS` the query bound of
`setup`:

* `KnowledgeSoundAfter setup V Good κ`: `KnowledgeSound` for experiments that run `setup` first,
  against adversaries that do not read its result. It follows from the unrestricted form
  (`knowledgeSoundAfter_of_knowledgeSound`).
* `prob_le_experiment_after`: the reduction.
* `prob_root_not_good_le_after`: for a root adversary that runs `setup` first and reads its
  result, Pr[root accepted ∧ its extracted witness invalid] ≤ `κ (NS + (Q + N))`.
* `knowledgeSoundAfter_dispatch`: dispatching after a setup, with error
  `Q ↦ ∑ i, κ i (NS + (Q + N))`.

## CertiFRI's statement shape

`KeyedKnowledgeBound` is the statement shape of CertiFRI's keyed knowledge theorems: a verifier
`V'` on attempts, an attempt `att k s` built from the generated key `k` and the adversary's
statement `s`, acceptance `Acc G k s` of the statement by the executable verifier on the generated
key, against an oracle `G` agreeing with the log, and validity `Good' l k s` of the witness
extracted for it, for every adversary that reads a view of the key. `knowledgeSoundAfter_of_keyed`
turns it into `KnowledgeSoundAfter setup V Good` for a verifier `V` on nodes, given what an
accepting run of `V` gives (`hlink`): `V'` accepts the node's attempt from the same log without a
fresh query, `Acc` holds, and the extracted witness of `V'` is valid only if `Good` holds.
`knowledgeSoundAfter_pairSetup` absorbs a further public setup step run after the key's own.
-/

namespace Ix.Cert.Aggr.Recursion

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp

variable {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}

/-! ## Setup, then the adversary -/

/-- The public computation `setup`, then the adversary on its result, returning both. -/
def afterSetup {K A : Type} (setup : OracleComp Y K) (adv : K → OracleComp Y A) :
    OracleComp Y (K × A) :=
  setup.bind fun k => (adv k).bind fun a => .pure (k, a)

/-- Two setup steps run one after the other, returning both results. -/
def pairSetup {K₁ K₂ : Type} (s₁ : OracleComp Y K₁) (s₂ : OracleComp Y K₂) :
    OracleComp Y (K₁ × K₂) :=
  s₁.bind fun k₁ => s₂.bind fun k₂ => .pure (k₁, k₂)

/-- The adversary that runs `setup` again with its log, then `E₁` on its result, continuing the
log, and returns the result of `E₁` with the log. -/
def rerun {K B : Type} (setup : OracleComp Y K) (E₁ : K → OracleComp Y B) :
    OracleComp Y (B × Log Y) :=
  (logged setup []).bind fun p => logged (E₁ p.1) p.2

omit [DecidableEq X] in
theorem queryBound_bind_pure {α β : Type} {c : OracleComp Y α} {Q : ℕ} (hc : c.QueryBound Q)
    (f : α → β) : (c.bind fun a => .pure (f a)).QueryBound Q := by
  simpa using hc.bind (m := 0) fun a => queryBound_pure (f a) 0

omit [DecidableEq X] in
theorem queryBound_afterSetup {K A : Type} {setup : OracleComp Y K} {NS Q : ℕ}
    (hS : setup.QueryBound NS) {adv : K → OracleComp Y A} (hA : ∀ k, (adv k).QueryBound Q) :
    (afterSetup setup adv).QueryBound (NS + Q) :=
  hS.bind fun k => queryBound_bind_pure (hA k) _

omit [DecidableEq X] in
theorem queryBound_pairSetup {K₁ K₂ : Type} {s₁ : OracleComp Y K₁} {s₂ : OracleComp Y K₂}
    {N₁ N₂ : ℕ} (h₁ : s₁.QueryBound N₁) (h₂ : s₂.QueryBound N₂) :
    (pairSetup s₁ s₂).QueryBound (N₁ + N₂) :=
  h₁.bind fun _ => queryBound_bind_pure h₂ _

theorem queryBound_rerun {K B : Type} {setup : OracleComp Y K} {E₁ : K → OracleComp Y B}
    {NS N : ℕ} (hS : setup.QueryBound NS) (hE : ∀ k, (E₁ k).QueryBound N) :
    (rerun setup E₁).QueryBound (NS + N) :=
  (queryBound_logged hS []).bind fun p => queryBound_logged (hE p.1) p.2

omit [DecidableEq X] in
/-- The experiment after a setup is the setup followed by the experiment of the adversary on the
setup's result. -/
theorem experiment_afterSetup (V : RomVerifier Y Node) {K A : Type} (setup : OracleComp Y K)
    (adv : K → OracleComp Y A) (out : K × A → Node) :
    experiment V (afterSetup setup adv) out =
      setup.bind fun k => experiment V ((adv k).bind fun a => .pure (k, a)) out :=
  bind_assoc _ _ _

/-! ## Rerunning a run from its own log -/

/-- A run of `c` from `t` that ends with the log `s` is replayed by the logged run from `t`,
started from `s`: it adds nothing to `s` and returns the run's result with the log `s`. -/
theorem outcome_logged_self {α : Type} {c : OracleComp Y α} {t s : Log Y} {a : α}
    (h : Outcome c t a s) : Outcome (logged c t) s (a, s) s := by
  induction c generalizing t with
  | pure b =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | queryBind x k ih =>
    cases hx : t.dlookup x with
    | some y =>
      simp only [logged, hx]
      exact ih y ((outcome_queryBind_of_lookup hx k a s).mp h)
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k a s).mp h
      have hy' : (t ++ [(⟨x, y⟩ : Sigma Y)]).dlookup x = some y := by
        rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq]
      simp only [logged, hx]
      exact (outcome_queryBind_of_lookup (dlookup_of_prefix hy' hy.prefix) _ _ _).mpr (ih y hy)

/-- The verifier ran in the experiment on the node `out r.1`, so if it accepts that node against an
oracle agreeing with the final log, it accepts from the final log without a fresh query. -/
theorem stays_of_accepts {V : RomVerifier Y Node} {A : Type} {adv : OracleComp Y A}
    {out : A → Node} {r : A × Bool} {l₀ l : Log Y} (hr : Outcome (experiment V adv out) l₀ r l)
    (hacc : Accepts V l (out r.1)) : Outcome (V.verifyM (out r.1)) l true l := by
  obtain ⟨a, l₁, -, h₁⟩ := outcome_bind.mp hr
  obtain ⟨v, l₂, hv, hpure⟩ := outcome_bind.mp h₁
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨G, hG, hverdict⟩ := hacc
  have hvt : v = true := (hv.run_eq hG).symm.trans ((V.run_eq _ G).trans hverdict)
  subst hvt
  exact hv.replay (List.prefix_refl _)

variable [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

/-- If `c` can end from `l` with the log `l` and the result `a`, then `c.bind g` from `l` has the
distribution of `g a`. -/
theorem prob_bind_of_stays {α β : Type} {c : OracleComp Y α} {g : α → OracleComp Y β}
    {l : Log Y} {a : α} (h : Outcome c l a l) (E : β → Log Y → Prop) :
    prob E (c.bind g) l = prob E (g a) l := by
  rw [prob_bind]
  refine (expect_congr_of_outcome fun a' l' h' => ?_).trans (expect_const (prob E (g a) l) c l)
  obtain ⟨rfl, rfl⟩ := outcome_eq_of_stays h h'
  rfl

/-! ## Dispatching on the key -/

/-- The verifier that reads the key `idx n` off the node and runs that key's verifier, rejecting
a node with no key. -/
def RomVerifier.dispatch {ι : Type} [Fintype ι] (idx : Node → Option ι)
    (V : ι → RomVerifier Y Node) : RomVerifier Y Node where
  verdict G n := (idx n).elim false fun i => (V i).verdict G n
  verifyM n := (idx n).elim (.pure false) fun i => (V i).verifyM n
  queries := Finset.univ.sup fun i => (V i).queries
  run_eq n G := by
    cases idx n with
    | none => rfl
    | some i => exact (V i).run_eq n G
  queryBound n := by
    cases idx n with
    | none => trivial
    | some i =>
      exact ((V i).queryBound n).mono
        (Finset.le_sup (f := fun i => (V i).queries) (Finset.mem_univ i))

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
theorem RomVerifier.dispatch_verifyM {ι : Type} [Fintype ι] {idx : Node → Option ι}
    {V : ι → RomVerifier Y Node} {n : Node} {i : ι} (h : idx n = some i) :
    (RomVerifier.dispatch idx V).verifyM n = (V i).verifyM n := by
  simp [RomVerifier.dispatch, h]

/-- The validity of the dispatching verifier: the validity of the node's key. -/
def dispatchGood {ι : Type} (idx : Node → Option ι) (Good : ι → Log Y → Node → Prop)
    (l : Log Y) (n : Node) : Prop :=
  ∀ i, idx n = some i → Good i l n

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
theorem exists_of_not_dispatchGood {ι : Type} {idx : Node → Option ι}
    {Good : ι → Log Y → Node → Prop} {l : Log Y} {n : Node}
    (h : ¬ dispatchGood idx Good l n) : ∃ i, idx n = some i ∧ ¬ Good i l n := by
  simp only [dispatchGood, not_forall] at h
  obtain ⟨i, hi, hg⟩ := h
  exact ⟨i, hi, hg⟩

/-- The union bound over the keys of a finite type. -/
theorem prob_exists_key_le {ι α : Type} [Fintype ι] (E : ι → α → Log Y → Prop)
    (c : OracleComp Y α) (l : Log Y) {r : ι → ℝ} (h : ∀ i, prob (E i) c l ≤ r i) :
    prob (fun a l' => ∃ i, E i a l') c l ≤ ∑ i, r i := by
  calc prob (fun a l' => ∃ i, E i a l') c l
      ≤ prob (fun a l' => ∃ i ∈ (Finset.univ : Finset ι).toList, E i a l') c l :=
        prob_mono (fun _ _ ⟨i, hi⟩ => ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), hi⟩) _ _
    _ ≤ ((Finset.univ : Finset ι).toList.map fun i => prob (E i) c l).sum :=
        prob_exists_mem_le E c l _
    _ ≤ ((Finset.univ : Finset ι).toList.map r).sum := List.sum_le_sum fun i _ => h i
    _ = ∑ i, r i := Finset.sum_map_toList _ _

omit [∀ x, Nonempty (Y x)] in
/-- The event of a dispatching verifier is the union over the keys of the event of each key: the
node has the key, is accepted, and its witness is not valid for the key. -/
theorem prob_dispatch_le_exists {ι α : Type} [Fintype ι] {idx : Node → Option ι}
    {V : ι → RomVerifier Y Node} {Good : ι → Log Y → Node → Prop} (c : OracleComp Y α)
    (n : α → Node) :
    prob (fun r l => Accepts (RomVerifier.dispatch idx V) l (n r) ∧
        ¬ dispatchGood idx Good l (n r)) c [] ≤
      prob (fun r l => ∃ i, idx (n r) = some i ∧ Accepts (RomVerifier.dispatch idx V) l (n r) ∧
        ¬ Good i l (n r)) c [] :=
  prob_mono (fun _ _ h => by
    obtain ⟨hacc, hbad⟩ := h
    obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood hbad
    exact ⟨i, hi, hacc, hg⟩) c []

/-- **Knowledge soundness of a dispatching verifier.** If the verifier of every key `i` is
knowledge-sound with error `κ i`, the verifier that dispatches on the key is, with validity the
validity of the node's key and error `Q ↦ ∑ i, κ i (Q + N)`, `N` its query bound. -/
theorem knowledgeSound_dispatch {ι : Type} [Fintype ι] (idx : Node → Option ι)
    (V : ι → RomVerifier Y Node) (Good : ι → Log Y → Node → Prop) (κ : ι → ℕ → ℝ)
    (hK : ∀ i, KnowledgeSound (V i) (Good i) (κ i)) :
    KnowledgeSound (RomVerifier.dispatch idx V) (dispatchGood idx Good)
      fun Q => ∑ i, κ i (Q + (RomVerifier.dispatch idx V).queries) := by
  intro A adv Q hQ out
  have hL : (logged (experiment (RomVerifier.dispatch idx V) adv out) []).QueryBound
      (Q + (RomVerifier.dispatch idx V).queries) :=
    queryBound_logged (queryBound_experiment _ hQ out) []
  refine (prob_dispatch_le_exists _ fun r : A × Bool => out r.1).trans (prob_exists_key_le
    (fun i (r : A × Bool) l => idx (out r.1) = some i ∧
      Accepts (RomVerifier.dispatch idx V) l (out r.1) ∧ ¬ Good i l (out r.1)) _ _ fun i => ?_)
  have hred := prob_le_experiment_logged (V i) (experiment (RomVerifier.dispatch idx V) adv out)
    (fun r _ => out r.1) (fun l n => ¬ Good i l n)
    (fun r l => idx (out r.1) = some i ∧ Accepts (RomVerifier.dispatch idx V) l (out r.1) ∧
      ¬ Good i l (out r.1))
    fun r l hr h => by
      obtain ⟨hidx, hacc, hbad⟩ := h
      refine ⟨?_, hbad⟩
      rw [← RomVerifier.dispatch_verifyM hidx]
      exact stays_of_accepts hr hacc
  exact hred.trans (hK i _ _ _ hL fun r => out r.1.1)

/-! ## Knowledge soundness after a setup -/

/-- **Knowledge soundness after a setup**: `KnowledgeSound` for the experiments that run the
public computation `setup` first, against adversaries that do not read its result. -/
def KnowledgeSoundAfter {K : Type} (setup : OracleComp Y K) (V : RomVerifier Y Node)
    (Good : Log Y → Node → Prop) (κ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : OracleComp Y A) (Q : ℕ), adv.QueryBound Q → ∀ out : K × A → Node,
    prob (fun r l => Accepts V l (out r.1) ∧ ¬ Good l (out r.1))
      (experiment V (afterSetup setup fun _ => adv) out) [] ≤ κ Q

omit [∀ x, Nonempty (Y x)] in
/-- Knowledge soundness against every adversary gives it after any setup with at most `NS`
queries, at `NS` more queries. -/
theorem knowledgeSoundAfter_of_knowledgeSound {K : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {V : RomVerifier Y Node} {Good : Log Y → Node → Prop}
    {κ : ℕ → ℝ} (h : KnowledgeSound V Good κ) :
    KnowledgeSoundAfter setup V Good fun Q => κ (NS + Q) :=
  fun _ adv _ hQ out => h _ (afterSetup setup fun _ => adv) _
    (queryBound_afterSetup hS fun _ => hQ) out

/-- **A straight-line reduction after a setup.** Let `Ev` be an event of `setup.bind E₁` that,
on every outcome, makes the verifier accept the node `pick k (b, l)` read off the final log
without a fresh query, with `F` holding, `k` the setup's result. Then `Ev` is at most the event
that the verifier accepts and `F` holds in the experiment that runs `setup`, then the adversary
that ignores its result and runs `setup` and `E₁` again with their log (`rerun`), outputting
`pick k (b, l)`. -/
theorem prob_le_experiment_after (V : RomVerifier Y Node) {K B : Type} (setup : OracleComp Y K)
    (E₁ : K → OracleComp Y B) (pick : K → B × Log Y → Node) (F : K → B × Log Y → Log Y → Prop)
    (Ev : B → Log Y → Prop)
    (hEv : ∀ k s b l, Outcome setup [] k s → Outcome (E₁ k) s b l → Ev b l →
      Outcome (V.verifyM (pick k (b, l))) l true l ∧ F k (b, l) l) :
    prob Ev (setup.bind E₁) [] ≤
      prob (fun r l => Accepts V l (pick r.1.1 r.1.2) ∧ F r.1.1 r.1.2 l)
        (experiment V (afterSetup setup fun _ => rerun setup E₁) fun p => pick p.1 p.2) [] := by
  rw [experiment_afterSetup, prob_bind, prob_bind]
  refine expect_mono_of_outcome fun k s hk => ?_
  simp only [experiment, rerun, bind_assoc, pure_bind]
  rw [prob_bind_of_stays (outcome_logged_self hk)]
  rw [← prob_logged Ev (E₁ k) s, prob_bind]
  refine prob_le_expect_of_outcome (fun _ _ _ => prob_nonneg _ _ _) ?_
  rintro ⟨b, t⟩ l hr hE
  obtain ⟨ht, hout⟩ := outcome_logged hr
  simp only at ht hout
  subst ht
  obtain ⟨hacc, hF⟩ := hEv k s b t hk hout hE
  refine (prob_eq_one_of_outcome fun r l'' hr' => ?_).ge
  obtain ⟨v, l', hv, hpure⟩ := outcome_bind.mp hr'
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨rfl, rfl⟩ := outcome_eq_of_stays hacc hv
  exact ⟨accepts_of_outcome hacc, hF⟩

/-- **Knowledge soundness of a dispatching verifier after a setup.** If the verifier of every key
`i` is knowledge-sound after `setup` with error `κ i`, the verifier that dispatches on the key is,
with error `Q ↦ ∑ i, κ i (NS + (Q + N))`, `NS` the query bound of `setup` and `N` that of the
dispatching verifier. -/
theorem knowledgeSoundAfter_dispatch {K ι : Type} [Fintype ι] {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) (idx : Node → Option ι) (V : ι → RomVerifier Y Node)
    (Good : ι → Log Y → Node → Prop) (κ : ι → ℕ → ℝ)
    (hK : ∀ i, KnowledgeSoundAfter setup (V i) (Good i) (κ i)) :
    KnowledgeSoundAfter setup (RomVerifier.dispatch idx V) (dispatchGood idx Good)
      fun Q => ∑ i, κ i (NS + (Q + (RomVerifier.dispatch idx V).queries)) := by
  intro A adv Q hQ out
  let E₁ : K → OracleComp Y ((K × A) × Bool) := fun k =>
    experiment (RomVerifier.dispatch idx V) (adv.bind fun a => .pure (k, a)) out
  have hL : (rerun setup E₁).QueryBound (NS + (Q + (RomVerifier.dispatch idx V).queries)) :=
    queryBound_rerun hS fun k => queryBound_experiment _ (queryBound_bind_pure hQ _) out
  have hE : experiment (RomVerifier.dispatch idx V) (afterSetup setup fun _ => adv) out =
      setup.bind E₁ := experiment_afterSetup _ _ _ _
  refine (prob_dispatch_le_exists _ fun r : (K × A) × Bool => out r.1).trans
    (prob_exists_key_le (fun i (r : (K × A) × Bool) l => idx (out r.1) = some i ∧
      Accepts (RomVerifier.dispatch idx V) l (out r.1) ∧ ¬ Good i l (out r.1)) _ _ fun i => ?_)
  rw [hE]
  have hred := prob_le_experiment_after (V i) setup E₁ (fun _ bt => out bt.1.1)
    (fun _ bt l => ¬ Good i l (out bt.1.1))
    (fun r l => idx (out r.1) = some i ∧ Accepts (RomVerifier.dispatch idx V) l (out r.1) ∧
      ¬ Good i l (out r.1))
    fun k s r l _ hr h => by
      obtain ⟨hidx, hacc, hbad⟩ := h
      refine ⟨?_, hbad⟩
      rw [← RomVerifier.dispatch_verifyM hidx]
      exact stays_of_accepts hr hacc
  exact hred.trans (hK i _ _ _ hL fun p => out p.2.1.1)

/-! ## The root after a setup -/

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- An accepting root verification after a setup is replayed from the final log of the experiment
without a fresh query. -/
theorem root_stays_after {V : RomVerifier Y Node} {K A : Type} {setup : OracleComp Y K}
    {adv : K → OracleComp Y A} {root : K × A → Node} {r : (K × A) × Bool} {l : Log Y}
    (hr : Outcome (experiment V (afterSetup setup adv) root) [] r l) (hacc : r.2 = true) :
    Outcome (V.verifyM (root r.1)) l true l :=
  root_stays hr hacc

/-- **The root's knowledge error when the key is generated with the oracle.** If the verifier is
knowledge-sound after the key generation `setup` (at most `NS` queries) with error `κ`, then for
every adversary that runs after `setup`, reads its result and makes at most `Q` queries, the
probability that the verifier accepts the root while the witness extracted from the final log is
not valid is at most `κ (NS + (Q + N))`, `N` the verifier's query bound. The reduction reruns
`setup` and the root experiment with their log (`prob_le_experiment_after`). -/
theorem prob_root_not_good_le_after (V : RomVerifier Y Node) {Good : Log Y → Node → Prop}
    {K : Type} {setup : OracleComp Y K} {NS : ℕ} (hS : setup.QueryBound NS) {κ : ℕ → ℝ}
    (hKS : KnowledgeSoundAfter setup V Good κ) {A : Type} (adv : K → OracleComp Y A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : K × A → Node) :
    prob (fun r l => r.2 = true ∧ ¬ Good l (root r.1))
      (experiment V (afterSetup setup adv) root) [] ≤ κ (NS + (Q + V.queries)) := by
  let E₁ : K → OracleComp Y ((K × A) × Bool) := fun k =>
    experiment V ((adv k).bind fun a => .pure (k, a)) root
  have hE : experiment V (afterSetup setup adv) root = setup.bind E₁ :=
    experiment_afterSetup _ _ _ _
  have hL : (rerun setup E₁).QueryBound (NS + (Q + V.queries)) :=
    queryBound_rerun hS fun k => queryBound_experiment _ (queryBound_bind_pure (hQ k) _) root
  refine (prob_mono_of_outcome (E' := fun r l => Outcome (V.verifyM (root r.1)) l true l ∧
      ¬ Good l (root r.1)) fun r l hr ⟨hacc, hbad⟩ => ⟨root_stays_after hr hacc, hbad⟩).trans ?_
  rw [hE]
  exact (prob_le_experiment_after V setup E₁ (fun _ bt => root bt.1.1)
    (fun _ bt l => ¬ Good l (root bt.1.1))
    (fun r l => Outcome (V.verifyM (root r.1)) l true l ∧ ¬ Good l (root r.1))
    fun _ _ _ _ _ _ h => h).trans
    (hKS _ (rerun setup E₁) _ hL fun p => root p.2.1.1)

/-! ## CertiFRI's keyed statement shape -/

/-- **The statement shape of CertiFRI's keyed knowledge theorems.** For every adversary that reads
the view `view k` of the key `k` generated by `setup` and makes at most `Q` queries, and every
map `output` to statements: the probability, in the experiment of the verifier `V'` on the attempt
`att k (output a)`, that the statement is accepted on the generated key (`Acc G k`) against an
oracle `G` agreeing with the final log while the witness extracted for it is not valid
(`¬ Good' l k`), is at most `κ Q`. -/
def KeyedKnowledgeBound {K W Att Stmt : Type} (setup : OracleComp Y K) (view : K → W)
    (V' : RomVerifier Y Att) (att : K → Stmt → Att) (Acc : (∀ x, Y x) → K → Stmt → Prop)
    (Good' : Log Y → K → Stmt → Prop) (κ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : W → OracleComp Y A) (Q : ℕ), (∀ w, (adv w).QueryBound Q) →
    ∀ output : A → Stmt,
      prob (fun r l =>
          (∃ G : ∀ x, Y x, (∀ x y, l.dlookup x = some y → G x = y) ∧ Acc G r.1.1 (output r.1.2)) ∧
            ¬ Good' l r.1.1 (output r.1.2))
        (experiment V' (afterSetup setup fun k => adv (view k)) fun p => att p.1 (output p.2))
        [] ≤ κ Q

/-- **From CertiFRI's keyed shape to knowledge soundness after the key generation.** Let `V` be a
verifier on nodes, `stmt n` the statement of the node `n`, and `Good` a validity of nodes such that
an accepting run of `V` on `n` from a log `l` extending the log `s` of the key generation, without
a fresh query, gives: the run of `V'` on the attempt of the generated key `k` and `stmt n` from `l`
accepts without a fresh query, the statement is accepted on `k` against an oracle agreeing with
`l`, and `Good l n` holds when the witness `V'` extracts is valid. Then `V` is knowledge-sound
after `setup` with error `Q ↦ κ (NS + (Q + N))`, `N` the query bound of `V`. -/
theorem knowledgeSoundAfter_of_keyed {K W Att Stmt : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {view : K → W} {V' : RomVerifier Y Att} {att : K → Stmt → Att}
    {Acc : (∀ x, Y x) → K → Stmt → Prop} {Good' : Log Y → K → Stmt → Prop} {κ : ℕ → ℝ}
    (hK : KeyedKnowledgeBound setup view V' att Acc Good' κ) (V : RomVerifier Y Node)
    (stmt : Node → Stmt) (Good : Log Y → Node → Prop)
    (hlink : ∀ k s l n, Outcome setup [] k s → s <+: l → Outcome (V.verifyM n) l true l →
      ¬ Good l n →
      Outcome (V'.verifyM (att k (stmt n))) l true l ∧
        (∃ G : ∀ x, Y x, (∀ x y, l.dlookup x = some y → G x = y) ∧ Acc G k (stmt n)) ∧
        ¬ Good' l k (stmt n)) :
    KnowledgeSoundAfter setup V Good fun Q => κ (NS + (Q + V.queries)) := by
  intro A adv Q hQ out
  let E₁ : K → OracleComp Y ((K × A) × Bool) := fun k =>
    experiment V (adv.bind fun a => .pure (k, a)) out
  have hL : (rerun setup E₁).QueryBound (NS + (Q + V.queries)) :=
    queryBound_rerun hS fun k => queryBound_experiment V (queryBound_bind_pure hQ _) out
  rw [experiment_afterSetup]
  have hred := prob_le_experiment_after V' setup E₁ (fun k bt => att k (stmt (out bt.1.1)))
    (fun k bt l => (∃ G : ∀ x, Y x, (∀ x y, l.dlookup x = some y → G x = y) ∧
        Acc G k (stmt (out bt.1.1))) ∧ ¬ Good' l k (stmt (out bt.1.1)))
    (fun r l => Accepts V l (out r.1) ∧ ¬ Good l (out r.1))
    fun k s r l hk hr h => by
      obtain ⟨hacc, hbad⟩ := h
      exact hlink k s l (out r.1) hk hr.prefix (stays_of_accepts hr hacc) hbad
  have hdrop := prob_mono (c := experiment V' (afterSetup setup fun _ => rerun setup E₁)
      fun p => att p.1 (stmt (out p.2.1.1))) (l := [])
    (E := fun r l => Accepts V' l (att r.1.1 (stmt (out r.1.2.1.1))) ∧
      ((∃ G : ∀ x, Y x, (∀ x y, l.dlookup x = some y → G x = y) ∧
        Acc G r.1.1 (stmt (out r.1.2.1.1))) ∧ ¬ Good' l r.1.1 (stmt (out r.1.2.1.1))))
    (E' := fun r l => (∃ G : ∀ x, Y x, (∀ x y, l.dlookup x = some y → G x = y) ∧
        Acc G r.1.1 (stmt (out r.1.2.1.1))) ∧ ¬ Good' l r.1.1 (stmt (out r.1.2.1.1)))
    fun _ _ h => h.2
  exact hred.trans (hdrop.trans
    (hK _ (fun _ => rerun setup E₁) _ (fun _ => hL) fun bt => stmt (out bt.1.1)))

/-! ## A further setup step -/

omit [∀ x, Nonempty (Y x)] in
/-- **A public setup step after the key's own is part of the adversary.** Knowledge soundness
after `s₁` gives knowledge soundness after `s₁` followed by `s₂` (at most `N₂` queries), at `N₂`
more queries: the adversary of the key `s₁` runs `s₂` itself. -/
theorem knowledgeSoundAfter_pairSetup {K₁ K₂ : Type} {s₁ : OracleComp Y K₁}
    {s₂ : OracleComp Y K₂} {N₂ : ℕ} (h₂ : s₂.QueryBound N₂) {V : RomVerifier Y Node}
    {Good : Log Y → Node → Prop} {κ : ℕ → ℝ} (h : KnowledgeSoundAfter s₁ V Good κ) :
    KnowledgeSoundAfter (pairSetup s₁ s₂) V Good fun Q => κ (N₂ + Q) := by
  intro A adv Q hQ out
  have heq : experiment V (afterSetup (pairSetup s₁ s₂) fun _ => adv) out =
      (experiment V (afterSetup s₁ fun _ => afterSetup s₂ fun _ => adv)
        fun p => out ((p.1, p.2.1), p.2.2)).bind
        fun r => .pure (((r.1.1, r.1.2.1), r.1.2.2), r.2) := by
    simp only [experiment, afterSetup, pairSetup, bind_assoc, pure_bind]
  rw [heq, prob_bind_pure]
  exact h _ (afterSetup s₂ fun _ => adv) _ (queryBound_afterSetup h₂ fun _ => hQ)
    fun p => out ((p.1, p.2.1), p.2.2)

/-! ## One more check that reads no oracle

`V.gate g` is the verifier `V` with a further check `g` on the node itself. The check reads no
oracle, so it costs no query and no knowledge error (`knowledgeSoundAfter_gate`), and every event
of accepted runs has at most the probability it has without the check
(`prob_accepted_gate_le`). -/

/-- The verifier `V` with one more check `g` on the node, which reads no oracle: it accepts when
`V` does and `g` holds. Its computation is `V`'s followed by the check, with the same queries. -/
def RomVerifier.gate (V : RomVerifier Y Node) (g : Node → Bool) : RomVerifier Y Node where
  verdict G n := V.verdict G n && g n
  verifyM n := (V.verifyM n).bind fun b => .pure (b && g n)
  queries := V.queries
  run_eq n G := by rw [run_bind, V.run_eq]; rfl
  queryBound n := queryBound_bind_pure (V.queryBound n) _

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- The gated verifier accepts exactly the nodes `V` accepts that pass the check. -/
theorem accepts_gate {V : RomVerifier Y Node} {g : Node → Bool} {l : Log Y} {n : Node} :
    Accepts (V.gate g) l n ↔ Accepts V l n ∧ g n = true := by
  constructor
  · rintro ⟨G, hG, hv⟩
    have hv' : (V.verdict G n && g n) = true := hv
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hv'
    exact ⟨⟨G, hG, h₁⟩, h₂⟩
  · rintro ⟨⟨G, hG, hv⟩, hg⟩
    have hv' : (V.verdict G n && g n) = true := Bool.and_eq_true_iff.mpr ⟨hv, hg⟩
    exact ⟨G, hG, hv'⟩

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- The experiment of the gated verifier is the experiment of `V` with the check applied to its
verdict. -/
theorem experiment_gate (V : RomVerifier Y Node) (g : Node → Bool) {A : Type}
    (adv : OracleComp Y A) (out : A → Node) :
    experiment (V.gate g) adv out =
      (experiment V adv out).bind fun r => .pure (r.1, r.2 && g (out r.1)) := by
  simp only [experiment, RomVerifier.gate, bind_assoc, pure_bind]

omit [∀ x, Nonempty (Y x)] in
/-- An event of the gated verifier's experiment is the same event of `V`'s experiment, read with
the check applied to the verdict. -/
theorem prob_experiment_gate (V : RomVerifier Y Node) (g : Node → Bool) {A : Type}
    (adv : OracleComp Y A) (out : A → Node) (E : A × Bool → Log Y → Prop) (l : Log Y) :
    prob E (experiment (V.gate g) adv out) l =
      prob (fun r l' => E (r.1, r.2 && g (out r.1)) l') (experiment V adv out) l := by
  rw [experiment_gate, prob_bind_pure]

omit [∀ x, Nonempty (Y x)] in
/-- **An event of accepted runs has at most the probability it has without the check**: the runs
the gated verifier accepts are runs `V` accepts, with the same adversary output and the same
log. -/
theorem prob_accepted_gate_le (V : RomVerifier Y Node) (g : Node → Bool) {A : Type}
    (adv : OracleComp Y A) (out : A → Node) (F : A → Log Y → Prop) (l : Log Y) :
    prob (fun r l' => r.2 = true ∧ F r.1 l') (experiment (V.gate g) adv out) l ≤
      prob (fun r l' => r.2 = true ∧ F r.1 l') (experiment V adv out) l := by
  rw [prob_experiment_gate]
  exact prob_mono (fun r l' h => by
    have h₁ : (r.2 && g (out r.1)) = true := h.1
    exact ⟨(Bool.and_eq_true_iff.mp h₁).1, h.2⟩) _ _

omit [∀ x, Nonempty (Y x)] in
/-- **The check costs no knowledge error.** If `V` is knowledge-sound after `setup` with error
`κ`, so is `V` with one more check on the node, with the same validity and the same error. -/
theorem knowledgeSoundAfter_gate {K : Type} {setup : OracleComp Y K} {V : RomVerifier Y Node}
    {Good : Log Y → Node → Prop} {κ : ℕ → ℝ} (g : Node → Bool)
    (h : KnowledgeSoundAfter setup V Good κ) : KnowledgeSoundAfter setup (V.gate g) Good κ := by
  intro A adv Q hQ out
  refine le_trans ?_ (h A adv Q hQ out)
  rw [prob_experiment_gate]
  exact prob_mono (fun r l hr => by
    exact ⟨(accepts_gate.mp hr.1).1, hr.2⟩) _ _

/-! ## Byte-level nodes under keys generated from fixed traces -/

section Pinned

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.Exec.Stark

/-- A node of the recursive tree at the byte level: verifying key, claims and proof. -/
abbrev ByteNode : Type := ByteArray × ByteArray × ByteArray

/-- A statement of CertiFRI's byte-level theorems: claims, messages and proof. -/
abbrev ByteStmt : Type := ByteArray × ByteArray × ByteArray

/-- The statement CertiFRI's byte-level theorems read off a node: claims, messages (`msgsOf` of
the proof) and proof. -/
def byteStmt (msgsOf : ByteArray → ByteArray) (n : ByteNode) : ByteStmt :=
  (n.2.1, msgsOf n.2.2, n.2.2)

/-- The commitment `d` of a key whose bytes are those of `keyWith k₀ d`, a member of the family of
the template `k₀`. -/
noncomputable def familyDigest (k₀ : Key) (vk : ByteArray) : Digest :=
  @dite _ (∃ d, vk = encodeKey (keyWith k₀ d)) (Classical.propDecidable _) (fun h => h.choose)
    fun _ => default

theorem familyDigest_spec {k₀ : Key} {vk : ByteArray} (h : ∃ d, vk = encodeKey (keyWith k₀ d)) :
    vk = encodeKey (keyWith k₀ (familyDigest k₀ vk)) := by
  unfold familyDigest
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

/-- The checks on a node that read no oracle: its key is a member of the family of `k₀`, the
pinned byte-level verifier of `P` accepts it against some oracle (so it decodes, and its
statement passes the profile's statement and preamble checks), and the node passes Ix's batch
policy (`Ix.Cert.MultiStark.Pinned.batchPolicyOk`, at the row bound `MAX_BATCH_ROWS`) for the
template key. The policy reads the key only through fields `keyWith` leaves alone, so it is the
policy of the node's own key. The deployed verifier (`Pinned.verifyBatchBytesPinnedWith`) and the
aggregation circuit's child check make the same policy check, so this gate accepts no node they
refuse on policy grounds. -/
noncomputable def familyGate (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    (n : ByteNode) : Bool :=
  @decide ((∃ d, n.1 = encodeKey (keyWith k₀ d)) ∧
    (∃ G : DomainSep.KeyedInput → Digest,
      P.verifyBytesPinnedOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true) ∧
    Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = true)
    (Classical.propDecidable _)

/-- What `familyGate` checks. -/
theorem familyGate_eq_true_iff {P : Profile} {k₀ : Key} {msgsOf : ByteArray → ByteArray}
    {n : ByteNode} :
    familyGate P k₀ msgsOf n = true ↔
      (∃ d, n.1 = encodeKey (keyWith k₀ d)) ∧
      (∃ G : DomainSep.KeyedInput → Digest,
        P.verifyBytesPinnedOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true) ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = true := by
  unfold familyGate
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
    @decide_eq_true _ (Classical.propDecidable _)⟩

/-- **A node that passes the gate passes Ix's batch policy.** -/
theorem batchPolicyOk_of_familyGate {P : Profile} {k₀ : Key} {msgsOf : ByteArray → ByteArray}
    {n : ByteNode} (h : familyGate P k₀ msgsOf n = true) :
    Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = true :=
  (familyGate_eq_true_iff.mp h).2.2

/-- **Negative control.** A node that fails Ix's batch policy fails the gate, whatever the pinned
byte-level verifier says of it. -/
theorem familyGate_eq_false_of_policy {P : Profile} {k₀ : Key} {msgsOf : ByteArray → ByteArray}
    {n : ByteNode}
    (h : Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = false) :
    familyGate P k₀ msgsOf n = false := by
  cases hg : familyGate P k₀ msgsOf n with
  | false => rfl
  | true => rw [batchPolicyOk_of_familyGate hg] at h; cases h

/-- The attempt of CertiFRI's check `fixedCheckOf` for a node: its key's commitment and its
decoded proof. -/
noncomputable def familyAttempt (k₀ : Key) (n : ByteNode) : Digest × PinnedBatch :=
  (familyDigest k₀ n.1, pinnedBatchOf n.2.2)

/-- **The verifier of the key family `k₀` on byte-level nodes**: CertiFRI's computation `verifyM`
of `fixedCheckOf` (the commitment of the node's key is the oracle's root of the fixed traces, and
the pinned check accepts the proof) on the node's attempt, and the checks that read no oracle
(`familyGate`). -/
noncomputable def fixedNodeVerifier (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) N verifyM) :
    RomVerifier ByteAns ByteNode where
  verdict G n := fixedCheckOf P k₀ sys T G (familyAttempt k₀ n) && familyGate P k₀ msgsOf n
  verifyM n := (verifyM (familyAttempt k₀ n)).bind fun b => .pure (b && familyGate P k₀ msgsOf n)
  queries := N
  run_eq n G := by rw [run_bind, hv.run_eq]; rfl
  queryBound n := queryBound_bind_pure (hv.queryBound (familyAttempt k₀ n)) _

/-- **A node `fixedNodeVerifier` accepts passes Ix's batch policy**, against whatever oracle it
is accepted. -/
theorem batchPolicyOk_of_fixedNode_verdict {P : Profile} {k₀ : Key}
    {msgsOf : ByteArray → ByteArray}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) N verifyM}
    {G : DomainSep.KeyedInput → Digest} {n : ByteNode}
    (h : (fixedNodeVerifier P k₀ msgsOf hv).verdict G n = true) :
    Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = true := by
  have h' : (fixedCheckOf P k₀ sys T G (familyAttempt k₀ n) && familyGate P k₀ msgsOf n) = true := h
  exact batchPolicyOk_of_familyGate (Bool.and_eq_true_iff.mp h').2

/-- **Negative control.** `fixedNodeVerifier` rejects, against every oracle, a node that fails
Ix's batch policy. -/
theorem fixedNode_verdict_eq_false_of_policy {P : Profile} {k₀ : Key}
    {msgsOf : ByteArray → ByteArray}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) N verifyM)
    (G : DomainSep.KeyedInput → Digest) {n : ByteNode}
    (h : Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = false) :
    (fixedNodeVerifier P k₀ msgsOf hv).verdict G n = false := by
  show (fixedCheckOf P k₀ sys T G (familyAttempt k₀ n) && familyGate P k₀ msgsOf n) = false
  rw [familyGate_eq_false_of_policy h, Bool.and_false]

/-- **Swapping the oracle of an acceptance.** If the pinned byte-level verifier accepts a node
against some oracle `G'`, it accepts it against every oracle `G` under which the pinned check of
the decoded key, system and proof accepts: the other checks read no oracle. -/
theorem verifyBytesPinnedOf_of_pinnedBatchCheckOf {P : Profile}
    {G G' : DomainSep.KeyedInput → Digest} {vk claims msgs proof : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vk = some key)
    (hs : key.toPinnedSystem = some sys)
    (h' : P.verifyBytesPinnedOf G' vk claims msgs proof = true)
    (hG : P.pinnedBatchCheckOf key sys G (pinnedBatchOf proof) = true) :
    P.verifyBytesPinnedOf G vk claims msgs proof = true := by
  obtain ⟨hzk, hpin, key', sys', expected, ms, pb, hk', hs', hf, hc, hm, hb, -, -, hcl, hml,
    hadm⟩ := Profile.verifyBytesPinnedOf_accepts h'
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have hpb : pinnedBatchOf proof = pb := by simp [pinnedBatchOf, hb]
  rw [hpb] at hG
  simp only [Profile.pinnedBatchCheckOf, Bool.and_eq_true] at hG
  simp [Profile.verifyBytesPinnedOf, hzk, hpin, hk, hs, hf, hc, hm, hb, carriesStatement, hcl, hml,
    hadm, hG.1, hG.2]

/-- The root of the fixed traces `T` under every oracle agreeing with the log `s` is `k`. -/
def RootIs (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (s : Log ByteAns)
    (k : Digest) : Prop :=
  ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, s.dlookup x = some y → G x = y) →
    Cryptix.CertiFRI.Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = k

/-- After the key generation, the generated root is the root of the fixed traces under every
oracle agreeing with the log. -/
theorem rootIs_keygenRoot {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {l₀ s : Log ByteAns} {k : Digest} (h : Outcome (keygenRoot sys T) l₀ k s) : RootIs sys T s k :=
  (outcome_byteMerkleRoot h).1

/-- After a setup step followed by the key generation, the second result is the root of the fixed
traces under every oracle agreeing with the log. -/
theorem rootIs_pairSetup {K₁ : Type} {s₁ : OracleComp ByteAns K₁} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {k : K₁ × Digest} {s : Log ByteAns}
    (h : Outcome (pairSetup s₁ (keygenRoot sys T)) [] k s) : RootIs sys T s k.2 := by
  obtain ⟨k₁, l₁, -, h₂⟩ := outcome_bind.mp h
  obtain ⟨d, l₂, hd, h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, rfl⟩ := h₃
  exact rootIs_keygenRoot hd

/-- **What an accepting run of `fixedNodeVerifier` gives.** Let `k` be the root of the fixed traces
under every oracle agreeing with the log `s`, and let the verifier accept the node `n` from a log
`l` extending `s`, without a fresh query. Then the node's key is `keyWith k₀ k`, the computation
of `fixedCheckOf` accepts the attempt `(k, proof)` from `l` without a fresh query, and the pinned
byte-level verifier accepts the node's statement on the bytes of `keyWith k₀ k` against every
oracle agreeing with `l`. -/
theorem fixedNode_link (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) N verifyM)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {k : Digest} {s l : Log ByteAns} {n : ByteNode} (hk : RootIs sys T s k)
    (hsl : s <+: l) (hacc : Outcome ((fixedNodeVerifier P k₀ msgsOf hv).verifyM n) l true l) :
    familyDigest k₀ n.1 = k ∧ Outcome (verifyM (k, pinnedBatchOf n.2.2)) l true l ∧
      ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ k)) n.2.1 (msgsOf n.2.2) n.2.2 = true := by
  obtain ⟨b, l₁, hb, hpure⟩ := outcome_bind.mp hacc
  obtain ⟨hbt, hl⟩ := hpure
  subst hl
  obtain ⟨rfl, hgate⟩ := Bool.and_eq_true_iff.mp hbt.symm
  obtain ⟨⟨d, hd⟩, ⟨G', hG'⟩, -⟩ := familyGate_eq_true_iff.mp hgate
  have hvk := familyDigest_spec ⟨d, hd⟩
  have hcheck : ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      fixedCheckOf P k₀ sys T G (familyAttempt k₀ n) = true :=
    fun G hG => (hv.run_eq _ G).symm.trans (hb.run_eq hG)
  let G₀ : DomainSep.KeyedInput → Digest := Log.toFun l fun _ => default
  have hG₀ : ∀ x y, l.dlookup x = some y → G₀ x = y := fun _ _ hxy => Log.toFun_of_dlookup _ hxy
  have hfd : familyDigest k₀ n.1 = k := by
    have h := hcheck G₀ hG₀
    simp only [fixedCheckOf, familyAttempt, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.symm.trans (hk G₀ fun x y hxy => hG₀ x y (dlookup_of_prefix hxy hsl))
  refine ⟨hfd, ?_, fun G hG => ?_⟩
  · rw [← hfd]
    exact hb
  · have h := hcheck G hG
    simp only [fixedCheckOf, familyAttempt, Bool.and_eq_true] at h
    rw [← hfd, ← hvk]
    exact verifyBytesPinnedOf_of_pinnedBatchCheckOf ((congrArg decodeKey hvk).trans (hdec _))
      (hsys _) hG' h.2

/-- **Knowledge soundness of `fixedNodeVerifier` after a key generation, from CertiFRI's keyed
statement.** Let `setup` (at most `NS` queries) end, on every outcome, with a result whose
commitment `key k` is the root of the fixed traces under every oracle agreeing with the log. If
CertiFRI's computation `verifyM` of `fixedCheckOf P k₀ sys T` satisfies the keyed bound `κ` after
`setup` for the event "the pinned byte-level verifier accepts the statement on `keyWith k₀ (key k)`
while `Good' l (key k) (pinnedBatchOf proof)` fails" (the shape of
`verifyBytesPinned_knowledgeField_*_keyed_checked*`, with `setup = keygenRoot sys T` and `key`
the identity), then the node verifier is knowledge-sound after `setup`, with validity `Good'` at
the node's key commitment and decoded proof and error `Q ↦ κ (NS + (Q + N))`. -/
theorem knowledgeSoundAfter_fixedNode (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) N verifyM)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {K : Type} {setup : OracleComp ByteAns K} {NS : ℕ} (hS : setup.QueryBound NS)
    (key : K → Digest) (hroot : ∀ k s, Outcome setup [] k s → RootIs sys T s (key k))
    {Good' : Log ByteAns → Digest → PinnedBatch → Prop} {κ : ℕ → ℝ}
    (hK : KeyedKnowledgeBound setup (fun k => encodeKey (keyWith k₀ (key k)))
      (RomVerifier.ofComputes hv) (fun k (st : ByteStmt) => (key k, pinnedBatchOf st.2.2))
      (fun G k (st : ByteStmt) =>
        P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ (key k))) st.1 st.2.1 st.2.2 = true)
      (fun l k (st : ByteStmt) => Good' l (key k) (pinnedBatchOf st.2.2)) κ) :
    KnowledgeSoundAfter setup (fixedNodeVerifier P k₀ msgsOf hv)
      (fun l n => Good' l (familyDigest k₀ n.1) (pinnedBatchOf n.2.2))
      fun Q => κ (NS + (Q + N)) :=
  knowledgeSoundAfter_of_keyed hS hK _ (byteStmt msgsOf) _
    fun k s l _ hk hsl hacc hbad => by
      obtain ⟨hfd, hst, hall⟩ := fixedNode_link P k₀ msgsOf hv hdec hsys (hroot k s hk) hsl hacc
      let G₀ : DomainSep.KeyedInput → Digest := Log.toFun l fun _ => default
      have hG₀ : ∀ x y, l.dlookup x = some y → G₀ x = y :=
        fun _ _ hxy => Log.toFun_of_dlookup _ hxy
      exact ⟨hst, ⟨G₀, hG₀, hall G₀ hG₀⟩, fun hg => hbad (by
        show Good' l (familyDigest k₀ _) _
        rw [hfd]
        exact hg)⟩

end Pinned

end Ix.Cert.Aggr.Recursion

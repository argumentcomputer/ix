import Ix.Cert.Aggr.RecursionKeys

set_option autoImplicit false

/-! # Simultaneous knowledge soundness and recursive proof trees (`Ix.Cert.Aggr.RecursionSim`)

`KnowledgeSound` bounds, for one output of one adversary, the event that the verifier accepts it
while its extracted witness is invalid. Composing it over a tree charges one knowledge error per
node position (`prob_tree_not_good_le`). The random-oracle arguments behind CertiFRI's
statements bound a single event of the log instead: outside a bad event of the oracle log, every
proof whose verification the log answers entirely and accepts has a valid extracted witness. This
file states that form and composes it over trees with no factor in the number of nodes.

* `LogHasInvalidAccepted V Good l`: the log `l` answers every query of the verifier on some node,
  the verifier accepts, and the witness extracted from `l` for that node is invalid.
* `KnowledgeSoundSim V Good κ`: for every computation with at most `N` queries, the probability
  that its final log has such a node is at most `κ N`. The verifications are charged through the
  log: a node counts only when every query of its verification was made.
* `LogHasUnloggedCircuitCall R l` and `InCircuitHashesAreOracleQueriesSim R δ`: the recursion
  heuristic as one event of the log, with error `δ N`.
* `prob_tree_not_good_le_on`: for any computation, the event that its output's root verifies from
  the final log while some node of the tree extracted from that log, at any depth, has an invalid
  witness lies in the union of the two log events.
* `prob_tree_not_good_le_sim` and `prob_tree_not_good_le_sim_after`: the bound
  `κ (Q + N) + δ (Q + N)` for the experiment, and for the experiment after a key-generation setup,
  with no depth or arity parameter.
* `knowledgeSound_of_sim`: the simultaneous form implies the per-output form at `κ (Q + N)`.
-/

namespace Ix.Cert.Aggr.Recursion

open CertiFri.Oracle CertiFri.Oracle.OracleComp

variable {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}

/-- The log answers every query of the verifier on some node, the verifier accepts it, and the
witness extracted from the log for it is invalid. -/
def LogHasInvalidAccepted (V : RomVerifier Y Node) (Good : Log Y → Node → Prop) (l : Log Y) :
    Prop :=
  ∃ n, Outcome (V.verifyM n) l true l ∧ ¬ Good l n

/-- The log answers every query of the verifier on some node, the verifier accepts it, its
extracted witness is valid, and the circuit verified a child with a hash evaluation that is not the
logged answer. -/
def LogHasUnloggedCircuitCall (R : RecSystem Y Node) (l : Log Y) : Prop :=
  ∃ n, Outcome (R.verifier.verifyM n) l true l ∧ R.Good l n ∧
    ∃ c ∈ R.children l n, ¬ CallsLogged (R.calls l n c) l

/-- Running `c` and returning a function of its result does not change the probability of an
event of the final log. -/
theorem prob_log_bind_pure [∀ x, Fintype (Y x)] {α β : Type} (P : Log Y → Prop)
    (c : OracleComp Y α) (f : α → β) (l : Log Y) :
    prob (fun _ l' => P l') (c.bind fun a => .pure (f a)) l = prob (fun _ l' => P l') c l :=
  prob_bind_pure _ c f l

variable [∀ x, Fintype (Y x)]

/-- **Simultaneous knowledge soundness.** For every computation with at most `N` queries, the
probability that its final log answers and accepts the verification of some node whose extracted
witness is invalid is at most `κ N`. -/
def KnowledgeSoundSim (V : RomVerifier Y Node) (Good : Log Y → Node → Prop) (κ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (E : OracleComp Y A) (N : ℕ), E.QueryBound N →
    prob (fun _ l => LogHasInvalidAccepted V Good l) E [] ≤ κ N

/-- Simultaneous knowledge soundness for computations that start with `setup` and continue on its
result. -/
def KnowledgeSoundSimAfter {K : Type} (setup : OracleComp Y K) (V : RomVerifier Y Node)
    (Good : Log Y → Node → Prop) (κ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (E : K → OracleComp Y A) (N : ℕ), (∀ k, (E k).QueryBound N) →
    prob (fun _ l => LogHasInvalidAccepted V Good l) (afterSetup setup E) [] ≤ κ N

/-- **The recursion heuristic as one event of the log.** For every computation with at most `N`
queries, the probability that its final log accepts a node with a valid extracted witness whose
circuit verified a child with a hash evaluation that is not the logged answer is at most `δ N`. -/
def InCircuitHashesAreOracleQueriesSim (R : RecSystem Y Node) (δ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (E : OracleComp Y A) (N : ℕ), E.QueryBound N →
    prob (fun _ l => LogHasUnloggedCircuitCall R l) E [] ≤ δ N

/-- The recursion heuristic as one event of the log, for computations that start with `setup`. -/
def InCircuitHashesAreOracleQueriesSimAfter {K : Type} (setup : OracleComp Y K)
    (R : RecSystem Y Node) (δ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (E : K → OracleComp Y A) (N : ℕ), (∀ k, (E k).QueryBound N) →
    prob (fun _ l => LogHasUnloggedCircuitCall R l) (afterSetup setup E) [] ≤ δ N

/-- **The tree event lies in the two log events.** For any computation `E` and root map, the
probability that the root verifies from the final log while some node of the tree extracted from
the log, at any depth, has an invalid witness is at most the probability of an invalid accepted
node in the log plus the probability of an unlogged circuit evaluation in the log. -/
theorem prob_tree_not_good_le_on (R : RecSystem Y Node) {b : ℕ} (hC : CircuitVerifies R b)
    {B : Type} (E : OracleComp Y B) (root : B → Node) :
    prob (fun r l => Outcome (R.verifier.verifyM (root r)) l true l ∧
        ∃ (p : List ℕ) (n : Node), nodeAt R.children l (root r) p = some n ∧ ¬ R.Good l n) E [] ≤
      prob (fun _ l => LogHasInvalidAccepted R.verifier R.Good l) E [] +
        prob (fun _ l => LogHasUnloggedCircuitCall R l) E [] :=
  prob_le_add_of_outcome fun r l _ ⟨hacc, p, n, hn, hbad⟩ => by
    obtain ⟨q, -, -, h⟩ := exists_bad_of_not_good hC p (root r) n hacc hn hbad
    rcases h with ⟨m, -, hm, hg⟩ | ⟨m, -, hm, hg, hc⟩
    · exact Or.inl ⟨m, hm, hg⟩
    · exact Or.inr ⟨m, hm, hg, hc⟩

/-- **Knowledge soundness of recursive proof trees, simultaneous form.** Under simultaneous
knowledge soundness with error `κ` and the recursion heuristic with error `δ`, for every adversary
with at most `Q` queries outputting a root node, the probability that the verifier accepts the
root while some node of the tree extracted from the final log, at any depth, has an invalid
witness is at most `κ (Q + N) + δ (Q + N)`, `N` the verifier's query bound. -/
theorem prob_tree_not_good_le_sim (R : RecSystem Y Node) {b : ℕ} (hC : CircuitVerifies R b)
    {κ δ : ℕ → ℝ} (hKS : KnowledgeSoundSim R.verifier R.Good κ)
    (hH : InCircuitHashesAreOracleQueriesSim R δ) {A : Type} (adv : OracleComp Y A) {Q : ℕ}
    (hQ : adv.QueryBound Q) (root : A → Node) :
    prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (n : Node),
        nodeAt R.children l (root r.1) p = some n ∧ ¬ R.Good l n)
      (experiment R.verifier adv root) [] ≤
      κ (Q + R.verifier.queries) + δ (Q + R.verifier.queries) := by
  have hE := queryBound_experiment R.verifier hQ root
  refine (prob_mono_of_outcome fun r l hr ⟨hacc, h⟩ => ⟨root_stays hr hacc, h⟩).trans
    ((prob_tree_not_good_le_on R hC _ fun r => root r.1).trans
      (add_le_add (hKS _ _ _ hE) (hH _ _ _ hE)))

/-- The probability of an event of the final log is the same for the computation after a setup
and for the setup followed by the computation, whatever the results returned. -/
theorem prob_log_afterSetup {K B : Type} (P : Log Y → Prop) (setup : OracleComp Y K)
    (E : K → OracleComp Y B) :
    prob (fun _ l => P l) (afterSetup setup E) [] = prob (fun _ l => P l) (setup.bind E) [] := by
  unfold afterSetup
  rw [prob_bind, prob_bind]
  congr 1
  funext k l
  exact prob_log_bind_pure P (E k) (fun a => (k, a)) l

/-- **Knowledge soundness of recursive proof trees after a setup, simultaneous form.** The bound
of `prob_tree_not_good_le_sim` for the experiment whose adversary runs on the result of `setup`
(for instance, the generation of the keys from their fixed traces). -/
theorem prob_tree_not_good_le_sim_after (R : RecSystem Y Node) {b : ℕ}
    (hC : CircuitVerifies R b) {K : Type} (setup : OracleComp Y K) {κ δ : ℕ → ℝ}
    (hKS : KnowledgeSoundSimAfter setup R.verifier R.Good κ)
    (hH : InCircuitHashesAreOracleQueriesSimAfter setup R δ) {A : Type}
    (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q) (root : K × A → Node) :
    prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (n : Node),
        nodeAt R.children l (root r.1) p = some n ∧ ¬ R.Good l n)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤
      κ (Q + R.verifier.queries) + δ (Q + R.verifier.queries) := by
  let E' : K → OracleComp Y ((K × A) × Bool) := fun k =>
    experiment R.verifier ((adv k).bind fun a => .pure (k, a)) root
  have hE' : ∀ k, (E' k).QueryBound (Q + R.verifier.queries) := fun k =>
    queryBound_experiment R.verifier (queryBound_bind_pure (hQ k) _) root
  have heq : experiment R.verifier (afterSetup setup adv) root = setup.bind E' :=
    experiment_afterSetup R.verifier setup adv root
  have hK : prob (fun _ l => LogHasInvalidAccepted R.verifier R.Good l)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ (Q + R.verifier.queries) := by
    rw [heq, ← prob_log_afterSetup]
    exact hKS _ E' _ hE'
  have hD : prob (fun _ l => LogHasUnloggedCircuitCall R l)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤ δ (Q + R.verifier.queries) := by
    rw [heq, ← prob_log_afterSetup]
    exact hH _ E' _ hE'
  exact (prob_mono_of_outcome fun r l hr ⟨hacc, h⟩ => ⟨root_stays hr hacc, h⟩).trans
    ((prob_tree_not_good_le_on R hC _ fun r => root r.1).trans (add_le_add hK hD))

/-- **The simultaneous form implies the per-output form.** An output the verifier accepts against
an oracle agreeing with the final log of the experiment was verified in the experiment, so its
verification is answered by the log. -/
theorem knowledgeSound_of_sim {V : RomVerifier Y Node} {Good : Log Y → Node → Prop}
    {κ : ℕ → ℝ} (h : KnowledgeSoundSim V Good κ) :
    KnowledgeSound V Good fun Q => κ (Q + V.queries) := by
  intro A adv Q hQ out
  refine (prob_mono_of_outcome (E' := fun _ l => LogHasInvalidAccepted V Good l)
    fun r l hr ⟨hacc, hbad⟩ =>
    ⟨out r.1, stays_of_accepts hr hacc, hbad⟩).trans ?_
  exact h _ _ _ (queryBound_experiment V hQ out)

end Ix.Cert.Aggr.Recursion

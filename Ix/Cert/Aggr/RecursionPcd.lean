import Ix.Cert.Aggr.RecursionKeys

set_option autoImplicit false

/-! # The recursive-composition assumption (`Ix.Cert.Aggr.RecursionPcd`)

The root of an aggregation tree is a proof verified against the random oracle, and its knowledge
soundness is a theorem (CertiFRI's keyed bound). The root's witness is an execution of a circuit
that verifies child proofs with a concrete hash (keyed BLAKE3). No argument in the random-oracle
model reaches those children: a circuit cannot compute a random oracle, so the child proofs inside
a valid witness are Fiat–Shamir proofs for the concrete hash, which an honest prover computes
without any oracle query. Their soundness is the **recursive-composition (PCD) assumption**: the
deployed verifier, instantiated with the concrete hash, is a sound (for leaves) or knowledge-sound
(for inner nodes) non-interactive argument for proofs produced by an adversary that also holds the
random oracle used for the root. It is a heuristic, not provable in the random-oracle model, of
the same kind every deployed recursive STARK relies on. This file states it as two probability
statements over the experiment and composes them.

* `ChildSoundAfter setup R Holds κ` (soundness form): the probability that the root is accepted,
  its extracted witness is valid, and some child that witness carries has a false statement
  (`¬ Holds`) is at most `κ Q`.
* `ChildKnowledgeAfter …` (knowledge form): for every adversary there is an extractor, possibly
  depending on the adversary (non-black-box), described by the validity `Valid` of the witnesses
  it returns and the children `children` they carry; leaves with valid witnesses hold, inner nodes
  with valid witnesses are witnessed by an execution carrying those children (`Witnessed`), the
  root's valid extracted witness is a valid one; and for every level `k`, the probability that all
  nodes at depth at most `k` are valid while some node at depth `k + 1` is not is at most `κ k Q`.
* `childSound_of_forall` (satisfiable): when every child of every valid witness holds, the
  soundness form holds with `κ = 0`. `not_childSound_acceptAll` (refutable): for a verifier that
  accepts everything and a valid witness with a false child, it fails at `κ = 0`.
  `not_childSound_all_of_constant`: for the class of all adversaries it fails below error `1` as
  soon as a query-free adversary outputs a valid witness with a false child, so a meaningful class
  excludes such constant adversaries.
  `ChildSoundAfter.mono`, `ChildKnowledgeAfter.mono`: monotone in the error.
* `prob_children_not_holds_le` (depth one): Pr[root accepted ∧ some child of the root's extracted
  witness has a false statement] ≤ the root's knowledge error + `κ Q`.
* `prob_leaves_not_holds_le` (any depth `d`): Pr[root accepted ∧ some leaf at depth `1 … d` of the
  extracted tree has a false statement] ≤ the root's knowledge error + `∑ k < d, κ k Q`. One error
  per level, not per node. The extractor of level `k` runs on the adversary composed with the
  extractors of the levels above it: the usual caveat of knowledge-based recursive composition, by
  which extraction cost (and the error `κ k`) can grow with the level, applies; the theorem has
  no depth restriction of its own, and the cost of each level is in its `κ k`.
-/

namespace Ix.Cert.Aggr.Recursion

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp

variable {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type} [∀ x, Fintype (Y x)]
  [∀ x, Nonempty (Y x)]

/-- **An adversary class**: which adversaries (running after a setup with result `K`, returning
`A`, with root map `root`) an assumption speaks about. For a fixed hash function, "no adversary
outputs an accepting proof of a false statement" is false: such a proof exists by counting, and the
adversary that has it built in outputs it with probability one. A computational assumption on a
fixed hash is therefore a statement about a class of adversaries that excludes those (uniform,
efficient adversaries, closed under composition with the extractor of the root and with lazy
simulation of the random oracle); the class is a parameter, and the assumption is only as
meaningful as the class is broad. -/
abbrev AdversaryClass (Y : X → Type) (K Node : Type) : Type 1 :=
  ∀ A : Type, (K → OracleComp Y A) → (K × A → Node) → Prop

/-- The class of all adversaries. -/
def allAdversaries (K Node : Type) : AdversaryClass Y K Node := fun _ _ _ => True

/-! ## The assumption, soundness form -/

/-- **The recursive-composition assumption, soundness form.** For every adversary of the class
`Class` that runs after `setup`, reads its result and makes at most `Q` queries,
the probability that the verifier
accepts the root, the root's extracted witness is valid, and some child that witness carries has
a false statement is at most `κ Q`. A heuristic for a circuit computing a concrete hash, not a
statement provable in the random-oracle model. -/
def ChildSoundAfter {K : Type} (setup : OracleComp Y K) (R : RecSystem Y Node)
    (Class : AdversaryClass Y K Node) (Holds : Node → Prop) (κ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ), (∀ k, (adv k).QueryBound Q) →
    ∀ root : K × A → Node, Class A adv root →
      prob (fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
          ∃ c ∈ R.children l (root r.1), ¬ Holds c)
        (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ Q

omit [∀ x, Nonempty (Y x)] in
theorem ChildSoundAfter.mono {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class Class' : AdversaryClass Y K Node} {Holds : Node → Prop} {κ κ' : ℕ → ℝ}
    (h : ChildSoundAfter setup R Class Holds κ) (hle : ∀ Q, κ Q ≤ κ' Q)
    (hc : ∀ A adv root, Class' A adv root → Class A adv root) :
    ChildSoundAfter setup R Class' Holds κ' :=
  fun A adv Q hQ root hcl => (h A adv Q hQ root (hc A adv root hcl)).trans (hle Q)

/-- **Satisfiable.** If every child of every valid witness holds, the soundness form holds with
error `0`. -/
theorem childSound_of_forall {K : Type} (setup : OracleComp Y K) (R : RecSystem Y Node)
    (Class : AdversaryClass Y K Node) (Holds : Node → Prop)
    (h : ∀ l n, R.Good l n → ∀ c ∈ R.children l n, Holds c) :
    ChildSoundAfter setup R Class Holds fun _ => 0 :=
  fun _ _ _ _ _ _ => (prob_eq_zero_of_outcome fun _ _ _ ⟨_, hG, c, hc, hn⟩ =>
    hn (h _ _ hG c hc)).le

/-! ## The assumption, knowledge form -/

/-- **The recursive-composition assumption, knowledge form.** For every adversary of the class
`Class` that runs after `setup`, reads its result, makes at most `Q` queries and outputs `root`,
there is an extractor,
given by the validity `Valid` of the witnesses it returns and their children `children`, such that

* a leaf (`Leaf`) with a valid witness has a true statement (`Holds`);
* an inner node with a valid witness is witnessed by an execution carrying those children
  (`Witnessed`);
* a node that is accepted by `R.verifier` against an oracle agreeing with the log (`Accepts`)
  and whose witness extracted from the log is valid (`Good`) has a valid witness, with the
  children of the extracted one;
* for every level `k`, the probability that the root is accepted with a valid extracted witness,
  every node at depth at most `k` is valid, and some node at depth `k + 1` is not, is at most
  `κ k Q`.

A heuristic for a circuit computing a concrete hash, not a statement provable in the random-oracle
model. -/
def ChildKnowledgeAfter {K : Type} (setup : OracleComp Y K) (R : RecSystem Y Node)
    (Class : AdversaryClass Y K Node) (Leaf : Node → Prop) (Holds : Node → Prop)
    (Witnessed : Node → List Node → Prop)
    (κ : ℕ → ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ), (∀ k, (adv k).QueryBound Q) →
    ∀ root : K × A → Node, Class A adv root →
      ∃ (Valid : Log Y → Node → Prop) (children : Log Y → Node → List Node),
        (∀ l n, Valid l n → Leaf n → Holds n) ∧
        (∀ l n, Valid l n → ¬ Leaf n → Witnessed n (children l n)) ∧
        (∀ l n, Accepts R.verifier l n → R.Good l n → Valid l n ∧ children l n = R.children l n) ∧
        ∀ k : ℕ,
          prob (fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
              (∀ p : List ℕ, p.length ≤ k → ∀ m, nodeAt children l (root r.1) p = some m →
                Valid l m) ∧
              ∃ p : List ℕ, p.length = k + 1 ∧ ∃ m, nodeAt children l (root r.1) p = some m ∧
                ¬ Valid l m)
            (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ k Q

omit [∀ x, Nonempty (Y x)] in
theorem ChildKnowledgeAfter.mono {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} {κ κ' : ℕ → ℕ → ℝ}
    (h : ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ)
    (hle : ∀ k Q, κ k Q ≤ κ' k Q) : ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ' := by
  intro A adv Q hQ root hcl
  obtain ⟨V, ch, h1, h2, h3, h4⟩ := h A adv Q hQ root hcl
  exact ⟨V, ch, h1, h2, h3, fun k => (h4 k).trans (hle k Q)⟩

/-! ## Composition -/

/-- The root's knowledge error: the probability that the verifier accepts the root while its
witness extracted from the log is not valid. -/
def RootKnowledgeAfter {K : Type} (setup : OracleComp Y K) (R : RecSystem Y Node)
    (κ₀ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ), (∀ k, (adv k).QueryBound Q) →
    ∀ root : K × A → Node,
      prob (fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
        (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ₀ Q

/-- **The root's knowledge error from knowledge soundness after the setup**: if the verifier of
`R` is knowledge-sound after `setup` (at most `NS` queries) with error `κ`, the root's knowledge
error at `Q` adversary queries is `κ (NS + (Q + N))`, `N` the verifier's query bound. -/
theorem rootKnowledgeAfter_of_knowledgeSoundAfter {K : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {R : RecSystem Y Node} {κ : ℕ → ℝ}
    (h : KnowledgeSoundAfter setup R.verifier R.Good κ) :
    RootKnowledgeAfter setup R fun Q => κ (NS + (Q + R.verifier.queries)) :=
  fun _ adv _ hQ root => prob_root_not_good_le_after R.verifier hS h adv hQ root

omit [∀ x, Nonempty (Y x)] in
/-- **Depth one.** Under the root's knowledge error `κ₀` and the soundness form with error `κ`,
the probability that the root is accepted while some child of its extracted witness has a false
statement is at most `κ₀ Q + κ Q`. -/
theorem prob_children_not_holds_le {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class : AdversaryClass Y K Node} {Holds : Node → Prop} {κ₀ κ : ℕ → ℝ}
    (h₀ : RootKnowledgeAfter setup R κ₀) (hC : ChildSoundAfter setup R Class Holds κ) {A : Type}
    (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q) (root : K × A → Node)
    (hcl : Class A adv root) :
    prob (fun r l => r.2 = true ∧ ∃ c ∈ R.children l (root r.1), ¬ Holds c)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ₀ Q + κ Q := by
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      ∃ c ∈ R.children l (root r.1), ¬ Holds c) fun r l _ ⟨hacc, hc⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root) (hC A adv Q hQ root hcl))
  by_cases hG : R.Good l (root r.1)
  · exact Or.inr ⟨hacc, hG, hc⟩
  · exact Or.inl ⟨hacc, hG⟩

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- Every node on paths of length at most `k` is valid, and no level below `k` up to `d` fails:
then every node on paths of length at most `d` is valid. -/
theorem valid_of_levels {children : Log Y → Node → List Node} {Valid : Log Y → Node → Prop}
    {l : Log Y} {n₀ : Node} {d : ℕ}
    (h₀ : Valid l n₀)
    (hlev : ∀ k < d, ¬ ((∀ p : List ℕ, p.length ≤ k → ∀ m, nodeAt children l n₀ p = some m →
        Valid l m) ∧ ∃ p : List ℕ, p.length = k + 1 ∧ ∃ m, nodeAt children l n₀ p = some m ∧
          ¬ Valid l m)) :
    ∀ p : List ℕ, p.length ≤ d → ∀ m, nodeAt children l n₀ p = some m → Valid l m := by
  induction d with
  | zero =>
    intro p hp m hm
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0
    simp only [nodeAt, Option.some.injEq] at hm
    exact hm ▸ h₀
  | succ k ih =>
    have hk : ∀ p : List ℕ, p.length ≤ k → ∀ m, nodeAt children l n₀ p = some m → Valid l m :=
      ih fun j hj => hlev j (by omega)
    intro p hp m hm
    rcases Nat.lt_or_ge p.length (k + 1) with hlt | hge
    · exact hk p (by omega) m hm
    · by_contra hv
      exact hlev k (by omega) ⟨hk, p, by omega, m, hm, hv⟩

/-- **Any depth.** Under the root's knowledge error `κ₀` and the knowledge form with errors `κ k`:
for every adversary there is an extractor (`Valid`, `children`) of the kind the knowledge form
gives, such that the probability that the root is accepted while some leaf at depth `1 … d` of the
extracted tree has a false statement is at most `κ₀ Q + ∑ k < d, κ k Q`. -/
theorem prob_leaves_not_holds_le {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ}
    (h₀ : RootKnowledgeAfter setup R κ₀)
    (hK : ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) (hcl : Class A adv root) (d : ℕ) :
    ∃ (Valid : Log Y → Node → Prop) (children : Log Y → Node → List Node),
      (∀ l n, Valid l n → ¬ Leaf n → Witnessed n (children l n)) ∧
      (∀ l n, Accepts R.verifier l n → R.Good l n → children l n = R.children l n) ∧
      prob (fun r l => r.2 = true ∧ ∃ p : List ℕ, p ≠ [] ∧ p.length ≤ d ∧
          ∃ m, nodeAt children l (root r.1) p = some m ∧ Leaf m ∧ ¬ Holds m)
        (experiment R.verifier (afterSetup setup adv) root) [] ≤
        κ₀ Q + ∑ k : Fin d, κ k Q := by
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, ch, hwit, fun l n hA hG => (hgood l n hA hG).2, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, p, _, hp, m, hm, hL, hH⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root)
      (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact hH (hleaf l m (hall p hp m hm) hL)
  · exact Or.inl ⟨hacc, hG⟩

/-! ## What the knowledge form says of accepted nodes, and what it assumes

The knowledge form is one hypothesis with two parts of different kinds.

* **A deterministic part** (`AcceptedSound`): of every node the verifier accepts against an
  oracle agreeing with the log, with a valid extracted witness, the leaf statement or the
  inner-node relation holds. It follows from the leaf, inner-node and acceptance clauses alone
  (`acceptedSound_of_childKnowledge`), with no probability and no extractor, so it is a statement
  about the verifier, `Good` and `children` that is either true or false. If it is false the
  knowledge form holds at no error and every theorem that assumes it is vacuous.
* **The assumption proper** (`ChildExtractionAfter`): the same statement with the leaf and
  inner-node clauses asked only of nodes the acceptance clause does not reach, the children that
  are verified inside a circuit with a concrete hash. It makes no claim about accepted nodes, and
  it is satisfiable for every system at error `1` (`childExtraction_one`).

`childKnowledge_iff_extraction`: the knowledge form is exactly the conjunction of the two. A
theorem that assumes `ChildKnowledgeAfter` therefore assumes `ChildExtractionAfter` and has
`AcceptedSound` as a proof obligation; `childKnowledge_of_extraction` composes the two.
`childKnowledge_satisfiable_iff`: the knowledge form holds at some error if and only if
`AcceptedSound` holds. -/

/-- **The deterministic part of the knowledge form.** Every leaf the verifier accepts against an
oracle agreeing with the log, with a valid extracted witness, holds; and every such inner node is
witnessed with the children of its extracted witness. -/
structure AcceptedSound (R : RecSystem Y Node) (Leaf Holds : Node → Prop)
    (Witnessed : Node → List Node → Prop) : Prop where
  /-- An accepted leaf with a valid extracted witness has a true statement. -/
  leaf : ∀ l n, Accepts R.verifier l n → R.Good l n → Leaf n → Holds n
  /-- An accepted inner node with a valid extracted witness is witnessed with its children. -/
  inner : ∀ l n, Accepts R.verifier l n → R.Good l n → ¬ Leaf n → Witnessed n (R.children l n)

/-- **The recursive-composition assumption without its deterministic part.** As
`ChildKnowledgeAfter`, except that the leaf clause and the inner-node clause are asked only of
nodes that are *not* accepted by `R.verifier` against an oracle agreeing with the log with a valid
extracted witness. Of accepted nodes it says only that the extractor returns their extracted
witness (the acceptance clause), which the choice `Valid := Accepts ∧ Good`, `children :=
R.children` always meets. What it assumes is the level clause: a child carried by a valid witness
has, except with probability `κ k Q`, a valid witness of its own, although that child was
verified inside a circuit with a concrete hash and not against the random oracle. -/
def ChildExtractionAfter {K : Type} (setup : OracleComp Y K) (R : RecSystem Y Node)
    (Class : AdversaryClass Y K Node) (Leaf : Node → Prop) (Holds : Node → Prop)
    (Witnessed : Node → List Node → Prop)
    (κ : ℕ → ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ), (∀ k, (adv k).QueryBound Q) →
    ∀ root : K × A → Node, Class A adv root →
      ∃ (Valid : Log Y → Node → Prop) (children : Log Y → Node → List Node),
        (∀ l n, Valid l n → ¬ (Accepts R.verifier l n ∧ R.Good l n) → Leaf n → Holds n) ∧
        (∀ l n, Valid l n → ¬ (Accepts R.verifier l n ∧ R.Good l n) → ¬ Leaf n →
          Witnessed n (children l n)) ∧
        (∀ l n, Accepts R.verifier l n → R.Good l n → Valid l n ∧ children l n = R.children l n) ∧
        ∀ k : ℕ,
          prob (fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
              (∀ p : List ℕ, p.length ≤ k → ∀ m, nodeAt children l (root r.1) p = some m →
                Valid l m) ∧
              ∃ p : List ℕ, p.length = k + 1 ∧ ∃ m, nodeAt children l (root r.1) p = some m ∧
                ¬ Valid l m)
            (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ k Q

omit [∀ x, Nonempty (Y x)] in
/-- The knowledge form gives the assumption proper: it only drops clauses. -/
theorem ChildKnowledgeAfter.extraction {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} {κ : ℕ → ℕ → ℝ}
    (h : ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ) :
    ChildExtractionAfter setup R Class Leaf Holds Witnessed κ := by
  intro A adv Q hQ root hcl
  obtain ⟨V, ch, h1, h2, h3, h4⟩ := h A adv Q hQ root hcl
  exact ⟨V, ch, fun l n hV _ hL => h1 l n hV hL, fun l n hV _ hL => h2 l n hV hL, h3, h4⟩

omit [∀ x, Nonempty (Y x)] in
/-- **The knowledge form gives its deterministic part**, for a class with at least one adversary
and at no cost in probability: the acceptance clause makes an accepted node with a valid extracted
witness a valid node of the extractor, with the children of the extracted witness, and the leaf
and inner-node clauses then apply to it. -/
theorem acceptedSound_of_childKnowledge {K : Type} {setup : OracleComp Y K}
    {R : RecSystem Y Node} {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} {κ : ℕ → ℕ → ℝ}
    (h : ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ)
    (hne : ∃ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ) (root : K × A → Node),
      (∀ k, (adv k).QueryBound Q) ∧ Class A adv root) :
    AcceptedSound R Leaf Holds Witnessed := by
  obtain ⟨A, adv, Q, root, hQ, hcl⟩ := hne
  obtain ⟨V, ch, h1, h2, h3, -⟩ := h A adv Q hQ root hcl
  refine ⟨fun l n hA hG hL => h1 l n (h3 l n hA hG).1 hL, fun l n hA hG hL => ?_⟩
  rw [← (h3 l n hA hG).2]
  exact h2 l n (h3 l n hA hG).1 hL

omit [∀ x, Nonempty (Y x)] in
/-- **The assumption proper and the deterministic part give the knowledge form**, with the same
extractor and the same errors. -/
theorem childKnowledge_of_extraction {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} {κ : ℕ → ℕ → ℝ}
    (h : ChildExtractionAfter setup R Class Leaf Holds Witnessed κ)
    (hS : AcceptedSound R Leaf Holds Witnessed) :
    ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ := by
  intro A adv Q hQ root hcl
  obtain ⟨V, ch, h1, h2, h3, h4⟩ := h A adv Q hQ root hcl
  refine ⟨V, ch, fun l n hV hL => ?_, fun l n hV hL => ?_, h3, h4⟩
  · by_cases hAG : Accepts R.verifier l n ∧ R.Good l n
    · exact hS.leaf l n hAG.1 hAG.2 hL
    · exact h1 l n hV hAG hL
  · by_cases hAG : Accepts R.verifier l n ∧ R.Good l n
    · rw [(h3 l n hAG.1 hAG.2).2]
      exact hS.inner l n hAG.1 hAG.2 hL
    · exact h2 l n hV hAG hL

omit [∀ x, Nonempty (Y x)] in
/-- **The knowledge form is the assumption proper together with the deterministic part**, for a
class with at least one adversary. -/
theorem childKnowledge_iff_extraction {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} {κ : ℕ → ℕ → ℝ}
    (hne : ∃ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ) (root : K × A → Node),
      (∀ k, (adv k).QueryBound Q) ∧ Class A adv root) :
    ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ ↔
      ChildExtractionAfter setup R Class Leaf Holds Witnessed κ ∧
        AcceptedSound R Leaf Holds Witnessed :=
  ⟨fun h => ⟨h.extraction, acceptedSound_of_childKnowledge h hne⟩,
    fun h => childKnowledge_of_extraction h.1 h.2⟩

/-- **The assumption proper is satisfiable for every system.** With no premise, it holds at
error `1`: the extractor is acceptance combined with the log's validity (`Accepts ∧ R.Good`,
`R.children`), of which the restricted leaf and inner-node clauses ask nothing. It is therefore
never the reason a theorem is vacuous; what it costs is the size of the errors `κ k`. -/
theorem childExtraction_one {K : Type} (setup : OracleComp Y K) (R : RecSystem Y Node)
    (Class : AdversaryClass Y K Node) (Leaf Holds : Node → Prop)
    (Witnessed : Node → List Node → Prop) :
    ChildExtractionAfter setup R Class Leaf Holds Witnessed fun _ _ => 1 := by
  intro A adv Q hQ root hcl
  exact ⟨fun l n => Accepts R.verifier l n ∧ R.Good l n, R.children,
    fun l n hV hn _ => absurd hV hn, fun l n hV hn _ => absurd hV hn,
    fun l n hA hG => ⟨⟨hA, hG⟩, rfl⟩, fun k => prob_le_one _ _ _⟩

/-- **Satisfiable exactly when the deterministic part holds (one direction).** If every accepted
leaf with a valid extracted witness holds and every accepted inner node with a valid extracted
witness is witnessed with its children, the knowledge form holds at error `1`, for every class
and with no hypothesis on the children of a valid witness. -/
theorem childKnowledge_one_of_acceptedSound {K : Type} (setup : OracleComp Y K)
    (R : RecSystem Y Node) (Class : AdversaryClass Y K Node) {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} (hS : AcceptedSound R Leaf Holds Witnessed) :
    ChildKnowledgeAfter setup R Class Leaf Holds Witnessed fun _ _ => 1 :=
  childKnowledge_of_extraction (childExtraction_one setup R Class Leaf Holds Witnessed) hS

/-- **The knowledge form holds at some error if and only if its deterministic part holds**, for a
class with at least one adversary. A theorem that assumes the knowledge form at a free error is
non-vacuous exactly when `AcceptedSound` is true of its system. -/
theorem childKnowledge_satisfiable_iff {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop}
    (hne : ∃ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ) (root : K × A → Node),
      (∀ k, (adv k).QueryBound Q) ∧ Class A adv root) :
    (∃ κ, ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ) ↔
      AcceptedSound R Leaf Holds Witnessed :=
  ⟨fun ⟨_, h⟩ => acceptedSound_of_childKnowledge h hne,
    fun h => ⟨_, childKnowledge_one_of_acceptedSound setup R Class h⟩⟩

/-! ## A system with one more check

`R.gate g` is the system `R` whose verifier makes one more check `g` on the node, reading no
oracle. It accepts fewer nodes, so the knowledge form of the gated system follows from that of `R`
at the same errors (`ChildKnowledgeAfter.gate`): a theorem that assumes it for the gated system
assumes less. Its deterministic part ranges only over the nodes that pass the check
(`acceptedSound_gate_iff`), and the root's knowledge error is that of `R`
(`RootKnowledgeAfter.gate`). The converse of `ChildKnowledgeAfter.gate` fails in general: the
knowledge form of `R` also speaks of the accepted nodes that fail the check. -/

/-- The system `R` whose verifier makes one more check `g` on the node. -/
def RecSystem.gate (R : RecSystem Y Node) (g : Node → Bool) : RecSystem Y Node where
  verifier := R.verifier.gate g
  Good := R.Good
  children := R.children
  calls := R.calls

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- The gated system accepts exactly the nodes `R` accepts that pass the check. -/
theorem accepts_recSystem_gate {R : RecSystem Y Node} {g : Node → Bool} {l : Log Y} {n : Node} :
    Accepts (R.gate g).verifier l n ↔ Accepts R.verifier l n ∧ g n = true :=
  accepts_gate (V := R.verifier)

omit [∀ x, Nonempty (Y x)] in
/-- **The root's knowledge error is unchanged by the check.** -/
theorem RootKnowledgeAfter.gate {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {κ₀ : ℕ → ℝ} (g : Node → Bool) (h : RootKnowledgeAfter setup R κ₀) :
    RootKnowledgeAfter setup (R.gate g) κ₀ :=
  fun A adv Q hQ root =>
    (prob_accepted_gate_le R.verifier g (afterSetup setup adv) root
      (fun a l => ¬ R.Good l (root a)) []).trans (h A adv Q hQ root)

omit [∀ x, Nonempty (Y x)] in
/-- **The knowledge form of a system gives that of the system with one more check**, with the
same extractor and the same errors. A theorem that assumes the knowledge form of the gated system
therefore assumes less. -/
theorem ChildKnowledgeAfter.gate {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} {κ : ℕ → ℕ → ℝ} (g : Node → Bool)
    (h : ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ) :
    ChildKnowledgeAfter setup (R.gate g) Class Leaf Holds Witnessed κ := by
  intro A adv Q hQ root hcl
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := h A adv Q hQ root hcl
  refine ⟨Valid, ch, hleaf, hwit,
    fun l n hA hG => hgood l n (accepts_recSystem_gate.mp hA).1 hG, fun k => ?_⟩
  exact (prob_accepted_gate_le R.verifier g (afterSetup setup adv) root
    (fun a l => R.Good l (root a) ∧
      (∀ p : List ℕ, p.length ≤ k → ∀ m, nodeAt ch l (root a) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k + 1 ∧ ∃ m, nodeAt ch l (root a) p = some m ∧ ¬ Valid l m)
    []).trans (hlev k)

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- **The deterministic part of the gated system** is the deterministic part of `R` asked only of
the nodes that pass the check. -/
theorem acceptedSound_gate_iff {R : RecSystem Y Node} {g : Node → Bool}
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop} :
    AcceptedSound (R.gate g) Leaf Holds Witnessed ↔
      (∀ l n, Accepts R.verifier l n → g n = true → R.Good l n → Leaf n → Holds n) ∧
      (∀ l n, Accepts R.verifier l n → g n = true → R.Good l n → ¬ Leaf n →
        Witnessed n (R.children l n)) := by
  constructor
  · intro h
    exact ⟨fun l n hA hg hG hL => h.leaf l n (accepts_recSystem_gate.mpr ⟨hA, hg⟩) hG hL,
      fun l n hA hg hG hL => h.inner l n (accepts_recSystem_gate.mpr ⟨hA, hg⟩) hG hL⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun l n hA hG hL =>
        h₁ l n (accepts_recSystem_gate.mp hA).1 (accepts_recSystem_gate.mp hA).2 hG hL,
      fun l n hA hG hL =>
        h₂ l n (accepts_recSystem_gate.mp hA).1 (accepts_recSystem_gate.mp hA).2 hG hL⟩

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- The deterministic part of `R` gives that of the gated system. -/
theorem AcceptedSound.gate {R : RecSystem Y Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} (g : Node → Bool)
    (h : AcceptedSound R Leaf Holds Witnessed) :
    AcceptedSound (R.gate g) Leaf Holds Witnessed :=
  acceptedSound_gate_iff.mpr ⟨fun l n hA _ hG hL => h.leaf l n hA hG hL,
    fun l n hA _ hG hL => h.inner l n hA hG hL⟩

/-! ## Controls -/

/-- The recursive system whose verifier accepts everything, every witness is valid, and the one
child of every node is `false`. -/
def falseChild : RecSystem BitAns Bool where
  verifier := acceptAll Bool
  Good _ _ := True
  children _ _ := [false]
  calls _ _ _ := []

/-- **Refutable.** For a verifier that accepts everything and a valid witness whose one child has
a false statement, the soundness form fails at error `0`: the adversary that outputs a node
without a query violates it with probability one. -/
theorem not_childSound_acceptAll :
    ¬ ChildSoundAfter (.pure () : OracleComp BitAns Unit) falseChild (allAdversaries Unit Bool)
      (fun b => b = true) fun _ => 0 := by
  intro h
  have hb := h Unit (fun _ => .pure ()) 0 (fun _ => trivial) (fun _ => true) trivial
  rw [prob_eq_one_of_outcome] at hb
  · norm_num at hb
  · intro r l hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, trivial, false, by simp [falseChild], by simp⟩

/-- **The class must exclude constant adversaries.** For a fixed hash, an accepting proof of a
false statement exists by counting; the adversary that has it built in returns it without a
query. If some query-free adversary `fun _ => .pure a` makes every outcome of the experiment an
accepted root with a valid witness carrying a child with a false statement, the soundness form
for the class of all adversaries fails at every error with `κ Q < 1`. -/
theorem not_childSound_all_of_constant {K : Type} {setup : OracleComp Y K}
    {R : RecSystem Y Node} {Holds : Node → Prop} {κ : ℕ → ℝ} {A : Type} (a : A) {Q : ℕ}
    (hκ : κ Q < 1) (root : K × A → Node)
    (hev : ∀ r l, Outcome (experiment R.verifier (afterSetup setup fun _ => .pure a) root) [] r l →
      r.2 = true ∧ R.Good l (root r.1) ∧ ∃ c ∈ R.children l (root r.1), ¬ Holds c) :
    ¬ ChildSoundAfter setup R (allAdversaries K Node) Holds κ := by
  intro h
  have hb := h A (fun _ => .pure a) Q (fun _ => trivial) root trivial
  rw [prob_eq_one_of_outcome hev] at hb
  linarith

/-- The verifier that accepts `true` and rejects `false`, without querying the oracle. -/
def acceptTrue : RomVerifier BitAns Bool where
  verdict _ b := b
  verifyM b := .pure b
  queries := 0
  run_eq _ _ := rfl
  queryBound _ := trivial

/-- A nontrivial sound recursive system whose verifier accepts only `true` (rejecting `false`),
whose `Good` holds unconditionally on all nodes (including the unaccepted node `false`, mirroring
CertiFRI's `twoKeyGood` on empty proofs), and where `true` has child `[true]` and `false` has no
children. -/
def soundBoolSystem : RecSystem BitAns Bool where
  verifier := acceptTrue
  Good _ _ := True
  children _ b := bif b then [true] else []
  calls _ _ _ := []

private theorem nodeAt_soundBoolSystem {l : Log BitAns} :
    ∀ (p : List ℕ) {n₀ m : Bool}, n₀ = true →
      nodeAt soundBoolSystem.children l n₀ p = some m → m = true
  | [], _, _, rfl, hm => by simpa [nodeAt] using hm.symm
  | i :: p, _, m, rfl, hm => by
    simp only [nodeAt, soundBoolSystem, Bool.cond_true] at hm
    cases i with
    | zero => exact nodeAt_soundBoolSystem p rfl hm
    | succ _ => simp at hm

/-- **Non-vacuity control (IX-2).** The acceptance-bound `ChildKnowledgeAfter` is inhabited at error
`0` for `soundBoolSystem` even though `false` is a `Good` leaf violating `Holds` (`b = true`):
because `acceptTrue` rejects `false` (`¬ Accepts soundBoolSystem.verifier l false`), clause 3 does
not force `Valid l false`. -/
theorem soundBoolSystem_childKnowledge :
    ChildKnowledgeAfter (.pure () : OracleComp BitAns Unit) soundBoolSystem
      (allAdversaries Unit Bool) (fun _ => True) (fun b => b = true)
      (fun _ _ => True) fun _ _ => 0 := by
  intro A adv Q _ root _
  refine ⟨fun _ b => b = true, soundBoolSystem.children, fun _ _ h _ => h,
    fun _ _ _ _ => trivial, fun _ _ ⟨_, _, hacc⟩ _ => ⟨hacc, rfl⟩, fun k => ?_⟩
  refine (prob_eq_zero_of_outcome fun r l _ ⟨_, _, hall, p, _, m, hm, hv⟩ => ?_).le
  exact hv (nodeAt_soundBoolSystem p (hall [] (Nat.zero_le k) _ rfl) hm)

/-- An empty-proof recursive system whose verifier accepts everything (`acceptAll Bool`), whose
`Good` holds unconditionally, and which has a `Good` leaf (`false`) violating `Holds`. -/
def emptyProofBadLeaf : RecSystem BitAns Bool where
  verifier := acceptAll Bool
  Good _ _ := True
  children _ _ := []
  calls _ _ _ := []

/-- **Refutable (IX-2 negative control).** An empty-proof system (`verifier = acceptAll Bool`, where
`Accepts` is identically `True`) with a `Good` leaf (`false`) violating `Holds` (`fun b => b = true`)
cannot satisfy the acceptance-bound `ChildKnowledgeAfter` at any error bound `κ`. -/
theorem not_childKnowledge_acceptAll_badLeaf (κ : ℕ → ℕ → ℝ) :
    ¬ ChildKnowledgeAfter (.pure () : OracleComp BitAns Unit) emptyProofBadLeaf
      (allAdversaries Unit Bool) (fun _ => True) (fun b => b = true)
      (fun _ _ => True) κ := by
  intro h
  obtain ⟨Valid, _, hleaf, _, hgood, _⟩ :=
    h Unit (fun _ => .pure ()) 0 (fun _ => trivial) (fun _ => false) trivial
  have hAcc : Accepts emptyProofBadLeaf.verifier [] false :=
    ⟨fun _ => false, fun _ _ hl => by simp at hl, rfl⟩
  have hV : Valid [] false := (hgood [] false hAcc trivial).1
  have hH : false = true := hleaf [] false hV trivial
  cases hH

/-- **The seam is in the deterministic part (IX-2 control).** For the empty-proof system, whose
verifier accepts everything and which has a valid leaf with a false statement, the deterministic
part of the knowledge form fails. The assumption proper holds of the same system
(`childExtraction_one`), so what makes `not_childKnowledge_acceptAll_badLeaf` true is a false
statement about accepted nodes and not the recursion heuristic. -/
theorem not_acceptedSound_acceptAll_badLeaf :
    ¬ AcceptedSound emptyProofBadLeaf (fun _ => True) (fun b => b = true) (fun _ _ => True) := by
  intro h
  have hAcc : Accepts emptyProofBadLeaf.verifier [] false :=
    ⟨fun _ => false, fun _ _ hl => by simp at hl, rfl⟩
  have hH : false = true := h.leaf [] false hAcc trivial trivial
  cases hH

/-! ## Relativized-oracle recursion soundness (R24)

In the idealized relativized model (`Relativized R`), where in-circuit child checks query the same
random oracle as the outer verifier, `ChildExtractionAfter` is a **theorem** for `allAdversaries`
with the explicit straight-line log-reading extractor `Valid := Accepts ∧ Good`,
`children := R.children` (`childExtraction_relativized`), and combined with `AcceptedSound` yields
end-to-end recursion soundness with zero `ChildKnowledgeAfter` assumption:

* `prob_path_stays_not_good_le`: single-path straight-line reduction via
  `prob_le_experiment_after` (`κ₁ (NS + (Q + R.verifier.queries))`, no path-count blowup in the
  query argument);
* `childExtraction_relativized`: derives `ChildExtractionAfter` for `allAdversaries` at error
  `(B ^ (k + 1) : ℝ) * κ₁ (NS + (Q + R.verifier.queries))`;
* `prob_nodes_invalid_relativized_le` and `prob_leaves_not_holds_relativized_le`: direct
  explicit-extractor theorems over any prefix-closed finite path set `P` of size `≤ N`, with error
  `((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries))`;
* `prob_all_nodes_valid_relativized_of_logBad_le`: simultaneous-log theorem bounding **all** nodes
  at **any** depth in one shot by a single log-level invalid-acceptance bound (used by CertiFRI's
  tight simultaneous theorems);
* `Blake3InstantiationHeuristic`: the single named concrete-hash instantiation heuristic separating
  the proved relativized ROM theorems from concrete keyed BLAKE3. -/

section RelativizedPcd

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- Replaying a gated verifier from a log that replays the underlying verifier and passes `g`. -/
theorem outcome_gate_of_stays {V : RomVerifier Y Node} {g : Node → Bool} {l : Log Y} {n : Node}
    (h : Outcome (V.verifyM n) l true l) (hg : g n = true) :
    Outcome ((V.gate g).verifyM n) l true l := by
  show Outcome ((V.verifyM n).bind fun b => .pure (b && g n)) l true l
  refine outcome_bind.mpr ⟨true, l, h, ?_⟩
  simp [hg]

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- Gating a relativized system by a check `g` that is preserved on children of accepted valid
nodes yields a relativized system. -/
theorem Relativized.gate {R : RecSystem Y Node} {g : Node → Bool} (hRel : Relativized R)
    (hg : ∀ l n, Accepts R.verifier l n → g n = true → R.Good l n →
      ∀ c ∈ R.children l n, g c = true) :
    Relativized (R.gate g) where
  logged l n hAcc hG c hc :=
    hRel.logged l n (accepts_recSystem_gate.mp hAcc).1 hG c hc
  stays l n hAcc hG c hc := by
    have ⟨hAccR, hgn⟩ := accepts_recSystem_gate.mp hAcc
    exact outcome_gate_of_stays (hRel.stays l n hAccR hG c hc) (hg l n hAccR hgn hG c hc)

/-- **Single-path straight-line reduction after a setup.** For any fixed path `p`, the probability
that `nodeAt R.children l (root r.1) p` exists, replays to acceptance from the final log `l`
without a fresh query, and fails `R.Good` is at most `κ₁ (NS + (Q + R.verifier.queries))`.
The reduction runs `setup` and the root experiment once via `rerun` (`prob_le_experiment_after`),
so there is no branching-factor blowup inside `κ₁`. -/
theorem prob_path_stays_not_good_le {K : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {R : RecSystem Y Node} {κ₁ : ℕ → ℝ}
    (hKS : KnowledgeSoundAfter setup R.verifier R.Good κ₁)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) (p : List ℕ) :
    prob (fun r l => ∃ m, nodeAt R.children l (root r.1) p = some m ∧
        Outcome (R.verifier.verifyM m) l true l ∧ ¬ R.Good l m)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤
      κ₁ (NS + (Q + R.verifier.queries)) := by
  let E₁ : K → OracleComp Y ((K × A) × Bool) := fun k =>
    experiment R.verifier ((adv k).bind fun a => .pure (k, a)) root
  have hE : experiment R.verifier (afterSetup setup adv) root = setup.bind E₁ :=
    experiment_afterSetup _ _ _ _
  have hL : (rerun setup E₁).QueryBound (NS + (Q + R.verifier.queries)) :=
    queryBound_rerun hS fun k => queryBound_experiment _ (queryBound_bind_pure (hQ k) _) root
  let pick : K → ((K × A) × Bool) × Log Y → Node :=
    fun _ bl => (nodeAt R.children bl.2 (root bl.1.1) p).getD (root bl.1.1)
  rw [hE]
  have hred := prob_le_experiment_after R.verifier setup E₁ pick
    (fun k bl l => ¬ R.Good l (pick k bl))
    (fun r l => ∃ m, nodeAt R.children l (root r.1) p = some m ∧
      Outcome (R.verifier.verifyM m) l true l ∧ ¬ R.Good l m)
    (fun k _ r l _ _ ⟨m, hm, hst, hng⟩ => by
      have hp : pick k (r, l) = m := by simp [pick, hm]
      simpa [hp] using And.intro hst hng)
  exact hred.trans (hKS _ (rerun setup E₁) _ hL fun q => pick q.1 q.2)

private theorem list_map_const_sum {α : Type} (L : List α) (c : ℝ) :
    (L.map fun _ => c).sum = (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons _ t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- **Relativized child extraction (R24).** If `R` is `Relativized`, its verifier is
knowledge-sound after `setup` (`KnowledgeSoundAfter setup R.verifier R.Good κ₁`), and every node
has at most `B` children, then `ChildExtractionAfter` holds as a **theorem** for `allAdversaries`
with the explicit straight-line log-reading extractor (`Valid := Accepts ∧ Good`,
`children := R.children`) and explicit per-level error
`fun k Q => (B ^ (k + 1) : ℝ) * κ₁ (NS + (Q + R.verifier.queries))`. -/
theorem childExtraction_relativized {K : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {R : RecSystem Y Node} {κ₁ : ℕ → ℝ}
    (hKS : KnowledgeSoundAfter setup R.verifier R.Good κ₁)
    (hRel : Relativized R) {B : ℕ} (hB : ∀ l n, (R.children l n).length ≤ B)
    (Leaf Holds : Node → Prop) (Witnessed : Node → List Node → Prop) :
    ChildExtractionAfter setup R (allAdversaries K Node) Leaf Holds Witnessed
      (fun k Q => (B ^ (k + 1) : ℝ) * κ₁ (NS + (Q + R.verifier.queries))) := by
  intro A adv Q hQ root _
  refine ⟨fun l n => Accepts R.verifier l n ∧ R.Good l n, R.children,
    fun _ _ hV hn _ => absurd hV hn,
    fun _ _ hV hn _ => absurd hV hn,
    fun _ _ hA hG => ⟨⟨hA, hG⟩, rfl⟩, fun k => ?_⟩
  have hmono :
      prob (fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
          (∀ p : List ℕ, p.length ≤ k → ∀ m, nodeAt R.children l (root r.1) p = some m →
            Accepts R.verifier l m ∧ R.Good l m) ∧
          ∃ p : List ℕ, p.length = k + 1 ∧ ∃ m, nodeAt R.children l (root r.1) p = some m ∧
            ¬ (Accepts R.verifier l m ∧ R.Good l m))
        (experiment R.verifier (afterSetup setup adv) root) [] ≤
      prob (fun r l => ∃ p ∈ allPaths B (k + 1), ∃ m,
          nodeAt R.children l (root r.1) p = some m ∧
            Outcome (R.verifier.verifyM m) l true l ∧ ¬ R.Good l m)
        (experiment R.verifier (afterSetup setup adv) root) [] := by
    refine prob_mono (fun r l ⟨_, _, hall, p, hp, m, hm, hbad⟩ => ?_) _ _
    have hne : p ≠ [] := by rintro rfl; simp at hp
    obtain ⟨q, i, rfl⟩ := list_exists_snoc hne
    obtain ⟨parent, hparent, hmem⟩ := nodeAt_snoc_mem hm
    have hqlen : q.length ≤ k := by simp at hp; omega
    have ⟨hAp, hGp⟩ := hall q hqlen parent hparent
    have hStays : Outcome (R.verifier.verifyM m) l true l := hRel.stays l parent hAp hGp m hmem
    have hAm : Accepts R.verifier l m := accepts_of_outcome hStays
    have hpmem : q ++ [i] ∈ allPaths B (k + 1) :=
      mem_allPaths_iff.mpr ⟨hp, forall_lt_of_nodeAt_some hB hm⟩
    exact ⟨q ++ [i], hpmem, m, hm, hStays, fun hGm => hbad ⟨hAm, hGm⟩⟩
  refine hmono.trans ?_
  calc prob (fun r l => ∃ p ∈ allPaths B (k + 1), ∃ m,
          nodeAt R.children l (root r.1) p = some m ∧
            Outcome (R.verifier.verifyM m) l true l ∧ ¬ R.Good l m)
        (experiment R.verifier (afterSetup setup adv) root) []
      ≤ ((allPaths B (k + 1)).map fun p =>
          prob (fun r l => ∃ m, nodeAt R.children l (root r.1) p = some m ∧
              Outcome (R.verifier.verifyM m) l true l ∧ ¬ R.Good l m)
            (experiment R.verifier (afterSetup setup adv) root) []).sum :=
        prob_exists_mem_le _ _ _ _
    _ ≤ ((allPaths B (k + 1)).map fun _ => κ₁ (NS + (Q + R.verifier.queries))).sum :=
        List.sum_le_sum fun p _ => prob_path_stays_not_good_le hS hKS adv hQ root p
    _ = ((allPaths B (k + 1)).length : ℝ) * κ₁ (NS + (Q + R.verifier.queries)) :=
        list_map_const_sum _ _
    _ = (B ^ (k + 1) : ℝ) * κ₁ (NS + (Q + R.verifier.queries)) := by
        rw [length_allPaths]; norm_cast

/-- **Relativized child knowledge (R24).** Combining `childExtraction_relativized` with
`AcceptedSound` yields `ChildKnowledgeAfter` as a theorem for `allAdversaries` with explicit
log-reading extraction (`Valid := Accepts ∧ Good`, `children := R.children`). -/
theorem childKnowledge_relativized {K : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {R : RecSystem Y Node} {κ₁ : ℕ → ℝ}
    (hKS : KnowledgeSoundAfter setup R.verifier R.Good κ₁)
    (hRel : Relativized R) {B : ℕ} (hB : ∀ l n, (R.children l n).length ≤ B)
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    (hSound : AcceptedSound R Leaf Holds Witnessed) :
    ChildKnowledgeAfter setup R (allAdversaries K Node) Leaf Holds Witnessed
      (fun k Q => (B ^ (k + 1) : ℝ) * κ₁ (NS + (Q + R.verifier.queries))) :=
  childKnowledge_of_extraction
    (childExtraction_relativized hS hKS hRel hB Leaf Holds Witnessed) hSound

omit [∀ x, Fintype (Y x)] in
/-- **Shortest-failing-prefix extraction in a relativized system.** If the root replays to
acceptance from `l` and some node at path `p` below the root fails `Accepts ∧ Good`, then some
prefix `p'` of `p` reaches a node `m'` that replays to acceptance from `l` without a fresh query
while failing `R.Good`. -/
theorem exists_prefix_stays_not_good_of_relativized {R : RecSystem Y Node}
    (hRel : Relativized R) {l : Log Y} {n₀ : Node}
    (hRoot : Outcome (R.verifier.verifyM n₀) l true l) :
    ∀ (p : List ℕ) (m : Node), nodeAt R.children l n₀ p = some m →
      ¬ (Accepts R.verifier l m ∧ R.Good l m) →
      ∃ (p' : List ℕ) (m' : Node), p' <+: p ∧ nodeAt R.children l n₀ p' = some m' ∧
        Outcome (R.verifier.verifyM m') l true l ∧ ¬ R.Good l m' := by
  intro p
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    intro m hm hbad
    by_cases hp : p = []
    · subst hp
      simp only [nodeAt, Option.some.injEq] at hm
      subst hm
      have hAcc : Accepts R.verifier l n₀ := accepts_of_outcome hRoot
      exact ⟨[], n₀, List.prefix_refl _, rfl, hRoot, fun hG => hbad ⟨hAcc, hG⟩⟩
    · obtain ⟨q, i, rfl⟩ := list_exists_snoc hp
      obtain ⟨parent, hparent, hmem⟩ := nodeAt_snoc_mem hm
      by_cases hpValid : Accepts R.verifier l parent ∧ R.Good l parent
      · have hStays : Outcome (R.verifier.verifyM m) l true l :=
          hRel.stays l parent hpValid.1 hpValid.2 m hmem
        have hAcc : Accepts R.verifier l m := accepts_of_outcome hStays
        exact ⟨q ++ [i], m, List.prefix_refl _, hm, hStays, fun hG => hbad ⟨hAcc, hG⟩⟩
      · have hqlt : q.length < k := by simp at hlen; omega
        obtain ⟨p', m', hpre, hm', hst', hng'⟩ :=
          ih q.length hqlt q rfl parent hparent hpValid
        exact ⟨p', m', hpre.trans (List.prefix_append q [i]), hm', hst', hng'⟩

/-- **Direct explicit-extractor relativized node-validity bound (`(N + 1) * κ₁`).**
For any prefix-closed finite list `P` of at most `N` non-root paths, the probability that the root
is accepted while ANY node along `[] :: P` fails `Accepts ∧ Good` (the explicit log-reading
extractor `R.children`, with NO existential quantifier over extractors) is at most
`((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries))`. -/
theorem prob_nodes_invalid_relativized_le {K : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {R : RecSystem Y Node} {κ₁ : ℕ → ℝ}
    (hKS : KnowledgeSoundAfter setup R.verifier R.Good κ₁)
    (hRel : Relativized R)
    {P : List (List ℕ)} {N : ℕ}
    (hPpre : ∀ p' p, p' <+: p → p ∈ P → p' = [] ∨ p' ∈ P)
    (hPlen : P.length ≤ N)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) :
    prob (fun r l => r.2 = true ∧ ∃ p ∈ [] :: P, ∃ m,
        nodeAt R.children l (root r.1) p = some m ∧ ¬ (Accepts R.verifier l m ∧ R.Good l m))
      (experiment R.verifier (afterSetup setup adv) root) [] ≤
      ((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries)) := by
  have hκ0 : 0 ≤ κ₁ (NS + (Q + R.verifier.queries)) :=
    (prob_nonneg _ _ _).trans (prob_path_stays_not_good_le hS hKS adv hQ root [])
  have hmono :
      prob (fun r l => r.2 = true ∧ ∃ p ∈ [] :: P, ∃ m,
          nodeAt R.children l (root r.1) p = some m ∧ ¬ (Accepts R.verifier l m ∧ R.Good l m))
        (experiment R.verifier (afterSetup setup adv) root) [] ≤
      prob (fun r l => ∃ p ∈ [] :: P, ∃ m,
          nodeAt R.children l (root r.1) p = some m ∧
            Outcome (R.verifier.verifyM m) l true l ∧ ¬ R.Good l m)
        (experiment R.verifier (afterSetup setup adv) root) [] := by
    refine prob_mono_of_outcome fun r l hr ⟨hacc, p, hp, m, hm, hbad⟩ => ?_
    obtain ⟨p', m', hpre, hm', hst', hng'⟩ :=
      exists_prefix_stays_not_good_of_relativized hRel (root_stays_after hr hacc) p m hm hbad
    have hp' : p' ∈ [] :: P := by
      rcases List.mem_cons.mp hp with rfl | hpP
      · cases List.prefix_nil.mp hpre
        exact List.mem_cons_self
      · rcases hPpre p' p hpre hpP with rfl | hp'P
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hp'P
    exact ⟨p', hp', m', hm', hst', hng'⟩
  refine hmono.trans ?_
  calc prob (fun r l => ∃ p ∈ [] :: P, ∃ m,
          nodeAt R.children l (root r.1) p = some m ∧
            Outcome (R.verifier.verifyM m) l true l ∧ ¬ R.Good l m)
        (experiment R.verifier (afterSetup setup adv) root) []
      ≤ (([] :: P).map fun p =>
          prob (fun r l => ∃ m, nodeAt R.children l (root r.1) p = some m ∧
              Outcome (R.verifier.verifyM m) l true l ∧ ¬ R.Good l m)
            (experiment R.verifier (afterSetup setup adv) root) []).sum :=
        prob_exists_mem_le _ _ _ _
    _ ≤ (([] :: P).map fun _ => κ₁ (NS + (Q + R.verifier.queries))).sum :=
        List.sum_le_sum fun p _ => prob_path_stays_not_good_le hS hKS adv hQ root p
    _ = ((([] :: P).length : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries)) :=
        list_map_const_sum _ _
    _ ≤ ((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries)) := by
        apply mul_le_mul_of_nonneg_right _ hκ0
        simp only [List.length_cons]
        exact_mod_cast Nat.succ_le_succ hPlen

/-- **Direct explicit-extractor relativized leaf soundness (`(N + 1) * κ₁`).**
For any relativized system `R` satisfying `AcceptedSound R Leaf Holds Witnessed` and any
prefix-closed list `P` of at most `N` non-root paths, the probability (over `allAdversaries`,
using `R.children` directly without an existential extractor) that the root is accepted while any
leaf along `[] :: P` fails `Holds` or any inner node along `[] :: P` fails `Witnessed` is at most
`((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries))`. -/
theorem prob_leaves_not_holds_relativized_le {K : Type} {setup : OracleComp Y K} {NS : ℕ}
    (hS : setup.QueryBound NS) {R : RecSystem Y Node} {κ₁ : ℕ → ℝ}
    (hKS : KnowledgeSoundAfter setup R.verifier R.Good κ₁)
    (hRel : Relativized R)
    {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop}
    (hSound : AcceptedSound R Leaf Holds Witnessed)
    {P : List (List ℕ)} {N : ℕ}
    (hPpre : ∀ p' p, p' <+: p → p ∈ P → p' = [] ∨ p' ∈ P)
    (hPlen : P.length ≤ N)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → Node) :
    prob (fun r l => r.2 = true ∧ ∃ p ∈ [] :: P, ∃ m,
        nodeAt R.children l (root r.1) p = some m ∧
          ((Leaf m ∧ ¬ Holds m) ∨ (¬ Leaf m ∧ ¬ Witnessed m (R.children l m))))
      (experiment R.verifier (afterSetup setup adv) root) [] ≤
      ((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries)) := by
  refine (prob_mono (fun r l ⟨hacc, p, hp, m, hm, hfail⟩ => ?_) _ _).trans
    (prob_nodes_invalid_relativized_le hS hKS hRel hPpre hPlen adv hQ root)
  refine ⟨hacc, p, hp, m, hm, fun ⟨hAm, hGm⟩ => ?_⟩
  rcases hfail with ⟨hL, hnH⟩ | ⟨hnL, hnW⟩
  · exact hnH (hSound.leaf l m hAm hGm hL)
  · exact hnW (hSound.inner l m hAm hGm hnL)

/-- **Simultaneous-log relativized all-depth soundness (zero node-count penalty).**
When a single log-level predicate `LogBad l` is implied by every log-replaying invalid node
(`Outcome (R.verifier.verifyM m) l true l → ¬ R.Good l m → LogBad l`) — as in CertiFRI's
simultaneous tight theorems (`LogInvalidAccepted`) — then in a relativized system, **every** node
at **any** depth in `R.children` satisfies `Accepts ∧ Good` (hence `Holds` on leaves and
`Witnessed` on inner nodes via `AcceptedSound`) except with probability `≤ prob LogBad`. -/
theorem prob_all_nodes_valid_relativized_of_logBad_le {K : Type} {setup : OracleComp Y K}
    {R : RecSystem Y Node} (hRel : Relativized R)
    {LogBad : Log Y → Prop}
    (hBad : ∀ l m, Outcome (R.verifier.verifyM m) l true l → ¬ R.Good l m → LogBad l)
    {A : Type} (adv : K → OracleComp Y A) (root : K × A → Node) :
    prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (m : Node),
        nodeAt R.children l (root r.1) p = some m ∧ ¬ (Accepts R.verifier l m ∧ R.Good l m))
      (experiment R.verifier (afterSetup setup adv) root) [] ≤
      prob (fun _ l => LogBad l)
        (experiment R.verifier (afterSetup setup adv) root) [] := by
  refine prob_mono_of_outcome fun r l hr ⟨hacc, p, m, hm, hbad⟩ => ?_
  obtain ⟨_, m', -, -, hst', hng'⟩ :=
    exists_prefix_stays_not_good_of_relativized hRel (root_stays_after hr hacc) p m hm hbad
  exact hBad l m' hst' hng'

/-- **Named heuristic: instantiating the in-circuit random oracle with concrete keyed BLAKE3 (R24).**
In the idealized relativized-oracle model (`Relativized R_rel`), every in-circuit child check
queries the same random oracle as the outer verifier, and recursive soundness is a theorem for
`allAdversaries` with explicit log-reading extraction (`childExtraction_relativized`,
`prob_leaves_not_holds_relativized_le`, `prob_all_nodes_valid_relativized_of_logBad_le`).

Replacing the in-circuit random oracle by concrete keyed BLAKE3 produces the deployed concrete-hash
system `R_concrete`. Transferring a relativized soundness bound `ε` from `R_rel` to a class
`Class` of concrete-hash adversaries is a single, explicit, **non-falsifiable Fiat–Shamir
instantiation heuristic** (not provable in the ROM, and subject to the theoretical caveat of
Khovratovich–Rothblum–Soukhanov 2025 for contrived GKR/FRI circuits). Naming it explicitly
separates the proved relativized ROM theorems from the concrete-hash instantiation step. -/
def Blake3InstantiationHeuristic {K : Type} (setup : OracleComp Y K)
    (R_rel R_concrete : RecSystem Y Node) (Class : AdversaryClass Y K Node)
    (Bad : (Log Y → Node → List Node) → Node → Log Y → Prop) (ε : ℕ → ℝ) : Prop :=
  (∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ), (∀ k, (adv k).QueryBound Q) →
      ∀ root : K × A → Node,
        prob (fun r l => r.2 = true ∧ Bad R_rel.children (root r.1) l)
          (experiment R_rel.verifier (afterSetup setup adv) root) [] ≤ ε Q) →
  ∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ), (∀ k, (adv k).QueryBound Q) →
    ∀ root : K × A → Node, Class A adv root →
      prob (fun r l => r.2 = true ∧ Bad R_concrete.children (root r.1) l)
        (experiment R_concrete.verifier (afterSetup setup adv) root) [] ≤ ε Q

/-- **Positive control:** `soundBoolSystem` satisfies `Relativized`. -/
theorem soundBoolSystem_relativized : Relativized soundBoolSystem where
  logged _ _ _ _ _ _ _ _ h := by simp [soundBoolSystem] at h
  stays l n hAcc _ c hc := by
    obtain ⟨_, _, hv⟩ := hAcc
    have hn : n = true := hv
    subst hn
    simp only [soundBoolSystem, Bool.cond_true, List.mem_singleton] at hc
    subst hc
    exact ⟨rfl, rfl⟩

/-- **Negative control (R24):** `leafChild` fails `KnowledgeSoundAfter` at any error `< 1`,
confirming that the `leafChild` refutation does not apply to `childExtraction_relativized`. -/
theorem not_knowledgeSoundAfter_acceptAll_falseGood {κ : ℕ → ℝ} (hκ : κ 0 < 1) :
    ¬ KnowledgeSoundAfter (.pure () : OracleComp BitAns Unit) (acceptAll Bool)
        (fun _ b => b = true) κ := by
  intro h
  have hb := h Unit (.pure ()) 0 trivial (fun _ => false)
  rw [prob_eq_one_of_outcome] at hb
  · linarith
  · intro r l hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨⟨fun _ => false, fun _ _ hl => by simp at hl, rfl⟩, by decide⟩

end RelativizedPcd

end Ix.Cert.Aggr.Recursion

/-! ## Mechanical `#guard_msgs` Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.Recursion.childExtraction_relativized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.childExtraction_relativized

/-- info: 'Ix.Cert.Aggr.Recursion.childKnowledge_relativized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.childKnowledge_relativized

/-- info: 'Ix.Cert.Aggr.Recursion.prob_nodes_invalid_relativized_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.prob_nodes_invalid_relativized_le

/-- info: 'Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_relativized_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_relativized_le

/-- info: 'Ix.Cert.Aggr.Recursion.prob_all_nodes_valid_relativized_of_logBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.prob_all_nodes_valid_relativized_of_logBad_le

/-- info: 'Ix.Cert.Aggr.Recursion.soundBoolSystem_relativized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.soundBoolSystem_relativized

/-- info: 'Ix.Cert.Aggr.Recursion.not_knowledgeSoundAfter_acceptAll_falseGood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.not_knowledgeSoundAfter_acceptAll_falseGood

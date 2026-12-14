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

open CertiFri.Oracle CertiFri.Oracle.OracleComp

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

end Ix.Cert.Aggr.Recursion

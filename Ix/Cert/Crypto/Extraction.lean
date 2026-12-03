import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! # Knowledge-soundness games over a finite sample space

The probability space of a non-interactive argument with a trusted setup and random oracles is
a finite set `Ω` with the uniform distribution: a sample point fixes the setup trapdoor (the
KZG secret `τ`) and, for statements in the random-oracle model, oracle tables on a bounded
input domain. A verifier that evaluates a concrete hash (BLAKE3, SHA-256) does not read the
oracle tables. Everything here is stated for an arbitrary finite `Ω`.

* `prob E` is the uniform probability of an event `E : Ω → Prop`.
* `OracleComp Q R α` is a computation that queries an oracle `Q → R` adaptively; `QueryBounded`
  bounds the number of queries on every path.
* `Setting` fixes what an adversary sees: the public setup `srs ω` and oracle access to `ro ω`.
  An `Adversary` is a function of the public setup only, so it cannot read the trapdoor
  except through a computation on the published setup; computational limits (time `t`) are an
  abstract predicate `Budget t`, because running time is not definable for Lean functions.
* `KsSpec` describes a proof system: statements, proofs, algebraic representations
  (algebraic group model: every group element an adversary outputs is accompanied by its
  coefficients over the published setup elements, and `repValid` says the coefficients are
  correct), witnesses, verifier and relation.
* `KnowledgeSound K Budget ε` is knowledge soundness in the random-oracle model: every
  algebraic adversary within time `t` and `q` oracle queries has an extractor `E`, reading only
  the adversary's output and representations, such that the probability that the verifier
  accepts while `E` fails to produce a valid witness is at most `ε t q`. It is meaningful only
  when the verifier's hash is the oracle `ro ω`: an adversary that evaluates a concrete hash
  itself makes no oracle queries, so an error that vanishes with `q` is refuted for it.
* `KnowledgeSoundAgainst K 𝒜 ε` is knowledge soundness against an abstract adversary class
  `𝒜` (read: adversaries within a time bound) with a fixed error `ε`. It carries no query
  count and is the form used for verifiers that evaluate a concrete hash, where it is a
  heuristic assumption about that verifier rather than a consequence of an idealised model.

`prob_and_not_le` and `prob_and_not_trans` are the two facts used to compose such statements:
a deterministic implication between witnesses transfers the bound, and bounds add along a
chain of extractions.
-/

set_option autoImplicit false

namespace Ix.Cert.Crypto

/-! ## Uniform probability on a finite sample space -/

/-- Uniform probability of the event `E` on the finite sample space `Ω`. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ :=
  (({ω | E ω} : Set Ω).ncard : ℝ) / (Fintype.card Ω : ℝ)

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    have := Set.ncard_le_card ({ω | E ω} : Set Ω)
    rw [Nat.card_eq_fintype_card] at this
    exact_mod_cast this

theorem prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (fun ω hE => h ω hE)

/-- Union bound. -/
theorem prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun ω => E ω ∨ F ω) ≤ prob E + prob F := by
  unfold prob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le ({ω | E ω} : Set Ω) {ω | F ω}

/-- A bound on `A ∧ ¬B` transfers to `A ∧ ¬C` when `B` implies `C` pointwise. -/
theorem prob_and_not_le {Ω : Type*} [Fintype Ω] {A B C : Ω → Prop}
    (h : ∀ ω, B ω → C ω) :
    prob (fun ω => A ω ∧ ¬ C ω) ≤ prob (fun ω => A ω ∧ ¬ B ω) :=
  prob_mono fun ω ⟨hA, hC⟩ => ⟨hA, fun hB => hC (h ω hB)⟩

/-- Chaining two extraction steps: if `A` usually yields `B` and `B` usually yields `C`,
then `A` yields `C` except with the sum of the two failure probabilities. -/
theorem prob_and_not_trans {Ω : Type*} [Fintype Ω] (A B C : Ω → Prop) :
    prob (fun ω => A ω ∧ ¬ C ω) ≤
      prob (fun ω => A ω ∧ ¬ B ω) + prob (fun ω => B ω ∧ ¬ C ω) := by
  refine (prob_mono ?_).trans (prob_or_le _ _)
  intro ω ⟨hA, hC⟩
  by_cases hB : B ω
  · exact Or.inr ⟨hB, hC⟩
  · exact Or.inl ⟨hA, hB⟩

/-- Chaining `n + 1` steps: the failure probabilities add. -/
theorem prob_and_not_chain {Ω : Type*} [Fintype Ω] :
    ∀ (Ev : List (Ω → Prop)) (A C : Ω → Prop),
      prob (fun ω => A ω ∧ ¬ C ω) ≤
        ((A :: Ev).zip (Ev ++ [C])).foldr
          (fun p acc => prob (fun ω => p.1 ω ∧ ¬ p.2 ω) + acc) 0
  | [], A, C => by simp
  | B :: Ev, A, C => by
    have ih := prob_and_not_chain Ev B C
    have h := prob_and_not_trans A B C
    simp only [List.cons_append, List.zip_cons_cons, List.foldr_cons] at ih ⊢
    linarith

/-! ## Oracle computations with a query bound -/

/-- A computation with adaptive access to an oracle `Q → R`. -/
inductive OracleComp (Q R α : Type) : Type where
  | pure : α → OracleComp Q R α
  | query : Q → (R → OracleComp Q R α) → OracleComp Q R α

namespace OracleComp

variable {Q R α : Type}

/-- Run a computation against a fixed oracle table. -/
def run : OracleComp Q R α → (Q → R) → α
  | pure a, _ => a
  | query x k, o => run (k (o x)) o

/-- Post-process the result of a computation (no further queries). -/
def map {β : Type} (f : α → β) : OracleComp Q R α → OracleComp Q R β
  | pure a => pure (f a)
  | query x k => query x fun r => map f (k r)

theorem run_map {β : Type} (f : α → β) :
    ∀ (c : OracleComp Q R α) (o : Q → R), (c.map f).run o = f (c.run o)
  | pure _, _ => rfl
  | query x k, o => run_map f (k (o x)) o

/-- Every execution path makes at most `n` oracle queries. -/
def QueryBounded : OracleComp Q R α → ℕ → Prop
  | pure _, _ => True
  | query _ _, 0 => False
  | query _ k, n + 1 => ∀ r, QueryBounded (k r) n

theorem queryBounded_map {β : Type} (f : α → β) :
    ∀ (c : OracleComp Q R α) (n : ℕ), c.QueryBounded n → (c.map f).QueryBounded n
  | pure _, _, _ => trivial
  | query _ _, 0, h => h
  | query _ k, n + 1, h => fun r => queryBounded_map f (k r) n (h r)

end OracleComp

/-! ## Adversaries, proof systems and knowledge soundness -/

/-- What an adversary sees on sample point `ω`: the public setup `srs ω` and oracle access to
`ro ω`. The trapdoor part of `ω` is not given to it. -/
structure Setting (Ω : Type) where
  SRS : Type
  Q : Type
  R : Type
  srs : Ω → SRS
  ro : Ω → Q → R

/-- An adversary producing `Out`: a function of the public setup with oracle access. -/
structure Adversary {Ω : Type} (S : Setting Ω) (Out : Type) where
  run : S.SRS → OracleComp S.Q S.R Out

/-- The adversary's output on sample point `ω`. -/
def Adversary.output {Ω : Type} {S : Setting Ω} {Out : Type} (A : Adversary S Out) (ω : Ω) : Out :=
  (A.run (S.srs ω)).run (S.ro ω)

/-- Run `A`, then post-process its output together with the public setup (a reduction that
makes no extra oracle queries). -/
def Adversary.post {Ω : Type} {S : Setting Ω} {Out β : Type} (A : Adversary S Out)
    (f : S.SRS → Out → β) : Adversary S β :=
  ⟨fun s => (A.run s).map (f s)⟩

theorem Adversary.output_post {Ω : Type} {S : Setting Ω} {Out β : Type} (A : Adversary S Out)
    (f : S.SRS → Out → β) (ω : Ω) : (A.post f).output ω = f (S.srs ω) (A.output ω) :=
  OracleComp.run_map _ _ _

/-- A non-interactive argument in setting `setting`, with algebraic representations `Rep`.
`verify ω x π` may depend on the oracle and the setup through `ω`; so may `rel` (a relation
that refers to a random oracle, such as a BSB22 commitment challenge). -/
structure KsSpec (Ω : Type) where
  setting : Setting Ω
  Stmt : Type
  Proof : Type
  Rep : Type
  Wit : Type
  verify : Ω → Stmt → Proof → Prop
  repValid : Ω → Stmt × Proof × Rep → Prop
  rel : Ω → Stmt → Wit → Prop

/-- Adversaries for `K` are algebraic: on every sample point their representations are
correct. -/
def KsSpec.Algebraic {Ω : Type} (K : KsSpec Ω) (A : Adversary K.setting (K.Stmt × K.Proof × K.Rep)) :
    Prop :=
  ∀ ω, K.repValid ω (A.output ω)

/-- The event that the verifier accepts the adversary's output while the extractor `E` fails. -/
def KsSpec.FailEvent {Ω : Type} (K : KsSpec Ω) (A : Adversary K.setting (K.Stmt × K.Proof × K.Rep))
    (E : K.Stmt × K.Proof × K.Rep → K.Wit) (ω : Ω) : Prop :=
  K.verify ω (A.output ω).1 (A.output ω).2.1 ∧ ¬ K.rel ω (A.output ω).1 (E (A.output ω))

/-- **Knowledge soundness** of `K` with error `ε t q` against algebraic adversaries running in
time `t` (`Budget t`) with at most `q` oracle queries. The extractor depends on the adversary
but sees only its output and representations. -/
def KnowledgeSound {Ω : Type} [Fintype Ω] (K : KsSpec Ω)
    (Budget : ℕ → (K.setting.SRS → OracleComp K.setting.Q K.setting.R (K.Stmt × K.Proof × K.Rep)) → Prop)
    (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ (t q : ℕ) (A : Adversary K.setting (K.Stmt × K.Proof × K.Rep)),
    Budget t A.run → (∀ s, (A.run s).QueryBounded q) → K.Algebraic A →
    ∃ E : K.Stmt × K.Proof × K.Rep → K.Wit, prob (K.FailEvent A E) ≤ ε t q

/-- Use of a knowledge-soundness assumption: any consequence `C` of a valid witness holds on
the adversary's accepted outputs except with probability `ε t q`. -/
theorem KnowledgeSound.consequence {Ω : Type} [Fintype Ω] {K : KsSpec Ω}
    {Budget : ℕ → (K.setting.SRS → OracleComp K.setting.Q K.setting.R (K.Stmt × K.Proof × K.Rep)) → Prop}
    {ε : ℕ → ℕ → ℝ} (hKS : KnowledgeSound K Budget ε)
    {t q : ℕ} (A : Adversary K.setting (K.Stmt × K.Proof × K.Rep))
    (hB : Budget t A.run) (hQ : ∀ s, (A.run s).QueryBounded q) (hAlg : K.Algebraic A)
    (C : Ω → Prop) (hC : ∀ ω w, K.rel ω (A.output ω).1 w → C ω) :
    prob (fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1 ∧ ¬ C ω) ≤ ε t q := by
  obtain ⟨E, hE⟩ := hKS t q A hB hQ hAlg
  exact (prob_and_not_le (A := fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1)
    (B := fun ω => K.rel ω (A.output ω).1 (E (A.output ω))) fun ω h => hC ω _ h).trans hE

/-! ## Knowledge soundness against an adversary class -/

/-- Adversaries against the argument `K`: they output a statement, a proof and its
representations. -/
abbrev KsSpec.Adv {Ω : Type} (K : KsSpec Ω) : Type :=
  Adversary K.setting (K.Stmt × K.Proof × K.Rep)

/-- **Knowledge soundness of `K` against the adversary class `𝒜` with error `ε`.** Every
algebraic adversary in `𝒜` has an extractor, reading only the adversary's output and
representations, such that the probability that the verifier accepts while the extracted
witness fails the relation is at most `ε`. The class is abstract; its intended reading is a
bound on running time. -/
def KnowledgeSoundAgainst {Ω : Type} [Fintype Ω] (K : KsSpec Ω) (𝒜 : K.Adv → Prop) (ε : ℝ) :
    Prop :=
  ∀ A : K.Adv, 𝒜 A → K.Algebraic A → ∃ E : K.Stmt × K.Proof × K.Rep → K.Wit,
    prob (K.FailEvent A E) ≤ ε

/-- Use of `KnowledgeSoundAgainst`: any consequence `C` of a valid witness holds on the
adversary's accepted outputs except with probability `ε`. -/
theorem KnowledgeSoundAgainst.consequence {Ω : Type} [Fintype Ω] {K : KsSpec Ω}
    {𝒜 : K.Adv → Prop} {ε : ℝ} (hKS : KnowledgeSoundAgainst K 𝒜 ε)
    (A : K.Adv) (hA : 𝒜 A) (hAlg : K.Algebraic A)
    (C : Ω → Prop) (hC : ∀ ω w, K.rel ω (A.output ω).1 w → C ω) :
    prob (fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1 ∧ ¬ C ω) ≤ ε := by
  obtain ⟨E, hE⟩ := hKS A hA hAlg
  exact (prob_and_not_le (A := fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1)
    (B := fun ω => K.rel ω (A.output ω).1 (E (A.output ω))) fun ω h => hC ω _ h).trans hE

/-- A smaller class and a larger error preserve the statement. -/
theorem KnowledgeSoundAgainst.mono {Ω : Type} [Fintype Ω] {K : KsSpec Ω}
    {𝒜 𝒜' : K.Adv → Prop} {ε ε' : ℝ} (hKS : KnowledgeSoundAgainst K 𝒜 ε)
    (h𝒜 : ∀ A, 𝒜' A → 𝒜 A) (hε : ε ≤ ε') : KnowledgeSoundAgainst K 𝒜' ε' :=
  fun A hA hAlg => (hKS A (h𝒜 A hA) hAlg).imp fun _ h => h.trans hε

/-- An adversary whose statements carry a witness that a function of its output finds on
every sample point: the class of honest provers for `K`. -/
def KsSpec.HonestAdversary {Ω : Type} (K : KsSpec Ω) (A : K.Adv) : Prop :=
  ∃ E : K.Stmt × K.Proof × K.Rep → K.Wit, ∀ ω, K.rel ω (A.output ω).1 (E (A.output ω))

theorem prob_eq_zero_of_forall_not {Ω : Type} [Fintype Ω] {E : Ω → Prop} (h : ∀ ω, ¬ E ω) :
    prob E = 0 := by
  have : ({ω | E ω} : Set Ω) = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  simp [prob, this]

theorem prob_eq_one_of_forall {Ω : Type} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop}
    (h : ∀ ω, E ω) : prob E = 1 := by
  have : ({ω | E ω} : Set Ω) = Set.univ := Set.eq_univ_iff_forall.mpr h
  have hpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [prob, this, Set.ncard_univ, Nat.card_eq_fintype_card]
  exact div_self hpos.ne'

/-- Every argument is knowledge sound with error `1` against every class, provided witnesses
exist. -/
theorem knowledgeSoundAgainst_one {Ω : Type} [Fintype Ω] (K : KsSpec Ω) (w : K.Wit)
    (𝒜 : K.Adv → Prop) : KnowledgeSoundAgainst K 𝒜 1 :=
  fun _ _ _ => ⟨fun _ => w, prob_le_one _⟩

/-- Every argument is knowledge sound with error `0` against its honest provers. -/
theorem knowledgeSoundAgainst_honest {Ω : Type} [Fintype Ω] (K : KsSpec Ω) :
    KnowledgeSoundAgainst K K.HonestAdversary 0 := by
  rintro A ⟨E, hE⟩ _
  exact ⟨E, (prob_eq_zero_of_forall_not fun ω h => h.2 (hE ω)).le⟩

/-- **Refutability.** If an algebraic adversary makes the verifier accept, on every sample
point, a statement that has no witness, then `K` is not knowledge sound with any error below
`1` against the class of all adversaries. -/
theorem not_knowledgeSoundAgainst_of_false_accept {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (K : KsSpec Ω) (A : K.Adv) (hAlg : K.Algebraic A)
    (hacc : ∀ ω, K.verify ω (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ K.rel ω (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ KnowledgeSoundAgainst K (fun _ => True) ε := by
  intro hKS
  obtain ⟨E, hE⟩ := hKS A trivial hAlg
  have h1 : prob (K.FailEvent A E) = 1 :=
    prob_eq_one_of_forall fun ω => ⟨hacc ω, hnw ω _⟩
  linarith

/-- An event bound against an adversary class fails for the class of all adversaries, with
any error below `1`, as soon as some adversary produces the event on every sample point. -/
theorem not_eventBound_of_forall {Ω : Type} [Fintype Ω] [Nonempty Ω] {S : Setting Ω}
    {Out : Type} (Bad : Ω → Out → Prop) (B : Adversary S Out) (hB : ∀ ω, Bad ω (B.output ω))
    {ε : ℝ} (hε : ε < 1) :
    ¬ ∀ B' : Adversary S Out, True → prob (fun ω => Bad ω (B'.output ω)) ≤ ε := by
  intro h
  have h1 := h B trivial
  rw [prob_eq_one_of_forall hB] at h1
  linarith

/-- The adversary that ignores the setup and outputs `o`. -/
def Adversary.const {Ω : Type} {S : Setting Ω} {Out : Type} (o : Out) : Adversary S Out :=
  ⟨fun _ => .pure o⟩

@[simp] theorem Adversary.output_const {Ω : Type} {S : Setting Ω} {Out : Type} (o : Out)
    (ω : Ω) : (Adversary.const (S := S) o).output ω = o := rfl

/-! ## Collisions of a fixed compressing function

For a fixed function from an infinite type to a finite one, a collision exists. Hence a
statement whose escape clause is "some collision of the hash exists" is provable outright and
carries no information; escape clauses must name the colliding values produced by the run. -/

theorem exists_collision_of_infinite_finite {α β : Type*} [Infinite α] [Finite β] (f : α → β) :
    ∃ a b, a ≠ b ∧ f a = f b :=
  Finite.exists_ne_map_eq_of_infinite f

end Ix.Cert.Crypto

import Ix.Cert.Crypto.Extraction

/-! # Knowledge soundness with an extractor class

`KnowledgeSoundAgainst K 𝒜 ε` asks for some extractor function per adversary. When the
extracted witness is fed to a further step (the next stage of a recursive chain), the adversary
of that step runs the extractor, so the class of the next step must contain it. Asking that
class to contain the composition with *every* function (constant functions included) forces it
to contain adversaries with a fixed output, and with a fixed hash such an adversary may output an
accepted false statement.

`KnowledgeSoundWith K 𝒜 ℰ ε` adds an extractor class `ℰ A E` (intended reading: `E` is an
efficient algorithm given `A`): every algebraic adversary of `𝒜` has an extractor in `ℰ A` whose
failure probability is at most `ε`. Composition then needs closure of the next class under
composition with extractors in `ℰ` only.

* `KnowledgeSoundWith.extract`, `.consequence`, `.mono`.
* `knowledgeSoundWith_top_iff`: with the class of all extractors it is `KnowledgeSoundAgainst`.
* `KsSpec.HonestExtractor A E`: `E` returns a valid witness on every sample point;
  `knowledgeSoundWith_honest` holds with error `0` for adversaries that have one.
* `not_knowledgeSoundWith_of_false_accept`: an adversary that makes the verifier accept a
  statement with no witness on every sample point refutes every error below `1`.
-/

set_option autoImplicit false

namespace Ix.Cert.Crypto

/-- Extractors for `K`: functions of the adversary's output and representations. -/
abbrev KsSpec.Ext {Ω : Type} (K : KsSpec Ω) : Type :=
  K.Stmt × K.Proof × K.Rep → K.Wit

/-- Extractor classes for `K`: which extractors are admitted for which adversary. -/
abbrev KsSpec.ExtClass {Ω : Type} (K : KsSpec Ω) : Type :=
  K.Adv → K.Ext → Prop

/-- **Knowledge soundness of `K` against `𝒜` with extractors in `ℰ` and error `ε`.** Every
algebraic adversary `A` of `𝒜` has an extractor `E` with `ℰ A E`, reading only the adversary's
output and representations, such that the probability that the verifier accepts while `E`'s
witness fails the relation is at most `ε`. -/
def KnowledgeSoundWith {Ω : Type} [Fintype Ω] (K : KsSpec Ω) (𝒜 : K.Adv → Prop)
    (ℰ : K.ExtClass) (ε : ℝ) : Prop :=
  ∀ A : K.Adv, 𝒜 A → K.Algebraic A → ∃ E : K.Ext, ℰ A E ∧ prob (K.FailEvent A E) ≤ ε

theorem KnowledgeSoundWith.extract {Ω : Type} [Fintype Ω] {K : KsSpec Ω} {𝒜 : K.Adv → Prop}
    {ℰ : K.ExtClass} {ε : ℝ} (h : KnowledgeSoundWith K 𝒜 ℰ ε) (A : K.Adv) (hA : 𝒜 A)
    (hAlg : K.Algebraic A) : ∃ E : K.Ext, ℰ A E ∧ prob (K.FailEvent A E) ≤ ε :=
  h A hA hAlg

/-- Any consequence `C` of a valid witness holds on accepted outputs except with probability
`ε`. -/
theorem KnowledgeSoundWith.consequence {Ω : Type} [Fintype Ω] {K : KsSpec Ω}
    {𝒜 : K.Adv → Prop} {ℰ : K.ExtClass} {ε : ℝ} (h : KnowledgeSoundWith K 𝒜 ℰ ε)
    (A : K.Adv) (hA : 𝒜 A) (hAlg : K.Algebraic A)
    (C : Ω → Prop) (hC : ∀ ω w, K.rel ω (A.output ω).1 w → C ω) :
    prob (fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1 ∧ ¬ C ω) ≤ ε := by
  obtain ⟨E, -, hE⟩ := h A hA hAlg
  exact (prob_and_not_le (A := fun ω => K.verify ω (A.output ω).1 (A.output ω).2.1)
    (B := fun ω => K.rel ω (A.output ω).1 (E (A.output ω))) fun ω h => hC ω _ h).trans hE

/-- A smaller adversary class, a larger extractor class and a larger error preserve the
statement. -/
theorem KnowledgeSoundWith.mono {Ω : Type} [Fintype Ω] {K : KsSpec Ω}
    {𝒜 𝒜' : K.Adv → Prop} {ℰ ℰ' : K.ExtClass} {ε ε' : ℝ} (h : KnowledgeSoundWith K 𝒜 ℰ ε)
    (h𝒜 : ∀ A, 𝒜' A → 𝒜 A) (hℰ : ∀ A E, ℰ A E → ℰ' A E) (hε : ε ≤ ε') :
    KnowledgeSoundWith K 𝒜' ℰ' ε' :=
  fun A hA hAlg => (h A (h𝒜 A hA) hAlg).imp fun E h => ⟨hℰ A E h.1, h.2.trans hε⟩

/-- With the class of all extractors, `KnowledgeSoundWith` is `KnowledgeSoundAgainst`. -/
theorem knowledgeSoundWith_top_iff {Ω : Type} [Fintype Ω] (K : KsSpec Ω) (𝒜 : K.Adv → Prop)
    (ε : ℝ) : KnowledgeSoundWith K 𝒜 (fun _ _ => True) ε ↔ KnowledgeSoundAgainst K 𝒜 ε :=
  ⟨fun h A hA hAlg => (h A hA hAlg).imp fun _ h => h.2,
    fun h A hA hAlg => (h A hA hAlg).imp fun _ h => ⟨trivial, h⟩⟩

/-- The extractor `E` returns a valid witness for `A`'s statement on every sample point. -/
def KsSpec.HonestExtractor {Ω : Type} (K : KsSpec Ω) (A : K.Adv) (E : K.Ext) : Prop :=
  ∀ ω, K.rel ω (A.output ω).1 (E (A.output ω))

/-- Error `0` for adversaries that have an honest extractor, with honest extractors. -/
theorem knowledgeSoundWith_honest {Ω : Type} [Fintype Ω] (K : KsSpec Ω) :
    KnowledgeSoundWith K (fun A => ∃ E, K.HonestExtractor A E) K.HonestExtractor 0 := by
  rintro A ⟨E, hE⟩ _
  exact ⟨E, hE, (prob_eq_zero_of_forall_not fun ω h => h.2 (hE ω)).le⟩

/-- Error `1` against every class, with the class of all extractors, when witnesses exist. -/
theorem knowledgeSoundWith_one {Ω : Type} [Fintype Ω] (K : KsSpec Ω) (w : K.Wit)
    (𝒜 : K.Adv → Prop) : KnowledgeSoundWith K 𝒜 (fun _ _ => True) 1 :=
  fun _ _ _ => ⟨fun _ => w, trivial, prob_le_one _⟩

/-- **Refutability.** An algebraic adversary that makes the verifier accept, on every sample
point, a statement with no witness refutes knowledge soundness against all adversaries at every
error below `1`, for every extractor class. -/
theorem not_knowledgeSoundWith_of_false_accept {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (K : KsSpec Ω) (ℰ : K.ExtClass) (A : K.Adv) (hAlg : K.Algebraic A)
    (hacc : ∀ ω, K.verify ω (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω w, ¬ K.rel ω (A.output ω).1 w) {ε : ℝ} (hε : ε < 1) :
    ¬ KnowledgeSoundWith K (fun _ => True) ℰ ε := by
  intro h
  obtain ⟨E, -, hE⟩ := h A trivial hAlg
  have h1 : prob (K.FailEvent A E) = 1 :=
    prob_eq_one_of_forall fun ω => ⟨hacc ω, hnw ω _⟩
  linarith

end Ix.Cert.Crypto

import Ix.Cert.Crypto.KzgAgm

/-! # Models of the structure-valued assumptions

A theorem whose hypotheses cannot all hold says nothing. This module exhibits models for the
structure-valued hypotheses of `Ix.Cert.Crypto.Extraction` and `Ix.Cert.Crypto.KzgAgm`:

* `exponentPairing F`: a `PairingSetting` over any field, with all three groups equal to `F`,
  `e a b = a * b`, `[1]₂ = 1` and `[τ]₂ = τ`. It satisfies every field of the structure, so the
  hypotheses of `kzg_agm_binding` and `kzg_agm_linear_extract` are consistent.
* `knowledgeSound_of_never_accepts`: a proof system whose verifier never accepts is knowledge
  sound with error `0` against every budget; so `KnowledgeSound` is satisfiable for any budget.
* `qdlogHard_one`: `QDlogHard` holds with error `1` for every budget, so it is satisfiable.
* `knowledgeSoundAgainst_of_never_accepts`, `knowledgeSoundAgainst_one` and
  `knowledgeSoundAgainst_honest` (`Extraction`) show `KnowledgeSoundAgainst` satisfiable;
  `not_knowledgeSoundAgainst_alwaysAccept` shows it refutable: for the never-reject verifier
  `alwaysAcceptSpec`, the class of all adversaries and any error below `1` it is false.

These models show consistency only. The cryptographic content of `KnowledgeSound` and
`QDlogHard` lies in the budget: with the budget that admits every function, `QDlogHard` with an
error below `1` is false whenever the published setup determines the trapdoor (the function
reading the trapdoor off the setup is an adversary), and the analogous statement holds for
`KnowledgeSound`. The budget must be read as a bound on running time.
-/

namespace Ix.Cert.Crypto

open KzgAgm

/-- The exponent model of a pairing setting. -/
def exponentPairing (F : Type) [Field F] : PairingSetting F where
  G1 := F
  G2 := F
  GT := F
  g1 := 1
  h0 := 1
  hτ τ := τ
  e a b := a * b
  e_add_left P Q H := add_mul P Q H
  e_smul_left a P H := by simp [smul_eq_mul, mul_assoc]
  gt := 1
  e_g1_h0 := by simp
  e_g1_hτ τ := by simp [smul_eq_mul]
  gt_ne_zero := one_ne_zero

/-- A proof system whose verifier never accepts is knowledge sound with error `0`. -/
theorem knowledgeSound_of_never_accepts {Ω : Type} [Fintype Ω] (K : KsSpec Ω)
    (hK : ∀ ω x π, ¬ K.verify ω x π) (Wit : K.Wit)
    (Budget : ℕ → (K.setting.SRS → OracleComp K.setting.Q K.setting.R
      (K.Stmt × K.Proof × K.Rep)) → Prop) :
    KnowledgeSound K Budget (fun _ _ => 0) := by
  intro t q A _ _ _
  refine ⟨fun _ => Wit, ?_⟩
  have : prob (K.FailEvent A fun _ => Wit) ≤ prob (fun _ : Ω => False) :=
    prob_mono fun ω h => hK ω _ _ h.1
  refine this.trans (le_of_eq ?_)
  simp [prob]

/-- A proof system whose verifier never accepts is knowledge sound with error `0` against
every adversary class. -/
theorem knowledgeSoundAgainst_of_never_accepts {Ω : Type} [Fintype Ω] (K : KsSpec Ω)
    (hK : ∀ ω x π, ¬ K.verify ω x π) (Wit : K.Wit) (𝒜 : K.Adv → Prop) :
    KnowledgeSoundAgainst K 𝒜 0 :=
  fun _ _ _ => ⟨fun _ => Wit, (prob_eq_zero_of_forall_not fun ω h => hK ω _ _ h.1).le⟩

/-- The never-reject verifier: every proof of every statement is accepted, and no statement
has a witness. -/
def alwaysAcceptSpec (Ω : Type) (S : Setting Ω) : KsSpec Ω where
  setting := S
  Stmt := Unit
  Proof := Unit
  Rep := Unit
  Wit := Unit
  verify _ _ _ := True
  repValid _ _ := True
  rel _ _ _ := False

/-- `KnowledgeSoundAgainst` is refutable: against the class of all adversaries the
never-reject verifier is not knowledge sound with any error below `1`. -/
theorem not_knowledgeSoundAgainst_alwaysAccept {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (S : Setting Ω) {ε : ℝ} (hε : ε < 1) :
    ¬ KnowledgeSoundAgainst (alwaysAcceptSpec Ω S) (fun _ => True) ε :=
  not_knowledgeSoundAgainst_of_false_accept _ (Adversary.const ((), (), ())) (fun _ => trivial)
    (fun _ => trivial) (fun _ _ h => h) hε

/-- `QDlogHard` with error `1` holds for every budget. -/
theorem qdlogHard_one {Ω : Type} [Fintype Ω] {F : Type} [Field F] {S : Setting Ω}
    {P : PairingSetting F} {D : ℕ} (K : KzgSetting S P D)
    (Budget : ℕ → (S.SRS → OracleComp S.Q S.R F) → Prop) :
    QDlogHard K Budget (fun _ => 1) :=
  fun _ _ _ => prob_le_one _

end Ix.Cert.Crypto

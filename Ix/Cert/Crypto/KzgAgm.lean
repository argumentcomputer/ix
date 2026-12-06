import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination
import Ix.Cert.Crypto.Extraction

/-! # KZG evaluation binding in the algebraic group model

A KZG setup of degree `D` publishes `[τ^i]₁` for `i ≤ D` together with `[1]₂, [τ]₂`. In the
algebraic group model (AGM, Fuchsbauer–Kiltz–Loss) an adversary that outputs a `G1` element
also outputs its coefficients over the published `G1` elements; a commitment with coefficient
vector `c` is then `[p_c(τ)]₁` for the polynomial `p_c = Σ cᵢ Xⁱ`, and the representation *is*
the extracted polynomial.

* `PairingSetting F` is a pairing setting over the scalar field `F`, stated through what the
  proofs use: the pairing is additive in its first argument and `e([a]₁, [1]₂) = a · g_T`,
  `e([a]₁, [τ]₂) = (a τ) · g_T` with `g_T ≠ 0` (the target group is written additively).
* `kzgVerify` is the verifier's check `e(C − [v]₁ + z·π, [1]₂) = e(π, [τ]₂)`, the form the
  native PLONK verifier and the Solidity verifier compute.
* `kzg_agm_binding`: an algebraic opening that the verifier accepts but that disagrees with the
  extracted polynomial (`p_c(z) ≠ v`) makes `τ` a root of the nonzero polynomial
  `Φ = p_c − v − (X − z)·p_d`, `deg Φ ≤ D + 1`.
* `kzgRootFinder` turns that into a `q`-DLOG solution: it returns the root `x` of `Φ` with
  `[x]₁ = [τ]₁` (`IsKzgRoot`), and `0` if there is none. At most one such root exists
  (`isKzgRoot_unique`), so these two properties determine the function on every setup
  (`kzgRootFinder_unique`): it is what factoring `Φ` over `F` and comparing `[x]₁` with the
  published `[τ]₁` for each root computes. `kzg_agm_reduction` shows that whenever the adversary wins, the reduction
  outputs `τ`; `kzg_agm_binding_prob` bounds the adversary's winning probability by the
  reduction's `q`-DLOG success probability, and `kzg_agm_binding_qdlog` by `ε t'` under the named
  assumption `QDlogHard` for a reduction within budget `t'`.
* `kzg_agm_linear_extract` is the batched form used by SHPLONK: if
  `e(Σ wᵢ Cᵢ − [κ]₁ + z·W₂ − W₁, [1]₂) = e(W₂, [τ]₂)` holds for algebraic `Cᵢ, W₁, W₂`, then
  either `τ` is a root of the nonzero polynomial `Σ wᵢ fᵢ − κ − W₁(X) − (X − z) W₂(X)` (and the
  same reduction solves `q`-DLOG), or that polynomial vanishes identically: the accepted
  opening is an exact polynomial identity among the extracted polynomials.
-/

namespace Ix.Cert.Crypto.KzgAgm

open Polynomial

/-- A pairing setting over the scalar field `F`, with the target group written additively. -/
structure PairingSetting (F : Type) [Field F] where
  G1 : Type
  G2 : Type
  GT : Type
  [g1Group : AddCommGroup G1]
  [g1Module : Module F G1]
  [gtGroup : AddCommGroup GT]
  [gtModule : Module F GT]
  /-- The `G1` generator `[1]₁`. -/
  g1 : G1
  /-- `[1]₂`. -/
  h0 : G2
  /-- `[τ]₂` as a function of the trapdoor. -/
  hτ : F → G2
  e : G1 → G2 → GT
  e_add_left : ∀ P Q H, e (P + Q) H = e P H + e Q H
  e_smul_left : ∀ (a : F) P H, e (a • P) H = a • e P H
  /-- `e([1]₁, [1]₂)`. -/
  gt : GT
  e_g1_h0 : e g1 h0 = gt
  e_g1_hτ : ∀ τ, e g1 (hτ τ) = τ • gt
  gt_ne_zero : gt ≠ 0

attribute [instance] PairingSetting.g1Group PairingSetting.g1Module PairingSetting.gtGroup
  PairingSetting.gtModule

variable {F : Type} [Field F]

/-- The published setup of degree `D`: `[τ^i]₁` for `i ≤ D`, `[τ]₁`, `[1]₂`, `[τ]₂`. -/
structure Srs (P : PairingSetting F) (D : ℕ) where
  g1Powers : Fin (D + 1) → P.G1
  tauG1 : P.G1
  h0 : P.G2
  h1 : P.G2

/-- The honest setup for trapdoor `τ`. -/
def srsOf (P : PairingSetting F) (D : ℕ) (τ : F) : Srs P D where
  g1Powers i := (τ ^ (i : ℕ)) • P.g1
  tauG1 := τ • P.g1
  h0 := P.h0
  h1 := P.hτ τ

/-- The polynomial with coefficient vector `c`. -/
noncomputable def polyOf {D : ℕ} (c : Fin (D + 1) → F) : F[X] :=
  ∑ i : Fin (D + 1), C (c i) * X ^ (i : ℕ)

theorem natDegree_polyOf_le {D : ℕ} (c : Fin (D + 1) → F) : (polyOf c).natDegree ≤ D := by
  unfold polyOf
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)

/-- The group element an algebraic adversary describes by the coefficient vector `c`. -/
def commitRep {P : PairingSetting F} {D : ℕ} (s : Srs P D) (c : Fin (D + 1) → F) : P.G1 :=
  ∑ i, c i • s.g1Powers i

theorem commitRep_srsOf (P : PairingSetting F) {D : ℕ} (τ : F) (c : Fin (D + 1) → F) :
    commitRep (srsOf P D τ) c = (polyOf c).eval τ • P.g1 := by
  simp only [commitRep, srsOf, polyOf, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Finset.sum_smul, smul_smul]

theorem PairingSetting.e_smul_g1_h0 (P : PairingSetting F) (a : F) :
    P.e (a • P.g1) P.h0 = a • P.gt := by
  rw [P.e_smul_left, P.e_g1_h0]

theorem PairingSetting.e_smul_g1_hτ (P : PairingSetting F) (a τ : F) :
    P.e (a • P.g1) (P.hτ τ) = (a * τ) • P.gt := by
  rw [P.e_smul_left, P.e_g1_hτ, smul_smul]

theorem PairingSetting.gt_smul_inj (P : PairingSetting F) {a b : F} (h : a • P.gt = b • P.gt) :
    a = b :=
  smul_left_injective F P.gt_ne_zero h

theorem PairingSetting.g1_ne_zero (P : PairingSetting F) : P.g1 ≠ 0 := by
  intro h
  apply P.gt_ne_zero
  rw [← P.e_g1_h0, h, ← zero_smul F (0 : P.G1), P.e_smul_left, zero_smul]

/-- The KZG verifier's check for a claimed opening `v` of `C` at `z` with proof `π`:
`e(C − [v]₁ + z·π, [1]₂) = e(π, [τ]₂)`. -/
def kzgVerify {P : PairingSetting F} {D : ℕ} (s : Srs P D) (Cm : P.G1) (z v : F) (π : P.G1) : Prop :=
  P.e (Cm - v • P.g1 + z • π) s.h0 = P.e π s.h1

/-- On algebraic inputs the verifier's check is the exponent equation `a − v + z b = b τ`. -/
theorem kzgVerify_algebraic_iff (P : PairingSetting F) {D : ℕ} (τ a b z v : F) :
    kzgVerify (srsOf P D τ) (a • P.g1) z v (b • P.g1) ↔ a - v + z * b = b * τ := by
  unfold kzgVerify
  have hlhs : a • P.g1 - v • P.g1 + z • b • P.g1 = (a - v + z * b) • P.g1 := by
    rw [smul_smul, add_smul, sub_smul]
  rw [hlhs]
  simp only [srsOf, P.e_smul_g1_h0, P.e_smul_g1_hτ]
  exact ⟨P.gt_smul_inj, fun h => by rw [h]⟩

/-- The polynomial whose root `τ` an accepted algebraic opening exhibits. -/
noncomputable def openingPoly {D : ℕ} (c d : Fin (D + 1) → F) (z v : F) : F[X] :=
  polyOf c - C v - (X - C z) * polyOf d

/-- **KZG evaluation binding (AGM).** If the verifier accepts an algebraic opening of the
commitment with representation `c` at `z` to `v`, with proof representation `d`, but the
extracted polynomial does not evaluate to `v` at `z`, then `τ` is a root of the nonzero
polynomial `openingPoly c d z v`. -/
theorem kzg_agm_binding (P : PairingSetting F) {D : ℕ} {τ z v : F} {c d : Fin (D + 1) → F}
    (hacc : kzgVerify (srsOf P D τ) (commitRep (srsOf P D τ) c) z v (commitRep (srsOf P D τ) d))
    (hbad : (polyOf c).eval z ≠ v) :
    openingPoly c d z v ≠ 0 ∧ (openingPoly c d z v).eval τ = 0 := by
  rw [commitRep_srsOf, commitRep_srsOf, kzgVerify_algebraic_iff] at hacc
  refine ⟨fun h0 => hbad ?_, ?_⟩
  · have := congrArg (eval z) h0
    simp only [openingPoly, eval_sub, eval_C, eval_mul, eval_X, sub_self, zero_mul, sub_zero,
      eval_zero] at this
    exact sub_eq_zero.mp this
  · simp only [openingPoly, eval_sub, eval_C, eval_mul, eval_X]
    linear_combination hacc

theorem natDegree_openingPoly_le {D : ℕ} (c d : Fin (D + 1) → F) (z v : F) :
    (openingPoly c d z v).natDegree ≤ D + 1 := by
  unfold openingPoly
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact (natDegree_polyOf_le c).trans (Nat.le_succ D)
  · simp
  · refine (natDegree_mul_le).trans ?_
    have h1 : (X - C z : F[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have h2 := natDegree_polyOf_le d
    omega

/-! ## Reduction to `q`-DLOG -/

/-- The root of `Φ` that matches the published `[τ]₁`, if any. -/
noncomputable def kzgRootFinder {P : PairingSetting F} {D : ℕ} (s : Srs P D) (Φ : F[X]) : F := by
  classical
  exact if h : ∃ x ∈ Φ.roots, x • P.g1 = s.tauG1 then Classical.choose h else 0

theorem kzgRootFinder_eq (P : PairingSetting F) {D : ℕ} {τ : F} {Φ : F[X]}
    (hΦ : Φ ≠ 0) (hroot : Φ.eval τ = 0) : kzgRootFinder (srsOf P D τ) Φ = τ := by
  classical
  have hex : ∃ x ∈ Φ.roots, x • P.g1 = (srsOf P D τ).tauG1 :=
    ⟨τ, (mem_roots hΦ).mpr hroot, rfl⟩
  unfold kzgRootFinder
  split
  · rename_i h
    exact smul_left_injective F P.g1_ne_zero (Classical.choose_spec h).2
  · contradiction

/-- `x` is a root of `Φ` whose multiple of the generator is the published `[τ]₁` of `s`. -/
def IsKzgRoot {P : PairingSetting F} {D : ℕ} (s : Srs P D) (Φ : F[X]) (x : F) : Prop :=
  x ∈ Φ.roots ∧ x • P.g1 = s.tauG1

/-- At most one `x` is a `KZG` root of `Φ` for `s`: `x ↦ [x]₁` is injective. -/
theorem isKzgRoot_unique {P : PairingSetting F} {D : ℕ} {s : Srs P D} {Φ : F[X]} {x y : F}
    (hx : IsKzgRoot s Φ x) (hy : IsKzgRoot s Φ y) : x = y :=
  smul_left_injective F P.g1_ne_zero (hx.2.trans hy.2.symm)

/-- On every setup `s` (honest or not), `kzgRootFinder s Φ` is the `KZG` root of `Φ` when one
exists. -/
theorem kzgRootFinder_eq_of_isKzgRoot {P : PairingSetting F} {D : ℕ} {s : Srs P D} {Φ : F[X]}
    {x : F} (hx : IsKzgRoot s Φ x) : kzgRootFinder s Φ = x := by
  classical
  have hex : ∃ y ∈ Φ.roots, y • P.g1 = s.tauG1 := ⟨x, hx⟩
  unfold kzgRootFinder
  split
  · rename_i h
    exact isKzgRoot_unique (Classical.choose_spec h) hx
  · contradiction

/-- `kzgRootFinder s Φ = 0` when `Φ` has no `KZG` root for `s`. -/
theorem kzgRootFinder_eq_zero {P : PairingSetting F} {D : ℕ} {s : Srs P D} {Φ : F[X]}
    (h : ¬ ∃ x, IsKzgRoot s Φ x) : kzgRootFinder s Φ = 0 := by
  classical
  unfold kzgRootFinder
  split
  · rename_i hex
    obtain ⟨x, hx, hg⟩ := hex
    exact absurd ⟨x, hx, hg⟩ h
  · rfl

/-- **`kzgRootFinder` is uniquely specified.** Any function that returns the `KZG` root of `Φ`
for `s` when one exists, and `0` otherwise, is `kzgRootFinder`. Its value is determined by
`(s, Φ)`; the definition selects nothing among alternatives. -/
theorem kzgRootFinder_unique {P : PairingSetting F} {D : ℕ} (f : Srs P D → F[X] → F)
    (hroot : ∀ s Φ x, IsKzgRoot s Φ x → f s Φ = x)
    (hnone : ∀ s Φ, (¬ ∃ x, IsKzgRoot s Φ x) → f s Φ = 0) :
    f = kzgRootFinder := by
  funext s Φ
  by_cases h : ∃ x, IsKzgRoot s Φ x
  · obtain ⟨x, hx⟩ := h
    rw [hroot s Φ x hx, kzgRootFinder_eq_of_isKzgRoot hx]
  · rw [hnone s Φ h, kzgRootFinder_eq_zero h]

/-- An algebraic KZG opening adversary's output: commitment representation, point, claimed
value, proof representation. -/
abbrev KzgOpening (F : Type) (D : ℕ) := (Fin (D + 1) → F) × F × F × (Fin (D + 1) → F)

/-- The `q`-DLOG reduction built from an opening adversary: run it and find `τ` among the roots
of `openingPoly`. It makes no oracle queries beyond the adversary's. -/
noncomputable def kzgReduction {Ω : Type} {P : PairingSetting F} {D : ℕ}
    {S : Setting Ω} (hS : S.SRS = Srs P D) (A : Adversary S (KzgOpening F D)) : Adversary S F :=
  A.post fun s o => kzgRootFinder (cast hS s) (openingPoly o.1 o.2.2.2 o.2.1 o.2.2.1)

/-- A setting whose public setup is the KZG setup of the trapdoor `τOf ω`. -/
structure KzgSetting {Ω : Type} (S : Setting Ω) (P : PairingSetting F) (D : ℕ) where
  srs_eq : S.SRS = Srs P D
  τOf : Ω → F
  srs_honest : ∀ ω, cast srs_eq (S.srs ω) = srsOf P D (τOf ω)

/-- The event that an opening adversary wins evaluation binding: the verifier accepts its
opening but the extracted polynomial disagrees with the claimed value. -/
def KzgSetting.BindingWin {Ω : Type} {S : Setting Ω} {P : PairingSetting F} {D : ℕ}
    (K : KzgSetting S P D) (A : Adversary S (KzgOpening F D)) (ω : Ω) : Prop :=
  let o := A.output ω
  let s := srsOf P D (K.τOf ω)
  kzgVerify s (commitRep s o.1) o.2.1 o.2.2.1 (commitRep s o.2.2.2) ∧
    (polyOf o.1).eval o.2.1 ≠ o.2.2.1

/-- Whenever the adversary wins, the reduction outputs the trapdoor. -/
theorem kzg_agm_reduction {Ω : Type} {S : Setting Ω} {P : PairingSetting F} {D : ℕ}
    (K : KzgSetting S P D) (A : Adversary S (KzgOpening F D)) (ω : Ω)
    (hwin : K.BindingWin A ω) : (kzgReduction K.srs_eq A).output ω = K.τOf ω := by
  obtain ⟨hacc, hbad⟩ := hwin
  obtain ⟨hne, hroot⟩ := kzg_agm_binding P hacc hbad
  unfold kzgReduction
  rw [Adversary.output_post, K.srs_honest]
  exact kzgRootFinder_eq P hne hroot

/-- **Named assumption: `q`-DLOG for the setup.** Every adversary within time `t` that sees the
published setup (and may query the oracle of the sample space, which is independent of the
trapdoor) outputs the trapdoor with probability at most `ε t`. For a uniform trapdoor and a
setup of degree `D`, the generic-group bound is `O(t² D / r)`; Cheon's algorithm attains about
`√(r/d)` for divisors `d ∣ r − 1` with `d ≤ D` (`docs/endpoint-security-review.md`). -/
def QDlogHard {Ω : Type} [Fintype Ω] {S : Setting Ω} {P : PairingSetting F} {D : ℕ}
    (K : KzgSetting S P D) (Budget : ℕ → (S.SRS → OracleComp S.Q S.R F) → Prop)
    (ε : ℕ → ℝ) : Prop :=
  ∀ (t : ℕ) (B : Adversary S F), Budget t B.run → prob (fun ω => B.output ω = K.τOf ω) ≤ ε t

/-- **KZG evaluation binding, probabilistic form.** The probability that an algebraic adversary
wins evaluation binding is at most the probability that the reduction solves `q`-DLOG. -/
theorem kzg_agm_binding_prob {Ω : Type} [Fintype Ω] {S : Setting Ω} {P : PairingSetting F}
    {D : ℕ} (K : KzgSetting S P D) (A : Adversary S (KzgOpening F D)) :
    prob (K.BindingWin A) ≤ prob (fun ω => (kzgReduction K.srs_eq A).output ω = K.τOf ω) :=
  prob_mono fun ω h => kzg_agm_reduction K A ω h

/-- **KZG evaluation binding under `q`-DLOG.** If the reduction runs within budget `t'`, an
algebraic adversary wins evaluation binding with probability at most `ε t'`. -/
theorem kzg_agm_binding_qdlog {Ω : Type} [Fintype Ω] {S : Setting Ω} {P : PairingSetting F}
    {D : ℕ} (K : KzgSetting S P D) {Budget : ℕ → (S.SRS → OracleComp S.Q S.R F) → Prop}
    {ε : ℕ → ℝ} (hard : QDlogHard K Budget ε) (A : Adversary S (KzgOpening F D)) {t' : ℕ}
    (hB : Budget t' (kzgReduction K.srs_eq A).run) :
    prob (K.BindingWin A) ≤ ε t' :=
  (kzg_agm_binding_prob K A).trans (hard t' _ hB)

/-! ## Batched (linear-combination) openings -/

/-- The polynomial behind a linear-combination check `e(Σ wᵢ Cᵢ − [κ]₁ + z·W₂ − W₁, [1]₂) =
e(W₂, [τ]₂)` with extracted polynomials `fᵢ, W₁, W₂`. -/
noncomputable def linearPoly {ι : Type} (I : Finset ι) (w : ι → F) (f : ι → F[X]) (κ z : F)
    (w1 w2 : F[X]) : F[X] :=
  ∑ i ∈ I, C (w i) * f i - C κ - w1 - (X - C z) * w2

/-- **Batched opening extraction (AGM).** If the linear-combination check holds for commitments
`Cᵢ = [fᵢ(τ)]₁`, `W₁ = [w₁(τ)]₁`, `W₂ = [w₂(τ)]₁`, then `τ` is a root of `linearPoly`; hence
either `linearPoly` is nonzero and `τ` is one of its roots (so `kzgRootFinder` recovers it), or
`Σ wᵢ fᵢ − κ − w₁ = (X − z) w₂` holds as a polynomial identity. -/
theorem kzg_agm_linear_extract (P : PairingSetting F) {ι : Type} (I : Finset ι) (w : ι → F)
    (f : ι → F[X]) (κ z τ : F) (w1 w2 : F[X])
    (hacc : P.e ((∑ i ∈ I, w i • ((f i).eval τ • P.g1)) - κ • P.g1 + z • ((w2.eval τ) • P.g1) -
        (w1.eval τ) • P.g1) P.h0 = P.e ((w2.eval τ) • P.g1) (P.hτ τ)) :
    (linearPoly I w f κ z w1 w2 ≠ 0 ∧ (linearPoly I w f κ z w1 w2).eval τ = 0) ∨
      ∑ i ∈ I, C (w i) * f i - C κ - w1 = (X - C z) * w2 := by
  have hcomb : (∑ i ∈ I, w i • ((f i).eval τ • P.g1)) - κ • P.g1 + z • ((w2.eval τ) • P.g1) -
      (w1.eval τ) • P.g1 =
      ((∑ i ∈ I, w i * (f i).eval τ) - κ + z * w2.eval τ - w1.eval τ) • P.g1 := by
    simp only [smul_smul, sub_smul, add_smul, Finset.sum_smul]
  rw [hcomb, P.e_smul_g1_h0, P.e_smul_g1_hτ] at hacc
  have hexp := P.gt_smul_inj hacc
  have heval : (linearPoly I w f κ z w1 w2).eval τ = 0 := by
    simp only [linearPoly, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X]
    linear_combination hexp
  by_cases h0 : linearPoly I w f κ z w1 w2 = 0
  · right
    unfold linearPoly at h0
    exact sub_eq_zero.mp h0
  · exact Or.inl ⟨h0, heval⟩

end Ix.Cert.Crypto.KzgAgm

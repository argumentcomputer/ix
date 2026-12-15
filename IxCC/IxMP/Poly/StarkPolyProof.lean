import IxMP.Poly.StarkPoly

/-!
# Correctness Proofs for STARK Polynomials, Batch Inversion & FRI (`IxMP.Poly.StarkPolyProof`)

Proves canonicality and algebraic soundness for every primitive in `IxMP.Poly.StarkPoly`:

- **Polynomial evaluation & ring homomorphisms**:
  * `evalHorner_canonical`, `evalHorner_toNat` (exact `∑ c_i · x^i mod p`)
  * `evalHorner_add`, `evalHorner_scale`, `evalHorner_mul`
  * `evalMixedHorner_canonical`, `evalMixedHorner_embed`, `evalHornerFp5_canonical`
- **`O(n)` Montgomery batch inversion**:
  * `batchInv_length`, `batchInv_canonical`, `batchInv_spec` (`Goldilocks`)
  * `batchInvFp5_length`, `batchInvFp5_canonical`, `batchInvFp5_spec` (`Fp5`)
- **Radix-2 FRI folding**:
  * `inv2Goldilocks_canonical`, `inv2Goldilocks_spec`
  * `friFoldPair_canonical`, `friFoldLayer_canonical`, `friFoldLayer_length`
  * `friFoldPair_correct`: algebraic degree-halving identity over `Fp5`.
-/

set_option autoImplicit false

namespace IxMP.Poly.StarkPoly

open IxMP.Field

/-! ## Canonicality Helpers -/

private theorem gl_canonicalize_of_canonical {a : Goldilocks} (ha : a.Canonical) :
    a.canonicalize = a :=
  Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_canonicalize a) ha
    (Goldilocks.toNat_canonicalize a)

private theorem fp5_canonicalize_of_canonical {a : Fp5} (ha : a.Canonical) :
    a.canonicalize = a := by
  unfold Fp5.canonicalize
  cases a with | mk c0 c1 c2 c3 c4 =>
    dsimp only
    rw [gl_canonicalize_of_canonical ha.1, gl_canonicalize_of_canonical ha.2.1,
      gl_canonicalize_of_canonical ha.2.2.1, gl_canonicalize_of_canonical ha.2.2.2.1,
      gl_canonicalize_of_canonical ha.2.2.2.2]

private theorem fp5_ofBase_zero : Fp5.ofBase Goldilocks.zero = Fp5.zero := by
  apply Fp5.ext_of_toNat (Fp5.canonical_ofBase _) Fp5.canonical_zero
  · unfold Fp5.ofBase Fp5.zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
  · rfl
  · rfl
  · rfl
  · rfl

private theorem fp5_ofBase_add (a b : Goldilocks) :
    Fp5.ofBase (Goldilocks.add a b) = Fp5.add (Fp5.ofBase a) (Fp5.ofBase b) := by
  apply Fp5.ext_of_toNat (Fp5.canonical_ofBase _) (Fp5.canonical_add _ _)
  · unfold Fp5.ofBase Fp5.add; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_add, Goldilocks.toNat_add,
      Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]
  · unfold Fp5.ofBase Fp5.add; dsimp only; rw [Goldilocks.toNat_add]; rfl
  · unfold Fp5.ofBase Fp5.add; dsimp only; rw [Goldilocks.toNat_add]; rfl
  · unfold Fp5.ofBase Fp5.add; dsimp only; rw [Goldilocks.toNat_add]; rfl
  · unfold Fp5.ofBase Fp5.add; dsimp only; rw [Goldilocks.toNat_add]; rfl

private theorem fp5_ofBase_mul_ofBase (a b : Goldilocks) :
    Fp5.ofBase (Goldilocks.mul a b) = Fp5.mul (Fp5.ofBase a) (Fp5.ofBase b) := by
  rw [Fp5.ofBase_mul]
  apply Fp5.ext_of_toNat (Fp5.canonical_ofBase _) (Fp5.canonical_mulBase _ _)
  · unfold Fp5.ofBase Fp5.mulBase; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_canonicalize]
  · unfold Fp5.ofBase Fp5.mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero]; rfl
  · unfold Fp5.ofBase Fp5.mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero]; rfl
  · unfold Fp5.ofBase Fp5.mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero]; rfl
  · unfold Fp5.ofBase Fp5.mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero]; rfl

/-! ## Polynomial Evaluation & Algebra Soundness -/

theorem evalHorner_canonical (coeffs : List Goldilocks) (x : Goldilocks) :
    (evalHorner coeffs x).Canonical := by
  cases coeffs with
  | nil => exact Goldilocks.canonical_zero
  | cons _ _ => exact Goldilocks.canonical_add _ _

theorem evalMixedHorner_canonical (coeffs : List Goldilocks) (x : Fp5) :
    (evalMixedHorner coeffs x).Canonical := by
  cases coeffs with
  | nil => exact Fp5.canonical_zero
  | cons _ _ => exact Fp5.canonical_add _ _

theorem evalHornerFp5_canonical (coeffs : List Fp5) (x : Fp5) :
    (evalHornerFp5 coeffs x).Canonical := by
  cases coeffs with
  | nil => exact Fp5.canonical_zero
  | cons _ _ => exact Fp5.canonical_add _ _

private theorem evalPolySumFrom_succ (x k : Nat) (cs : List Nat) :
    evalPolySumFrom x (k + 1) cs = (x * evalPolySumFrom x k cs) % Goldilocks.modulus := by
  induction cs generalizing k with
  | nil =>
    unfold evalPolySumFrom
    rw [Nat.mul_zero, Nat.zero_mod]
  | cons c rest ih =>
    unfold evalPolySumFrom
    rw [ih (k + 1), Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod_mod]
    have hpow : c * x ^ (k + 1) = x * (c * x ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (c * x ^ k) x]
    rw [hpow]

theorem evalPolySpec_eq_direct (cs : List Nat) (x : Nat) :
    evalPolySpec cs x = evalPolyDirect cs x := by
  unfold evalPolyDirect
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold evalPolySpec evalPolySumFrom
    rw [ih, evalPolySumFrom_succ, Nat.pow_zero, Nat.mul_one, Nat.add_mod_mod]

theorem evalHorner_toNat_spec (coeffs : List Goldilocks) (x : Goldilocks) :
    (evalHorner coeffs x).toNat = evalPolySpec (coeffs.map Goldilocks.toNat) x.toNat := by
  induction coeffs with
  | nil => exact Goldilocks.toNat_zero
  | cons c rest ih =>
    simp only [evalHorner, List.map_cons, evalPolySpec]
    rw [Goldilocks.toNat_add, Goldilocks.toNat_mul, ih, Nat.add_mod_mod]

theorem evalHorner_toNat (coeffs : List Goldilocks) (x : Goldilocks) :
    (evalHorner coeffs x).toNat = evalPolyDirect (coeffs.map Goldilocks.toNat) x.toNat := by
  rw [evalHorner_toNat_spec, evalPolySpec_eq_direct]

private theorem evalHorner_map_canonicalize (cs : List Goldilocks) (x : Goldilocks) :
    evalHorner (cs.map Goldilocks.canonicalize) x = evalHorner cs x := by
  apply Goldilocks.eq_of_toNat_eq (evalHorner_canonical _ _) (evalHorner_canonical _ _)
  rw [evalHorner_toNat_spec, evalHorner_toNat_spec, List.map_map]
  have hcomp : Goldilocks.toNat ∘ Goldilocks.canonicalize = Goldilocks.toNat :=
    funext Goldilocks.toNat_canonicalize
  rw [hcomp]

theorem evalHorner_add (a b : List Goldilocks) (x : Goldilocks) :
    evalHorner (polyAdd a b) x = Goldilocks.add (evalHorner a x) (evalHorner b x) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      unfold polyAdd evalHorner
      rw [Goldilocks.zero_add, gl_canonicalize_of_canonical Goldilocks.canonical_zero]
      rfl
    | cons d ds =>
      unfold polyAdd
      rw [evalHorner_map_canonicalize, evalHorner, Goldilocks.zero_add,
        gl_canonicalize_of_canonical (evalHorner_canonical _ _)]
  | cons c cs ih =>
    cases b with
    | nil =>
      unfold polyAdd
      rw [evalHorner_map_canonicalize, evalHorner, Goldilocks.add_zero,
        gl_canonicalize_of_canonical (evalHorner_canonical _ _)]
    | cons d ds =>
      simp only [polyAdd, evalHorner]
      rw [ih ds, Goldilocks.mul_add]
      rw [Goldilocks.add_assoc c d, ← Goldilocks.add_assoc d,
        Goldilocks.add_comm d (Goldilocks.mul x (evalHorner cs x)),
        Goldilocks.add_assoc (Goldilocks.mul x (evalHorner cs x)),
        ← Goldilocks.add_assoc c]

theorem evalHorner_scale (s : Goldilocks) (a : List Goldilocks) (x : Goldilocks) :
    evalHorner (polyScale s a) x = Goldilocks.mul s (evalHorner a x) := by
  induction a with
  | nil =>
    unfold polyScale evalHorner
    exact (Goldilocks.mul_zero s).symm
  | cons c cs ih =>
    simp only [polyScale, List.map_cons, evalHorner]
    unfold polyScale at ih
    rw [ih, Goldilocks.mul_add, ← Goldilocks.mul_assoc, Goldilocks.mul_comm x s,
      Goldilocks.mul_assoc]

theorem evalHorner_mul (a b : List Goldilocks) (x : Goldilocks) :
    evalHorner (polyMul a b) x = Goldilocks.mul (evalHorner a x) (evalHorner b x) := by
  induction a with
  | nil =>
    unfold polyMul evalHorner
    exact (Goldilocks.zero_mul _).symm
  | cons c cs ih =>
    simp only [polyMul, evalHorner]
    rw [evalHorner_add, evalHorner_scale, evalHorner, ih, Goldilocks.zero_add,
      gl_canonicalize_of_canonical (Goldilocks.canonical_mul _ _),
      Goldilocks.add_mul, Goldilocks.mul_assoc]

theorem evalMixedHorner_embed (coeffs : List Goldilocks) (b : Goldilocks) :
    evalMixedHorner coeffs (Fp5.ofBase b) = Fp5.ofBase (evalHorner coeffs b) := by
  induction coeffs with
  | nil =>
    unfold evalMixedHorner evalHorner
    exact fp5_ofBase_zero.symm
  | cons c rest ih =>
    simp only [evalMixedHorner, evalHorner]
    rw [ih, ← fp5_ofBase_mul_ofBase, ← fp5_ofBase_add]

/-! ## `O(n)` Montgomery Batch Inversion (`Goldilocks`) -/

private theorem isZeroGL_eq_true_iff (x : Goldilocks) :
    isZeroGL x = true ↔ x.toNat = 0 := by
  unfold isZeroGL
  rw [beq_iff_eq]
  constructor
  · intro h
    rw [← Goldilocks.toNat_canonicalize x,
      Goldilocks.toNat_eq_val_of_canonical (Goldilocks.canonical_canonicalize x), h]
    rfl
  · intro h
    apply UInt64.toNat_inj.mp
    rw [← Goldilocks.toNat_eq_val_of_canonical (Goldilocks.canonical_canonicalize x),
      Goldilocks.toNat_canonicalize, h]
    rfl

private theorem batchInvAux_spec (acc : Goldilocks) (hacc : acc.toNat ≠ 0)
    (xs : List Goldilocks) :
    let res := batchInvAux acc xs
    res.1.length = xs.length ∧
    (∀ y ∈ res.1, y.Canonical) ∧
    res.2.Canonical ∧
    Goldilocks.mul acc res.2 = Goldilocks.one ∧
    (∀ (i : Nat) (hi : i < xs.length) (hr : i < res.1.length),
      if xs[i].toNat ≠ 0 then
        Goldilocks.mul xs[i] res.1[i] = Goldilocks.one
      else
        res.1[i] = Goldilocks.zero) := by
  induction xs generalizing acc with
  | nil =>
    unfold batchInvAux
    dsimp only
    refine ⟨rfl, (fun _ h => nomatch h), Goldilocks.canonical_inv acc,
      Goldilocks.mul_inv_cancel hacc, (fun _ hi => nomatch hi)⟩
  | cons x rest ih =>
    unfold batchInvAux
    cases hz : isZeroGL x with
    | true =>
      simp only [↓reduceIte]
      have hx0 : x.toNat = 0 := (isZeroGL_eq_true_iff x).mp hz
      obtain ⟨hlen, hcan, hcanInv, hmulAcc, hall⟩ := ih acc hacc
      refine ⟨by simp [hlen], ?_, hcanInv, hmulAcc, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact Goldilocks.canonical_zero
        · exact hcan y hmem
      · intro i hi hr
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, hx0, ne_eq, not_true_eq_false, ↓reduceIte]
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hall j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hr)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hxNe : x.toNat ≠ 0 := fun h0 => by
        have ht := (isZeroGL_eq_true_iff x).mpr h0
        rw [hz] at ht; cases ht
      have hacc' : (Goldilocks.mul acc x).toNat ≠ 0 := by
        intro h0
        rcases (Goldilocks.mul_eq_zero_iff acc x).mp h0 with h | h
        · exact hacc h
        · exact hxNe h
      obtain ⟨hlen, hcan, _, hmulAcc', hall⟩ := ih (Goldilocks.mul acc x) hacc'
      have hinvX : Goldilocks.mul x
          (Goldilocks.mul (batchInvAux (Goldilocks.mul acc x) rest).2 acc) = Goldilocks.one := by
        rw [Goldilocks.mul_comm (batchInvAux (Goldilocks.mul acc x) rest).2 acc,
          ← Goldilocks.mul_assoc, Goldilocks.mul_comm x acc]
        exact hmulAcc'
      have hinvAcc : Goldilocks.mul acc
          (Goldilocks.mul (batchInvAux (Goldilocks.mul acc x) rest).2 x) = Goldilocks.one := by
        rw [Goldilocks.mul_comm (batchInvAux (Goldilocks.mul acc x) rest).2 x,
          ← Goldilocks.mul_assoc]
        exact hmulAcc'
      refine ⟨by simp [hlen], ?_, Goldilocks.canonical_mul _ _, hinvAcc, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact Goldilocks.canonical_mul _ _
        · exact hcan y hmem
      · intro i hi hr
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [ite_eq_left hxNe]
          exact hinvX
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hall j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hr)

theorem batchInv_length (xs : List Goldilocks) :
    (batchInv xs).length = xs.length :=
  (batchInvAux_spec Goldilocks.one (by decide) xs).1

theorem batchInv_canonical (xs : List Goldilocks) :
    ∀ y ∈ batchInv xs, y.Canonical :=
  (batchInvAux_spec Goldilocks.one (by decide) xs).2.1

theorem batchInv_spec (xs : List Goldilocks) (i : Nat) (hi : i < xs.length) :
    let y := (batchInv xs)[i]'(by rw [batchInv_length]; exact hi)
    if xs[i].toNat ≠ 0 then
      (Goldilocks.mul xs[i] y).toNat = 1
    else
      y = Goldilocks.zero := by
  dsimp only
  unfold batchInv
  have hspec := batchInvAux_spec Goldilocks.one (by decide) xs
  have h := hspec.2.2.2.2 i hi (by rw [hspec.1]; exact hi)
  by_cases hnz : xs[i].toNat ≠ 0
  · rw [ite_eq_left hnz] at h ⊢
    rw [h]; rfl
  · rw [ite_eq_right hnz] at h ⊢
    exact h

/-! ## `O(n)` Montgomery Batch Inversion (`Fp5`) -/

instance (x : Fp5) : Decidable x.IsNonZero := by
  unfold Fp5.IsNonZero
  infer_instance

private theorem isZeroFp5_eq_true_iff (x : Fp5) :
    isZeroFp5 x = true ↔ ¬ x.IsNonZero := by
  unfold isZeroFp5 Fp5.IsNonZero
  simp only [Bool.and_eq_true, isZeroGL_eq_true_iff]
  constructor
  · intro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ hnz
    rcases hnz with h | h | h | h | h <;> contradiction
  · intro hnot
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact Decidable.byContradiction fun h => hnot (.inl h)
    · exact Decidable.byContradiction fun h => hnot (.inr (.inl h))
    · exact Decidable.byContradiction fun h => hnot (.inr (.inr (.inl h)))
    · exact Decidable.byContradiction fun h => hnot (.inr (.inr (.inr (.inl h))))
    · exact Decidable.byContradiction fun h => hnot (.inr (.inr (.inr (.inr h))))

private theorem fp5_norm_zero_toNat : (Fp5.norm Fp5.zero).toNat = 0 := by
  have h := Fp5.mul_frobeniusChain_eq_ofBase Fp5.zero
  rw [Fp5.zero_mul] at h
  have h0 := congrArg (fun a => a.c0.toNat) h
  unfold Fp5.zero Fp5.ofBase at h0
  dsimp only at h0
  rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_zero] at h0
  exact h0.symm

private theorem fp5_mul_isNonZero {a b : Fp5} (ha : a.IsNonZero) (hb : b.IsNonZero) :
    (Fp5.mul a b).IsNonZero := by
  have hna := Fp5.norm_ne_zero ha
  have hnb := Fp5.norm_ne_zero hb
  have hnab : (Fp5.norm (Fp5.mul a b)).toNat ≠ 0 := by
    rw [Fp5.norm_mul]
    intro h0
    rcases (Goldilocks.mul_eq_zero_iff _ _).mp h0 with h | h
    · exact hna h
    · exact hnb h
  apply Decidable.byContradiction
  intro hnot
  have hz : Fp5.mul a b = Fp5.zero := by
    have ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ :
        ((((Fp5.mul a b).c0.toNat = 0 ∧ (Fp5.mul a b).c1.toNat = 0) ∧
          (Fp5.mul a b).c2.toNat = 0) ∧ (Fp5.mul a b).c3.toNat = 0) ∧
          (Fp5.mul a b).c4.toNat = 0 := by
      have ht := (isZeroFp5_eq_true_iff (Fp5.mul a b)).mpr hnot
      unfold isZeroFp5 at ht
      simp only [Bool.and_eq_true, isZeroGL_eq_true_iff] at ht
      exact ht
    exact Fp5.ext_of_toNat (Fp5.canonical_mul a b) Fp5.canonical_zero h0 h1 h2 h3 h4
  rw [hz, fp5_norm_zero_toNat] at hnab
  exact hnab rfl

private theorem fp5_one_isNonZero : Fp5.one.IsNonZero :=
  .inl (by unfold Fp5.one; decide)

private theorem batchInvFp5Aux_spec (acc : Fp5) (hacc : acc.IsNonZero) (xs : List Fp5) :
    let res := batchInvFp5Aux acc xs
    res.1.length = xs.length ∧
    (∀ y ∈ res.1, y.Canonical) ∧
    res.2.Canonical ∧
    Fp5.mul acc res.2 = Fp5.one ∧
    (∀ (i : Nat) (hi : i < xs.length) (hr : i < res.1.length),
      if xs[i].IsNonZero then
        Fp5.mul xs[i] res.1[i] = Fp5.one
      else
        res.1[i] = Fp5.zero) := by
  induction xs generalizing acc with
  | nil =>
    unfold batchInvFp5Aux
    dsimp only
    refine ⟨rfl, (fun _ h => nomatch h), Fp5.canonical_inv acc,
      Fp5.mul_inv_cancel hacc, (fun _ hi => nomatch hi)⟩
  | cons x rest ih =>
    unfold batchInvFp5Aux
    cases hz : isZeroFp5 x with
    | true =>
      simp only [↓reduceIte]
      have hx0 : ¬ x.IsNonZero := (isZeroFp5_eq_true_iff x).mp hz
      obtain ⟨hlen, hcan, hcanInv, hmulAcc, hall⟩ := ih acc hacc
      refine ⟨by simp [hlen], ?_, hcanInv, hmulAcc, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact Fp5.canonical_zero
        · exact hcan y hmem
      · intro i hi hr
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [ite_eq_right hx0]
          trivial
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hall j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hr)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hxNe : x.IsNonZero := Decidable.byContradiction fun h => by
        have ht := (isZeroFp5_eq_true_iff x).mpr h
        rw [ht] at hz; exact Bool.noConfusion hz
      have hacc' : (Fp5.mul acc x).IsNonZero := fp5_mul_isNonZero hacc hxNe
      obtain ⟨hlen, hcan, _, hmulAcc', hall⟩ := ih (Fp5.mul acc x) hacc'
      have hinvX : Fp5.mul x (Fp5.mul (batchInvFp5Aux (Fp5.mul acc x) rest).2 acc) = Fp5.one := by
        rw [Fp5.mul_comm (batchInvFp5Aux (Fp5.mul acc x) rest).2 acc,
          ← Fp5.mul_assoc, Fp5.mul_comm x acc]
        exact hmulAcc'
      have hinvAcc : Fp5.mul acc (Fp5.mul (batchInvFp5Aux (Fp5.mul acc x) rest).2 x) =
          Fp5.one := by
        rw [Fp5.mul_comm (batchInvFp5Aux (Fp5.mul acc x) rest).2 x, ← Fp5.mul_assoc]
        exact hmulAcc'
      refine ⟨by simp [hlen], ?_, Fp5.canonical_mul _ _, hinvAcc, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact Fp5.canonical_mul _ _
        · exact hcan y hmem
      · intro i hi hr
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [ite_eq_left hxNe]
          exact hinvX
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hall j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hr)

theorem batchInvFp5_length (xs : List Fp5) :
    (batchInvFp5 xs).length = xs.length :=
  (batchInvFp5Aux_spec Fp5.one fp5_one_isNonZero xs).1

theorem batchInvFp5_canonical (xs : List Fp5) :
    ∀ y ∈ batchInvFp5 xs, y.Canonical :=
  (batchInvFp5Aux_spec Fp5.one fp5_one_isNonZero xs).2.1

theorem batchInvFp5_spec (xs : List Fp5) (i : Nat) (hi : i < xs.length) :
    let y := (batchInvFp5 xs)[i]'(by rw [batchInvFp5_length]; exact hi)
    if xs[i].IsNonZero then
      Fp5.mul xs[i] y = Fp5.one
    else
      y = Fp5.zero := by
  dsimp only
  unfold batchInvFp5
  have hspec := batchInvFp5Aux_spec Fp5.one fp5_one_isNonZero xs
  exact hspec.2.2.2.2 i hi (by rw [hspec.1]; exact hi)

/-! ## Radix-2 FRI Folding Soundness -/

theorem inv2Goldilocks_canonical : inv2Goldilocks.Canonical := by
  unfold inv2Goldilocks Goldilocks.Canonical
  decide

theorem inv2Goldilocks_spec : (Goldilocks.mul ⟨2⟩ inv2Goldilocks).toNat = 1 := by
  rw [Goldilocks.toNat_mul]
  decide

private theorem mul_two_inv2 : Goldilocks.mul ⟨2⟩ inv2Goldilocks = Goldilocks.one :=
  Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_mul _ _) Goldilocks.canonical_one
    inv2Goldilocks_spec

theorem friFoldPair_canonical (fx fnegx inv2x alpha : Fp5) :
    (friFoldPair fx fnegx inv2x alpha).Canonical :=
  Fp5.canonical_add _ _

theorem friFoldLayer_length (pairs : List (Fp5 × Fp5 × Fp5)) (alpha : Fp5) :
    (friFoldLayer pairs alpha).length = pairs.length := by
  unfold friFoldLayer
  exact List.length_map _

theorem friFoldLayer_canonical (pairs : List (Fp5 × Fp5 × Fp5)) (alpha : Fp5) :
    ∀ y ∈ friFoldLayer pairs alpha, y.Canonical := by
  unfold friFoldLayer
  intro y hy
  obtain ⟨⟨fx, fnegx, inv2x⟩, -, rfl⟩ := List.mem_map.mp hy
  exact friFoldPair_canonical fx fnegx inv2x alpha

private theorem gl_add_sub_cancel (a b : Goldilocks) :
    Goldilocks.add (Goldilocks.add a b) (Goldilocks.sub a b) = Goldilocks.mul ⟨2⟩ a := by
  apply Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_add _ _) (Goldilocks.canonical_mul _ _)
  rw [Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_sub, Goldilocks.toNat_mul,
    ← Nat.add_mod]
  have ha := Goldilocks.toNat_lt a
  have hb := Goldilocks.toNat_lt b
  have h2 : (⟨2⟩ : Goldilocks).toNat = 2 := rfl
  rw [h2]
  have hrew : a.toNat + b.toNat + (a.toNat + Goldilocks.modulus - b.toNat) =
      2 * a.toNat + Goldilocks.modulus := by omega
  rw [hrew, Nat.add_mod_right]

private theorem gl_sub_sub_cancel (a b : Goldilocks) :
    Goldilocks.sub (Goldilocks.add a b) (Goldilocks.sub a b) = Goldilocks.mul ⟨2⟩ b := by
  apply Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_sub _ _) (Goldilocks.canonical_mul _ _)
  rw [Goldilocks.toNat_sub, Goldilocks.toNat_add, Goldilocks.toNat_sub, Goldilocks.toNat_mul]
  have ha := Goldilocks.toNat_lt a
  have hb := Goldilocks.toNat_lt b
  have h2 : (⟨2⟩ : Goldilocks).toNat = 2 := rfl
  rw [h2]
  dsimp only [Goldilocks.modulus, goldilocksMod] at ha hb ⊢
  omega

private theorem fp5_add_sub_cancel (a b : Fp5) :
    Fp5.add (Fp5.add a b) (Fp5.sub a b) = Fp5.mulBase ⟨2⟩ a := by
  unfold Fp5.add Fp5.sub Fp5.mulBase
  simp only [gl_add_sub_cancel]

private theorem fp5_sub_sub_cancel (a b : Fp5) :
    Fp5.sub (Fp5.add a b) (Fp5.sub a b) = Fp5.mulBase ⟨2⟩ b := by
  unfold Fp5.add Fp5.sub Fp5.mulBase
  simp only [gl_sub_sub_cancel]

/-- **Algebraic FRI degree-halving theorem**: for canonical `even`, `odd`, and `inv2x = (2x)⁻¹`,
folding `(even + x·odd, even - x·odd)` at challenge `α` recovers `even + α·odd` exactly. -/
theorem friFoldPair_correct {even odd x inv2x alpha : Fp5}
    (heven : even.Canonical) (hodd : odd.Canonical)
    (hinv : Fp5.mul (Fp5.mul (Fp5.ofBase ⟨2⟩) x) inv2x = Fp5.one) :
    friFoldPair (Fp5.add even (Fp5.mul x odd)) (Fp5.sub even (Fp5.mul x odd)) inv2x alpha =
      Fp5.add even (Fp5.mul alpha odd) := by
  unfold friFoldPair
  dsimp only
  rw [fp5_add_sub_cancel, fp5_sub_sub_cancel, Fp5.mulBase_mulBase, Goldilocks.mul_comm,
    mul_two_inv2, Fp5.mulBase_one, fp5_canonicalize_of_canonical heven]
  have hoddTerm : Fp5.mul (Fp5.mulBase ⟨2⟩ (Fp5.mul x odd)) inv2x = odd := by
    rw [← Fp5.ofBase_mul, ← Fp5.mul_assoc (Fp5.ofBase ⟨2⟩) x odd,
      Fp5.mul_assoc (Fp5.mul (Fp5.ofBase ⟨2⟩) x) odd inv2x,
      Fp5.mul_comm odd inv2x, ← Fp5.mul_assoc, hinv, Fp5.one_mul,
      fp5_canonicalize_of_canonical hodd]
  rw [hoddTerm]

end IxMP.Poly.StarkPoly

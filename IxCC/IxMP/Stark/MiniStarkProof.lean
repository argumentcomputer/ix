import IxMP.Stark.MiniStark
import IxMP.Field.CosetNttProof
import IxMP.Stark.FriVerifierProof

/-!
# End-to-End Correctness Proofs for the Goldilocks Mini-STARK (`IxMP.Stark.MiniStarkProof`)

Proves algebraic soundness, end-to-end completeness, and cryptographic binding for the
Mini-STARK prover and verifier in `IxMP.Stark.MiniStark`:

- **Synthetic division over `Fp5`**:
  * `syntheticDivFp5_length`, `syntheticDivFp5_canonical`
  * `syntheticDivFp5_spec`: exact Bezout/Factor identity
    `P(x) - P(z) = (x - z) · Q(x)` over `GF(p^5)`.
- **Coset domain & DEEP quotient codeword**:
  * `cosetPoints_length`, `cosetPoints_getElem`
  * `deepQuotientLayer_length`, `deepQuotientLayer_canonical`
  * `deepQuotientLayer_spec`: `(x_i - z) · Q_i = traceLde[i] - y_z` via `batchInvFp5_spec`.
  * `deepQuotientLayer_eq_evalSyntheticDiv`: grand unification bridging `lowDegreeExtend`,
    `lde_eq_evalHorner`, `syntheticDivFp5_spec`, and `deepQuotientLayer_spec`.
- **End-to-end Mini-STARK completeness**:
  * `miniStarkProve_verify_true`: honest proof passes `miniStarkVerify`.
- **End-to-end cryptographic trace binding**:
  * `miniStarkVerify_trace_binding`: any accepted proof whose opened trace value disagrees
    with the honestly committed `traceLde` yields an explicit Poseidon2 `IsCollision p`.
-/

set_option autoImplicit false

namespace IxMP.Stark.MiniStark

open IxMP.Field IxMP.Field.CosetNtt IxMP.Hash.Poseidon2 IxMP.Hash.Merkle
  IxMP.Poly.StarkPoly IxMP.Stark.Fri

/-! ## Purely Algebraic `Fp5` Ring Helpers -/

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

private theorem fp5_eq_neg_of_add_eq_zero {a b : Fp5} (hb : b.Canonical)
    (h : Fp5.add a b = Fp5.zero) : b = Fp5.neg a := by
  calc b
    _ = Fp5.canonicalize b := (fp5_canonicalize_of_canonical hb).symm
    _ = Fp5.add Fp5.zero b := (Fp5.zero_add b).symm
    _ = Fp5.add (Fp5.add (Fp5.neg a) a) b := by
      rw [Fp5.add_comm (Fp5.neg a), Fp5.add_neg_cancel]
    _ = Fp5.add (Fp5.neg a) (Fp5.add a b) := Fp5.add_assoc _ _ _
    _ = Fp5.add (Fp5.neg a) Fp5.zero := by rw [h]
    _ = Fp5.canonicalize (Fp5.neg a) := Fp5.add_zero _
    _ = Fp5.neg a := fp5_canonicalize_of_canonical (Fp5.canonical_neg a)

private theorem fp5_mul_neg (a b : Fp5) :
    Fp5.mul a (Fp5.neg b) = Fp5.neg (Fp5.mul a b) := by
  apply fp5_eq_neg_of_add_eq_zero (Fp5.canonical_mul _ _)
  rw [← Fp5.mul_add, Fp5.add_neg_cancel, Fp5.mul_zero]

private theorem fp5_neg_mul (a b : Fp5) :
    Fp5.mul (Fp5.neg a) b = Fp5.neg (Fp5.mul a b) := by
  rw [Fp5.mul_comm, fp5_mul_neg, Fp5.mul_comm]

private theorem fp5_mul_sub (a b c : Fp5) :
    Fp5.mul a (Fp5.sub b c) = Fp5.sub (Fp5.mul a b) (Fp5.mul a c) := by
  rw [Fp5.sub_eq_add_neg, Fp5.mul_add, fp5_mul_neg, ← Fp5.sub_eq_add_neg]

private theorem fp5_sub_mul (a b c : Fp5) :
    Fp5.mul (Fp5.sub a b) c = Fp5.sub (Fp5.mul a c) (Fp5.mul b c) := by
  rw [Fp5.sub_eq_add_neg, Fp5.add_mul, fp5_neg_mul, ← Fp5.sub_eq_add_neg]

private theorem fp5_neg_add (a b : Fp5) :
    Fp5.neg (Fp5.add a b) = Fp5.add (Fp5.neg a) (Fp5.neg b) := by
  symm
  apply fp5_eq_neg_of_add_eq_zero (Fp5.canonical_add _ _)
  rw [Fp5.add_assoc, ← Fp5.add_assoc b, Fp5.add_comm b (Fp5.neg a),
    Fp5.add_assoc (Fp5.neg a), Fp5.add_neg_cancel, Fp5.add_zero,
    fp5_canonicalize_of_canonical (Fp5.canonical_neg a), Fp5.add_neg_cancel]

private theorem fp5_sub_add_left_cancel (c a b : Fp5) :
    Fp5.sub (Fp5.add c a) (Fp5.add c b) = Fp5.sub a b := by
  rw [Fp5.sub_eq_add_neg, fp5_neg_add, Fp5.add_assoc c a, ← Fp5.add_assoc a,
    Fp5.add_comm a (Fp5.neg c), ← Fp5.add_assoc c, ← Fp5.add_assoc c, Fp5.add_neg_cancel,
    Fp5.add_assoc Fp5.zero, Fp5.zero_add,
    fp5_canonicalize_of_canonical (Fp5.canonical_add _ _), ← Fp5.sub_eq_add_neg]

private theorem fp5_sub_add_sub_cancel (a b c : Fp5) :
    Fp5.add (Fp5.sub b c) (Fp5.sub a b) = Fp5.sub a c := by
  rw [Fp5.sub_eq_add_neg, Fp5.sub_eq_add_neg, Fp5.add_comm (Fp5.add b (Fp5.neg c)),
    Fp5.add_assoc a (Fp5.neg b), ← Fp5.add_assoc (Fp5.neg b), Fp5.add_comm (Fp5.neg b) b,
    Fp5.add_neg_cancel, Fp5.zero_add, fp5_canonicalize_of_canonical (Fp5.canonical_neg c),
    ← Fp5.sub_eq_add_neg]

/-! ## Synthetic Division Soundness (`syntheticDivFp5_spec`) -/

theorem syntheticDivFp5Aux_fst (coeffs : List Fp5) (z : Fp5) :
    (syntheticDivFp5Aux coeffs z).1 = evalHornerFp5 coeffs z := by
  induction coeffs with
  | nil => rfl
  | cons _ rest ih => unfold syntheticDivFp5Aux evalHornerFp5; dsimp only; rw [ih]

theorem syntheticDivFp5_length (coeffs : List Fp5) (z : Fp5) :
    (syntheticDivFp5 coeffs z).length = coeffs.length := by
  induction coeffs with
  | nil => rfl
  | cons _ _ ih =>
    unfold syntheticDivFp5 syntheticDivFp5Aux; dsimp only
    rw [List.length_cons]; exact congrArg Nat.succ ih

theorem syntheticDivFp5_canonical (coeffs : List Fp5) (z : Fp5) :
    ∀ v ∈ syntheticDivFp5 coeffs z, v.Canonical := by
  induction coeffs with
  | nil => intro _ h; exact nomatch h
  | cons _ rest ih =>
    intro v hv
    unfold syntheticDivFp5 syntheticDivFp5Aux at hv; dsimp only at hv
    rcases List.mem_cons.mp hv with rfl | hmem
    · rw [syntheticDivFp5Aux_fst]; exact evalHornerFp5_canonical rest z
    · exact ih v hmem

/-- **Exact DEEP synthetic division (Factor Theorem over `GF(p^5)`)**: for any polynomial
`coeffs` and any points `z, x ∈ Fp5`, `P(x) - P(z) = (x - z) · Q(x)` where
`Q = syntheticDivFp5 coeffs z`. -/
theorem syntheticDivFp5_spec (coeffs : List Fp5) (z x : Fp5) :
    Fp5.sub (evalHornerFp5 coeffs x) (evalHornerFp5 coeffs z) =
      Fp5.mul (Fp5.sub x z) (evalHornerFp5 (syntheticDivFp5 coeffs z) x) := by
  induction coeffs with
  | nil =>
    unfold evalHornerFp5 syntheticDivFp5 syntheticDivFp5Aux; dsimp only
    rw [Fp5.sub_eq_add_neg, Fp5.add_neg_cancel, Fp5.mul_zero]
  | cons _ rest ih =>
    unfold syntheticDivFp5 syntheticDivFp5Aux; dsimp only
    rw [syntheticDivFp5Aux_fst rest z]
    unfold evalHornerFp5
    rw [fp5_sub_add_left_cancel, Fp5.mul_add]
    have hmul : Fp5.mul (Fp5.sub x z)
        (Fp5.mul x (evalHornerFp5 (syntheticDivFp5 rest z) x)) =
        Fp5.sub (Fp5.mul x (evalHornerFp5 rest x)) (Fp5.mul x (evalHornerFp5 rest z)) := by
      rw [← Fp5.mul_assoc, Fp5.mul_comm (Fp5.sub x z) x, Fp5.mul_assoc, ← ih, fp5_mul_sub]
    unfold syntheticDivFp5 at hmul
    rw [hmul, fp5_sub_mul, fp5_sub_add_sub_cancel]

/-! ## Coset Domain Points (`cosetPoints`) -/

theorem cosetPointsLoop_length (ω : Goldilocks) :
    ∀ (n : Nat) (cur : Goldilocks), (cosetPointsLoop ω n cur).length = n
  | 0, _ => rfl
  | n + 1, cur => by
    unfold cosetPointsLoop
    rw [List.length_cons, cosetPointsLoop_length ω n (Goldilocks.mul cur ω)]

theorem cosetPoints_length (n : Nat) (g ω : Goldilocks) :
    (cosetPoints n g ω).length = n :=
  cosetPointsLoop_length ω n g.canonicalize

private theorem cosetPointsLoop_getElem (ω : Goldilocks) :
    ∀ (n : Nat) (cur : Goldilocks), cur.Canonical →
      ∀ (i : Nat) (hi : i < n),
        (cosetPointsLoop ω n cur)[i]'(by rw [cosetPointsLoop_length]; exact hi) =
          Goldilocks.mul cur (Goldilocks.pow ω i)
  | 0, _, _, _, hi => by omega
  | n + 1, cur, hcur, 0, _ => by
    unfold cosetPointsLoop
    simp only [List.getElem_cons_zero]
    apply Goldilocks.eq_of_toNat_eq hcur (Goldilocks.canonical_mul _ _)
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_pow, Nat.pow_zero,
      Nat.mod_eq_of_lt (by decide : 1 < Goldilocks.modulus), Nat.mul_one,
      Nat.mod_eq_of_lt (Goldilocks.toNat_lt cur)]
  | n + 1, cur, _, i + 1, hi => by
    unfold cosetPointsLoop
    simp only [List.getElem_cons_succ]
    have hlt : i < n := Nat.lt_of_succ_lt_succ hi
    rw [cosetPointsLoop_getElem ω n (Goldilocks.mul cur ω) (Goldilocks.canonical_mul cur ω) i hlt]
    apply Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_mul _ _) (Goldilocks.canonical_mul _ _)
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_pow, Goldilocks.toNat_pow]
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_mod_mod, Nat.mul_assoc, ← Nat.pow_succ']

theorem cosetPoints_getElem (n : Nat) (g ω : Goldilocks) (i : Nat) (hi : i < n) :
    (cosetPoints n g ω)[i]'(by rw [cosetPoints_length]; exact hi) =
      Goldilocks.mul g (Goldilocks.pow ω i) := by
  unfold cosetPoints
  rw [cosetPointsLoop_getElem ω n g.canonicalize (Goldilocks.canonical_canonicalize g) i hi]
  apply Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_mul _ _) (Goldilocks.canonical_mul _ _)
  rw [Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize]

/-! ## DEEP Quotient Codeword Soundness (`deepQuotientLayer_spec`) -/

private theorem list_zipWith_length {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β), (List.zipWith f xs ys).length = min xs.length ys.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: xs, _ :: ys => by
    simp only [List.zipWith_cons_cons, List.length_cons]
    rw [list_zipWith_length f xs ys]
    omega

private theorem list_zipWith_getElem {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β) (i : Nat) (hx : i < xs.length) (hy : i < ys.length)
      (hz : i < (List.zipWith f xs ys).length),
      (List.zipWith f xs ys)[i]'hz = f (xs[i]'hx) (ys[i]'hy)
  | [], _, _, hx, _, _ => by simp at hx
  | _, [], _, _, hy, _ => by simp at hy
  | _ :: _, _ :: _, 0, _, _, _ => by simp only [List.zipWith_cons_cons, List.getElem_cons_zero]
  | _ :: xs, _ :: ys, i + 1, hx, hy, hz => by
    simp only [List.zipWith_cons_cons, List.getElem_cons_succ]
    exact list_zipWith_getElem f xs ys i (Nat.lt_of_succ_lt_succ hx)
      (Nat.lt_of_succ_lt_succ hy)
      (by simp only [List.zipWith_cons_cons, List.length_cons] at hz; omega)

theorem deepQuotientLayer_length {traceLde xs : List Goldilocks} {z yz : Fp5}
    (hlen : traceLde.length = xs.length) :
    (deepQuotientLayer traceLde xs z yz).length = traceLde.length := by
  unfold deepQuotientLayer
  dsimp only
  rw [list_zipWith_length, List.length_map, batchInvFp5_length, List.length_map, hlen, Nat.min_self]

theorem deepQuotientLayer_canonical (traceLde xs : List Goldilocks) (z yz : Fp5) :
    ∀ v ∈ deepQuotientLayer traceLde xs z yz, v.Canonical := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  unfold deepQuotientLayer at hi ⊢
  dsimp only at hi ⊢
  have hlen := list_zipWith_length Fp5.mul
    (traceLde.map fun v => Fp5.sub (Fp5.ofBase v) yz)
    (batchInvFp5 (xs.map fun x => Fp5.sub (Fp5.ofBase x) z))
  rw [list_zipWith_getElem Fp5.mul _ _ i (by omega) (by omega) hi]
  exact Fp5.canonical_mul _ _

/-- **DEEP quotient algebraic relation**: whenever `xs[i] - z ≠ 0` in `GF(p^5)`, the quotient
entry computed via `batchInvFp5` satisfies `(xs[i] - z) · Q[i] = traceLde[i] - yz`. -/
theorem deepQuotientLayer_spec {traceLde xs : List Goldilocks} {z yz : Fp5}
    (hlen : traceLde.length = xs.length) {i : Nat} (hi : i < traceLde.length)
    (hnz : (Fp5.sub (Fp5.ofBase (xs[i]'(by omega))) z).IsNonZero) :
    Fp5.mul (Fp5.sub (Fp5.ofBase (xs[i]'(by omega))) z)
      ((deepQuotientLayer traceLde xs z yz)[i]'(by rw [deepQuotientLayer_length hlen]; exact hi)) =
      Fp5.sub (Fp5.ofBase (traceLde[i]'hi)) yz := by
  have hiX : i < xs.length := by omega
  have hdenLen : (xs.map fun x => Fp5.sub (Fp5.ofBase x) z).length = xs.length := List.length_map _
  have hbi := batchInvFp5_spec (xs.map fun x => Fp5.sub (Fp5.ofBase x) z) i (by omega)
  dsimp only at hbi
  rw [List.getElem_map] at hbi
  rw [ite_eq_left hnz] at hbi
  unfold deepQuotientLayer
  dsimp only
  have hnumLen : (traceLde.map fun v => Fp5.sub (Fp5.ofBase v) yz).length = traceLde.length :=
    List.length_map _
  have hinvLen : (batchInvFp5 (xs.map fun x => Fp5.sub (Fp5.ofBase x) z)).length = xs.length := by
    rw [batchInvFp5_length, List.length_map]
  rw [list_zipWith_getElem Fp5.mul _ _ i (by omega) (by omega)
    (by rw [list_zipWith_length]; omega)]
  rw [List.getElem_map]
  rw [Fp5.mul_comm (Fp5.sub (Fp5.ofBase (traceLde[i]'hi)) yz), ← Fp5.mul_assoc, hbi, Fp5.one_mul]
  exact fp5_canonicalize_of_canonical (Fp5.canonical_sub _ _)

theorem evalMixedHorner_eq_evalHornerFp5 (coeffs : List Goldilocks) (x : Fp5) :
    evalMixedHorner coeffs x = evalHornerFp5 (coeffs.map Fp5.ofBase) x := by
  induction coeffs with
  | nil => rfl
  | cons c rest ih =>
    simp only [evalMixedHorner, List.map_cons, evalHornerFp5]
    rw [ih]

/-- **Grand Unification (LDE + Synthetic Division + DEEP Batch Inversion)**: for any
Reed-Solomon LDE `traceLde = lowDegreeExtend k blowupLog g ωExt coeffs hsz` on a primitive
`2^(k + blowupLog)`-th root `ωExt` with OOD evaluation `yz = evalMixedHorner coeffs.toList z`,
every entry `j` of `deepQuotientLayer` equals the exact evaluation of the lower-degree synthetic
division quotient `syntheticDivFp5 (coeffs.toList.map Fp5.ofBase) z` at `g · ωExt^j`. -/
theorem deepQuotientLayer_eq_evalSyntheticDiv (k blowupLog : Nat) (g ωExt : Goldilocks)
    (hωExt : Ntt.IsPrimPow2Root (k + blowupLog) ωExt)
    (coeffs : Array Goldilocks) (hsz : coeffs.size = 2 ^ k) (z : Fp5)
    (j : Nat) (hj : j < 2 ^ (k + blowupLog))
    (hnz : (Fp5.sub (Fp5.ofBase (Goldilocks.mul g (Goldilocks.pow ωExt j))) z).IsNonZero) :
    let traceLde := lowDegreeExtend k blowupLog g ωExt coeffs hsz
    let xs := cosetPoints (2 ^ (k + blowupLog)) g ωExt
    let yz := evalMixedHorner coeffs.toList z
    let hlen : traceLde.toList.length = xs.length := by
      rw [Array.length_toList, lowDegreeExtend_size, cosetPoints_length]
    (deepQuotientLayer traceLde.toList xs z yz)[j]'(by
      rw [deepQuotientLayer_length hlen, Array.length_toList, lowDegreeExtend_size]; exact hj) =
      evalHornerFp5 (syntheticDivFp5 (coeffs.toList.map Fp5.ofBase) z)
        (Fp5.ofBase (Goldilocks.mul g (Goldilocks.pow ωExt j))) := by
  intro traceLde xs yz hlen
  have hjT : j < traceLde.toList.length := by
    rw [Array.length_toList, lowDegreeExtend_size]; exact hj
  have hxj : xs[j]'(by rw [cosetPoints_length]; exact hj) =
      Goldilocks.mul g (Goldilocks.pow ωExt j) :=
    cosetPoints_getElem (2 ^ (k + blowupLog)) g ωExt j hj
  have hnz' : (Fp5.sub (Fp5.ofBase (xs[j]'(by rw [cosetPoints_length]; exact hj))) z).IsNonZero :=
    by rw [hxj]; exact hnz
  have hq := deepQuotientLayer_spec (traceLde := traceLde.toList) (xs := xs) (z := z) (yz := yz)
    hlen hjT hnz'
  rw [hxj] at hq
  have hlde : traceLde.toList[j]'hjT =
      evalHorner coeffs.toList (Goldilocks.mul g (Goldilocks.pow ωExt j)) := by
    rw [Array.getElem_toList]
    exact lde_eq_evalHorner k blowupLog g ωExt hωExt coeffs hsz j
      (by rw [lowDegreeExtend_size]; exact hj)
  rw [hlde] at hq
  have hpoly : Fp5.sub (Fp5.ofBase (evalHorner coeffs.toList
        (Goldilocks.mul g (Goldilocks.pow ωExt j)))) yz =
      Fp5.mul (Fp5.sub (Fp5.ofBase (Goldilocks.mul g (Goldilocks.pow ωExt j))) z)
        (evalHornerFp5 (syntheticDivFp5 (coeffs.toList.map Fp5.ofBase) z)
          (Fp5.ofBase (Goldilocks.mul g (Goldilocks.pow ωExt j)))) := by
    rw [← evalMixedHorner_embed, evalMixedHorner_eq_evalHornerFp5]
    change Fp5.sub _ (evalMixedHorner coeffs.toList z) = _
    rw [evalMixedHorner_eq_evalHornerFp5]
    exact syntheticDivFp5_spec (coeffs.toList.map Fp5.ofBase) z _
  rw [hpoly] at hq
  let d := Fp5.sub (Fp5.ofBase (Goldilocks.mul g (Goldilocks.pow ωExt j))) z
  have hmulInv := congrArg (Fp5.mul (Fp5.inv d)) hq
  rw [← Fp5.mul_assoc, ← Fp5.mul_assoc, Fp5.inv_mul_cancel hnz, Fp5.one_mul, Fp5.one_mul] at hmulInv
  have hcanL : ((deepQuotientLayer traceLde.toList xs z yz)[j]'(by
      rw [deepQuotientLayer_length hlen]; exact hjT)).Canonical :=
    deepQuotientLayer_canonical traceLde.toList xs z yz _ (List.getElem_mem _)
  have hcanR : (evalHornerFp5 (syntheticDivFp5 (coeffs.toList.map Fp5.ofBase) z)
      (Fp5.ofBase (Goldilocks.mul g (Goldilocks.pow ωExt j)))).Canonical :=
    evalHornerFp5_canonical _ _
  rw [fp5_canonicalize_of_canonical hcanL, fp5_canonicalize_of_canonical hcanR] at hmulInv
  exact hmulInv

/-! ## End-to-End Mini-STARK Completeness (`miniStarkProve_verify_true`) -/

private theorem list_getD_eq {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem list_all_zip_map {α β γ : Type} (f : α → β) (g : α → γ)
    (pred : β × γ → Bool) (xs : List α) :
    (List.zip (xs.map f) (xs.map g)).all pred = true ↔ ∀ x ∈ xs, pred (f x, g x) = true := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      ih, List.mem_cons, forall_eq_or_imp]

private theorem friOpenQuery_commit_pos (p : Params12) (tr : FsTranscript) (depth : Nat)
    (hpos : 0 < depth) (layer : List Fp5) (inv2xLayers : List (List Fp5)) (idx : Nat) :
    ∃ tailOps,
      friOpenQuery p depth (friCommit p tr depth layer inv2xLayers).1 idx =
        { valPos := layer.getD (idx % 2 ^ (depth - 1)) Fp5.zero
          valNeg := layer.getD (idx % 2 ^ (depth - 1) + 2 ^ (depth - 1)) Fp5.zero
          pathPos := openPath p depth (layer.map (hashFp5 p)) (idx % 2 ^ (depth - 1))
          pathNeg := openPath p depth (layer.map (hashFp5 p))
            (idx % 2 ^ (depth - 1) + 2 ^ (depth - 1)) } ::
        tailOps := by
  cases depth with
  | zero => omega
  | succ _ =>
    simp only [Nat.add_sub_cancel]
    unfold friCommit; dsimp only; unfold friOpenQuery; exact ⟨_, rfl⟩

/-- **End-to-end Mini-STARK completeness**: for any valid statement with `extDepth > 0`, matching
`inv2xLayers`, query indices `< 2 ^ extDepth`, and an out-of-domain challenge `z` disjoint from
the extended coset `g · H'`, `miniStarkVerify` accepts the proof generated by `miniStarkProve`. -/
theorem miniStarkProve_verify_true (p : Params12) (tr : FsTranscript)
    (stmt : StarkStatement) (trace : Array Goldilocks) (hsz : trace.size = 2 ^ stmt.k)
    (queryIdxs : List Nat)
    (hext : 0 < stmt.extDepth)
    (hinv : Inv2xLengths stmt.extDepth stmt.inv2xLayers)
    (hq : ∀ idx ∈ queryIdxs, idx < 2 ^ stmt.extDepth)
    (hnz : let proof := miniStarkProve p tr stmt trace hsz queryIdxs
           let z := (starkDeriveOod p tr stmt proof.traceRoot).1
           ∀ x ∈ cosetPoints (2 ^ stmt.extDepth) stmt.g stmt.ωExt,
             (Fp5.sub (Fp5.ofBase x) z).IsNonZero) :
    miniStarkVerify p tr stmt (miniStarkProve p tr stmt trace hsz queryIdxs) = true := by
  unfold miniStarkVerify
  have hne0 : (stmt.extDepth == 0) = false := beq_false_of_ne (by omega)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
  let coeffs := interpolateTrace stmt trace hsz
  let traceLde := lowDegreeExtend stmt.k stmt.blowupLog stmt.g stmt.ωExt coeffs
    (interpolateTrace_size stmt trace hsz)
  let traceList := traceLde.toList
  let traceLeaves := (commitTraceLde p stmt.extDepth traceList).1
  let traceRoot := (commitTraceLde p stmt.extDepth traceList).2
  let z := (starkDeriveOod p tr stmt traceRoot).1
  let trOod := (starkDeriveOod p tr stmt traceRoot).2
  let oodEval := evalMixedHorner coeffs.toList z
  let trFri := trOod.observeFp5 p oodEval
  let xs := cosetPoints (2 ^ stmt.extDepth) stmt.g stmt.ωExt
  let qLayer := deepQuotientLayer traceList xs z oodEval
  have htraceLen : traceList.length = 2 ^ stmt.extDepth := by
    exact (Array.length_toList (xs := traceLde)).trans
      (lowDegreeExtend_size stmt.k stmt.blowupLog stmt.g stmt.ωExt coeffs _)
  have hxsLen : xs.length = 2 ^ stmt.extDepth := cosetPoints_length (2 ^ stmt.extDepth) _ _
  have htxLen : traceList.length = xs.length := by rw [htraceLen, hxsLen]
  have hqLen : qLayer.length = 2 ^ stmt.extDepth := by
    rw [deepQuotientLayer_length htxLen, htraceLen]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact friProve_verify_true p trFri stmt.extDepth qLayer stmt.inv2xLayers queryIdxs
      hqLen hinv hq
  · unfold miniStarkProve friProve
    simp only [beq_iff_eq, List.length_map]
  · unfold miniStarkProve friProve
    dsimp only
    rw [list_all_zip_map]
    intro idx _
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : stmt.extDepth ≠ 0)
    have hposLt : idx % 2 ^ (stmt.extDepth - 1) < 2 ^ (stmt.extDepth - 1) :=
      Nat.mod_lt idx (Nat.two_pow_pos (stmt.extDepth - 1))
    have hposL : idx % 2 ^ (stmt.extDepth - 1) < 2 ^ stmt.extDepth := by
      rw [hd] at hposLt ⊢; simp only [Nat.succ_sub_one] at hposLt ⊢; rw [Nat.pow_succ]; omega
    have hnegL : idx % 2 ^ (stmt.extDepth - 1) + 2 ^ (stmt.extDepth - 1) <
        2 ^ stmt.extDepth := by
      rw [hd] at hposLt ⊢; simp only [Nat.succ_sub_one] at hposLt ⊢; rw [Nat.pow_succ]; omega
    obtain ⟨tailOps, hfriOp⟩ :=
      friOpenQuery_commit_pos p trFri stmt.extDepth hext qLayer stmt.inv2xLayers idx
    unfold verifyTraceQuery openTraceQuery
    dsimp only
    rw [hfriOp]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq]
    have hleavesLen : traceLeaves.length = 2 ^ stmt.extDepth := by
      unfold traceLeaves commitTraceLde; dsimp only; rw [List.length_map, htraceLen]
    have hvpAt : ∀ (j : Nat), j < 2 ^ stmt.extDepth →
        verifyPath p (hashFp5 p (Fp5.ofBase (traceList.getD j Goldilocks.zero)))
          (openPath p stmt.extDepth traceLeaves j) traceRoot = true := by
      intro j hj
      rw [list_getD_eq (by omega)]
      have h := openPath_verifyPath p stmt.extDepth traceLeaves j hleavesLen hj
      unfold traceLeaves commitTraceLde at h
      unfold traceLeaves traceRoot commitTraceLde
      dsimp only at h ⊢
      rwa [List.getElem_map] at h
    have hdeepAt : ∀ (j : Nat), j < 2 ^ stmt.extDepth →
        fp5Eq (Fp5.mul (Fp5.sub (Fp5.ofBase (Goldilocks.mul stmt.g
            (Goldilocks.pow stmt.ωExt j))) z) (qLayer.getD j Fp5.zero))
          (Fp5.sub (Fp5.ofBase (traceList.getD j Goldilocks.zero)) oodEval) = true := by
      intro j hj
      rw [fp5Eq_eq_true_iff, list_getD_eq (by omega), list_getD_eq (by omega)]
      have hxEq : xs[j]'(by rw [hxsLen]; exact hj) =
          Goldilocks.mul stmt.g (Goldilocks.pow stmt.ωExt j) :=
        cosetPoints_getElem (2 ^ stmt.extDepth) stmt.g stmt.ωExt j hj
      have hnzJ : (Fp5.sub (Fp5.ofBase (xs[j]'(by rw [hxsLen]; exact hj))) z).IsNonZero :=
        hnz _ (List.getElem_mem _)
      rw [← hxEq]
      exact deepQuotientLayer_spec htxLen (by omega) hnzJ
    refine ⟨⟨⟨⟨openPath_dirs p stmt.extDepth _ _, openPath_dirs p stmt.extDepth _ _⟩,
      ⟨hvpAt _ hposL, hvpAt _ hnegL⟩⟩, hdeepAt _ hposL⟩, hdeepAt _ hnegL⟩

/-! ## End-to-End Cryptographic Trace Binding (`miniStarkVerify_trace_binding`) -/

private theorem list_all_zip_getElem {α β : Type} {pred : α × β → Bool} :
    ∀ {xs : List α} {ys : List β} {q : Nat} (hx : q < xs.length) (hy : q < ys.length),
      (List.zip xs ys).all pred = true → pred (xs[q]'hx, ys[q]'hy) = true
  | [], _, _, hx, _, _ => by simp at hx
  | _, [], _, _, hy, _ => by simp at hy
  | _ :: _, _ :: _, 0, _, _, hall => by
    simp only [List.zip, List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    exact hall.1
  | _ :: xs, _ :: ys, q + 1, hx, hy, hall => by
    simp only [List.zip, List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    exact list_all_zip_getElem (xs := xs) (ys := ys) (Nat.lt_of_succ_lt_succ hx)
      (Nat.lt_of_succ_lt_succ hy) hall.2

private theorem traceSingleOpening_binding {p : Params12} {depth : Nat}
    {traceLde : List Goldilocks} {val : Goldilocks} {path : AuthPath} {qIdx : Nat}
    (hsz : traceLde.length = 2 ^ depth)
    (hqIdx : qIdx < 2 ^ depth)
    (hdirs : path.map Prod.fst = indexDirs depth qIdx)
    (hvp : verifyPath p (hashFp5 p (Fp5.ofBase val)) path
      (merkleRoot p depth (traceLde.map fun v => hashFp5 p (Fp5.ofBase v))) = true)
    (hne : val.toNat ≠ (traceLde.getD qIdx Goldilocks.zero).toNat) :
    ∃ a1 b1 a2 b2, IsCollision p a1 b1 a2 b2 := by
  have hfp5Ne : Fp5.ofBase val ≠ Fp5.ofBase (traceLde.getD qIdx Goldilocks.zero) := by
    intro heq
    have hc0 := congrArg (fun x => x.c0.toNat) heq
    unfold Fp5.ofBase at hc0
    dsimp only at hc0
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize] at hc0
    exact hne hc0
  by_cases hh : hashFp5 p (Fp5.ofBase val) =
      hashFp5 p (Fp5.ofBase (traceLde.getD qIdx Goldilocks.zero))
  · exact hashFp5_collision hfp5Ne hh
  · rw [list_getD_eq (by omega)] at hh
    have hleavesSz : (traceLde.map fun v => hashFp5 p (Fp5.ofBase v)).length = 2 ^ depth := by
      rw [List.length_map, hsz]
    have hhonest := openPath_verifyPath p depth
      (traceLde.map fun v => hashFp5 p (Fp5.ofBase v)) qIdx hleavesSz hqIdx
    rw [List.getElem_map] at hhonest
    have hdirsEq : path.map Prod.fst =
        (openPath p depth (traceLde.map fun v => hashFp5 p (Fp5.ofBase v)) qIdx).map Prod.fst := by
      rw [hdirs, openPath_dirs]
    exact merkle_leaf_binding hdirsEq hvp hhonest hh

/-- **End-to-end cryptographic trace binding**: if `miniStarkVerify` accepts a proof whose
`traceRoot` is the honest Poseidon2 Merkle root of `traceLde` (`traceLde.length = 2 ^ extDepth`),
yet at some query `q` the opened `valPos` or `valNeg` disagrees modulo `p` with the honestly
committed `traceLde` at `(posIdx, negIdx)`, then there exists an explicit Poseidon2
`compress2to1 p` collision (`IsCollision p`). -/
theorem miniStarkVerify_trace_binding (p : Params12) (tr : FsTranscript)
    (stmt : StarkStatement) (traceLde : List Goldilocks) (proof : MiniStarkProof) (q : Nat)
    (hsz : traceLde.length = 2 ^ stmt.extDepth)
    (hroot : proof.traceRoot = (commitTraceLde p stmt.extDepth traceLde).2)
    (hver : miniStarkVerify p tr stmt proof = true)
    (hq : q < proof.fri.queries.length)
    (htop : q < proof.traceOpenings.length)
    (htamper :
      let idx := (proof.fri.queries[q]'hq).1
      let half := 2 ^ (stmt.extDepth - 1)
      let posIdx := idx % half
      let negIdx := posIdx + half
      let tOp := proof.traceOpenings[q]'htop
      tOp.valPos.toNat ≠ (traceLde.getD posIdx Goldilocks.zero).toNat ∨
      tOp.valNeg.toNat ≠ (traceLde.getD negIdx Goldilocks.zero).toNat) :
    ∃ a1 b1 a2 b2, IsCollision p a1 b1 a2 b2 := by
  unfold miniStarkVerify at hver
  cases h0 : (stmt.extDepth == 0) with
  | true => simp only [h0, ↓reduceIte] at hver; exact Bool.noConfusion hver
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hver
    have hextNe : stmt.extDepth ≠ 0 := fun heq => by rw [heq] at h0; exact Bool.noConfusion h0
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hextNe
    have hverQ := list_all_zip_getElem hq htop hver.2
    unfold verifyTraceQuery at hverQ; dsimp only at hverQ
    cases hfriOps : (proof.fri.queries[q]'hq).2 with
    | nil => rw [hfriOps] at hverQ; exact Bool.noConfusion hverQ
    | cons _ _ =>
      rw [hfriOps] at hverQ
      simp only [Bool.and_eq_true, beq_iff_eq] at hverQ
      obtain ⟨⟨⟨⟨hdirP, hdirN⟩, ⟨hvpP, hvpN⟩⟩, _⟩, _⟩ := hverQ
      rw [hroot] at hvpP hvpN
      unfold commitTraceLde at hvpP hvpN; dsimp only at hvpP hvpN
      have hposLt : (proof.fri.queries[q]'hq).1 % 2 ^ (stmt.extDepth - 1) <
          2 ^ (stmt.extDepth - 1) :=
        Nat.mod_lt _ (Nat.two_pow_pos (stmt.extDepth - 1))
      have hposL : (proof.fri.queries[q]'hq).1 % 2 ^ (stmt.extDepth - 1) <
          2 ^ stmt.extDepth := by
        rw [hd] at hposLt ⊢; simp only [Nat.succ_sub_one] at hposLt ⊢; rw [Nat.pow_succ]; omega
      have hnegL : (proof.fri.queries[q]'hq).1 % 2 ^ (stmt.extDepth - 1) +
          2 ^ (stmt.extDepth - 1) < 2 ^ stmt.extDepth := by
        rw [hd] at hposLt ⊢; simp only [Nat.succ_sub_one] at hposLt ⊢; rw [Nat.pow_succ]; omega
      rcases htamper with hneP | hneN
      · exact traceSingleOpening_binding hsz hposL hdirP hvpP hneP
      · exact traceSingleOpening_binding hsz hnegL hdirN hvpN hneN

end IxMP.Stark.MiniStark

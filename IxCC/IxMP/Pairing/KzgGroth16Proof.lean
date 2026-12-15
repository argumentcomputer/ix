import IxMP.Pairing.KzgGroth16
import IxMP.Pairing.Bls12381PairingProof

/-!
# Soundness and Canonicality Proofs for KZG10 and Groth16 (`IxMP.Pairing.KzgGroth16Proof`)

Formally proves:
- Constructive polynomial linear division soundness (`polyDivLinear_spec`) over `Fr = ℤ_r`:
  `polyEval poly x = frAdd (frMul (polyEval (polyDivLinear poly z) x) (frSub x z))`
  `(polyEval poly z)`.
- KZG10 verification exponent identity (`kzg_exponent_identity`), connecting `polyDivLinear_spec`
  directly to `(p(τ) - p(z)) ≡ q(τ) · (τ - z) (mod r)`.
- Canonicality preservation across KZG10 setup, commit, open, and verification pairings
  (`kzgSetup_canonical`, `kzgCommit_canonical`, `kzgOpen_canonical`, `kzgVerify_canonical_lhs_rhs`).
- Groth16 verifier input validation security (`groth16Verify_rejects_bad_input_count`,
  `groth16Verify_rejects_noncanonical_input`) and full blinded QAP algebraic completeness
  (`groth16_exponent_completeness`).
-/

set_option autoImplicit false

namespace IxMP.Pairing.Bls12381

open IxMP.Fixed
open IxMP.Field.Bls12381
open IxMP.Curve.Bls12381

/-! ## Constructive `Fr = ℤ_r` Modular Arithmetic Helpers -/

private theorem r_pos : 0 < bls12381OrderR := by decide

private theorem ite_eq_left_kzg {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split <;> first | rfl | contradiction

private theorem ite_eq_right_kzg {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split <;> first | rfl | contradiction

private theorem dite_eq_left_kzg {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬ p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  split <;> first | rfl | contradiction

private theorem mod_add_congr {a a' b b' m : Nat}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a + b) % m = (a' + b') % m := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem mod_mul_congr {a a' b b' m : Nat}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a * b) % m = (a' * b') % m := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

private theorem fr_add_sub_cancel (x z : Nat) :
    (z + frSub x z) % bls12381OrderR = x % bls12381OrderR := by
  unfold frSub
  have hle : z % bls12381OrderR ≤ x % bls12381OrderR + bls12381OrderR :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt z r_pos))
      (Nat.le_add_left bls12381OrderR (x % bls12381OrderR))
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le hle, Nat.add_mod_right, Nat.mod_mod]

private theorem mod_add_cancel_right {u v c : Nat}
    (h : (u + c) % bls12381OrderR = (v + c) % bls12381OrderR) :
    u % bls12381OrderR = v % bls12381OrderR := by
  let r := bls12381OrderR
  let k := r - c % r
  have hck : (c + k) % r = 0 := by
    have hle : c % r ≤ r := Nat.le_of_lt (Nat.mod_lt c r_pos)
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le hle, Nat.mod_self]
  have hl : (u + c + k) % r = u % r := by
    rw [Nat.add_assoc, ← Nat.add_mod_mod, hck, Nat.add_zero]
  have hr : (v + c + k) % r = v % r := by
    rw [Nat.add_assoc, ← Nat.add_mod_mod, hck, Nat.add_zero]
  have hadd : (u + c + k) % r = (v + c + k) % r := by
    rw [← Nat.mod_add_mod (u + c), h, Nat.mod_add_mod]
  exact hl.symm.trans (hadd.trans hr)

private theorem fr_sub_add_cancel (a b : Nat) :
    frSub (frAdd a b) b = a % bls12381OrderR := by
  have hsum : (frSub (frAdd a b) b + b) % bls12381OrderR = (a + b) % bls12381OrderR := by
    rw [Nat.add_comm, fr_add_sub_cancel (frAdd a b) b]
    exact Nat.mod_mod (a + b) bls12381OrderR
  have hmod := mod_add_cancel_right hsum
  unfold frSub at hmod ⊢
  rwa [Nat.mod_mod] at hmod

/-! ## Constructive Polynomial Linear Division and KZG10 Exponent Soundness -/

theorem polyDivLinearAux_snd (poly : List Nat) (z : Nat) :
    (polyDivLinearAux poly z).2 = polyEval poly z := by
  induction poly with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      dsimp only [polyDivLinearAux, polyEval, frFromNat, frAdd, frMul]
      rw [Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
    | cons c' cs' =>
      unfold polyDivLinearAux polyEval
      dsimp only
      rw [ih]

private theorem polyDivLinear_cons_cons (c c' : Nat) (cs' : List Nat) (z : Nat) :
    polyDivLinear (c :: c' :: cs') z =
      (polyDivLinearAux (c' :: cs') z).2 :: polyDivLinear (c' :: cs') z :=
  rfl

private theorem poly_step_nat (c x z d y qx : Nat) :
    (y + x * qx) * d + (c + z * y) = c + (y * (z + d) + x * (qx * d)) := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

private theorem poly_step_rhs_nat (c x y qx d : Nat) :
    c + (y * x + x * (qx * d)) = c + x * (qx * d + y) := by
  simp only [Nat.mul_add]
  ac_rfl

/-- Constructive polynomial remainder theorem in `Fr[X]`:
`p(x) ≡ q(x) · (x - z) + p(z) (mod r)` for every polynomial `p` and scalars `z, x`. -/
theorem polyDivLinear_spec (poly : List Nat) (z x : Nat) :
    polyEval poly x =
      frAdd (frMul (polyEval (polyDivLinear poly z) x) (frSub x z)) (polyEval poly z) := by
  induction poly with
  | nil =>
    dsimp only [polyEval, polyDivLinear, polyDivLinearAux, frAdd, frMul]
    rw [Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.zero_mod]
  | cons c cs ih =>
    cases cs with
    | nil =>
      dsimp only [polyEval, polyDivLinear, polyDivLinearAux, frAdd, frMul]
      rw [Nat.zero_mul, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.zero_add, Nat.mod_mod,
          Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
    | cons c' cs' =>
      have hsnd : (polyDivLinearAux (c' :: cs') z).2 = polyEval (c' :: cs') z :=
        polyDivLinearAux_snd (c' :: cs') z
      have hdiv : polyDivLinear (c :: c' :: cs') z =
          polyEval (c' :: cs') z :: polyDivLinear (c' :: cs') z := by
        rw [polyDivLinear_cons_cons, hsnd]
      rw [hdiv]
      unfold polyEval
      let y' := polyEval (c' :: cs') z
      let qx := polyEval (polyDivLinear (c' :: cs') z) x
      let d := frSub x z
      have hlhs : frAdd c (frMul x (polyEval (c' :: cs') x)) =
          (c + x * (qx * d + y')) % bls12381OrderR := by
        rw [ih]
        unfold frAdd frMul
        rw [Nat.add_mod_mod]
        apply mod_add_congr rfl
        rw [Nat.mul_mod_mod]
        exact mod_mul_congr rfl (Nat.mod_add_mod _ _ _)
      have hrhs : frAdd (frMul (frAdd y' (frMul x qx)) d) (frAdd c (frMul z y')) =
          (c + x * (qx * d + y')) % bls12381OrderR := by
        unfold frAdd frMul
        have hleft : (((y' + (x * qx) % bls12381OrderR) % bls12381OrderR * d) %
            bls12381OrderR) % bls12381OrderR = ((y' + x * qx) * d) % bls12381OrderR := by
          rw [Nat.mod_mod, Nat.mod_mul_mod]
          exact mod_mul_congr (Nat.add_mod_mod y' (x * qx) bls12381OrderR) rfl
        have hright : ((c + (z * y') % bls12381OrderR) % bls12381OrderR) % bls12381OrderR =
            (c + z * y') % bls12381OrderR := by
          rw [Nat.mod_mod, Nat.add_mod_mod]
        have hcomb := mod_add_congr hleft hright
        rw [hcomb, poly_step_nat c x z d y' qx]
        have hyzd : (y' * (z + d)) % bls12381OrderR = (y' * x) % bls12381OrderR :=
          mod_mul_congr rfl (fr_add_sub_cancel x z)
        have hstep : (c + (y' * (z + d) + x * (qx * d))) % bls12381OrderR =
            (c + (y' * x + x * (qx * d))) % bls12381OrderR :=
          mod_add_congr rfl (mod_add_congr hyzd rfl)
        rw [hstep, poly_step_rhs_nat c x y' qx d]
      exact hlhs.trans hrhs.symm

/-- KZG10 pairing exponent soundness: `p(τ) - p(z) ≡ q(τ) · (τ - z) (mod r)`. -/
theorem kzg_exponent_identity (poly : List Nat) (tau z : Nat) :
    frSub (polyEval poly tau) (polyEval poly z) =
      frMul (polyEval (polyDivLinear poly z) tau) (frSub tau z) := by
  rw [polyDivLinear_spec poly z tau, fr_sub_add_cancel]
  exact Nat.mod_mod _ _

/-! ## KZG10 Canonicality Preservation -/

theorem canonical_g1Generator : g1Generator.Canonical :=
  ⟨Fq.canonical_toMont _, Fq.canonical_toMont _, Fq.canonical_one⟩

theorem canonical_g2Generator : g2Generator.Canonical :=
  ⟨⟨Fq.canonical_toMont _, Fq.canonical_toMont _⟩,
   ⟨Fq.canonical_toMont _, Fq.canonical_toMont _⟩,
   Fq2.canonical_one⟩

/-- Canonicality invariant for a `KzgSrs`: all G1 powers and both G2 points are canonical. -/
def KzgSrs.Canonical (srs : KzgSrs) : Prop :=
  (∀ i (h : i < srs.g1Powers.size), srs.g1Powers[i].Canonical) ∧
  srs.g2Gen.Canonical ∧
  srs.g2Tau.Canonical

private theorem kzgSetupLoop_canonical (tauU : U256) :
    ∀ (n : Nat) (cur : G1Proj) (acc : Array G1Proj),
      cur.Canonical →
      (∀ i (h : i < acc.size), acc[i].Canonical) →
      ∀ i (h : i < (kzgSetupLoop tauU cur acc n).size),
        (kzgSetupLoop tauU cur acc n)[i].Canonical
  | 0, cur, acc, hcur, hacc => by
    intro i hi
    unfold kzgSetupLoop at hi ⊢
    rw [Array.getElem_push]
    split
    · exact hacc i _
    · exact hcur
  | n + 1, cur, acc, hcur, hacc => by
    unfold kzgSetupLoop
    apply kzgSetupLoop_canonical tauU n (G1Proj.scalarMul tauU cur) (acc.push cur)
      (G1Proj.canonical_scalarMul tauU hcur)
    intro i hi
    rw [Array.getElem_push]
    split
    · exact hacc i _
    · exact hcur

theorem kzgSetup_canonical (tau maxDegree : Nat) : (kzgSetup tau maxDegree).Canonical := by
  unfold kzgSetup KzgSrs.Canonical; dsimp only
  exact ⟨kzgSetupLoop_canonical (frToU256 tau) maxDegree g1Generator #[] canonical_g1Generator
      (fun _ h => absurd h (Nat.not_lt_zero _)),
    canonical_g2Generator,
    G2Proj.canonical_scalarMul (frToU256 tau) canonical_g2Generator⟩

private theorem kzgCommitLoop_canonical (powers : Array G1Proj)
    (hp : ∀ i (h : i < powers.size), powers[i].Canonical) :
    ∀ (poly : List Nat) (acc : G1Proj) (idx : Nat),
      acc.Canonical → (kzgCommitLoop powers acc idx poly).Canonical
  | [], _, _, hacc => hacc
  | c :: cs, acc, idx, hacc => by
    unfold kzgCommitLoop
    apply kzgCommitLoop_canonical powers hp cs _ (idx + 1)
    apply G1Proj.canonical_add hacc
    split
    · exact G1Proj.canonical_scalarMul (frToU256 c) (hp idx _)
    · exact G1Proj.canonical_zero

theorem kzgCommit_canonical {srs : KzgSrs} (hsrs : srs.Canonical) (poly : List Nat) :
    (kzgCommit srs poly).Canonical :=
  kzgCommitLoop_canonical srs.g1Powers hsrs.1 poly G1Proj.zero 0 G1Proj.canonical_zero

theorem kzgOpen_canonical {srs : KzgSrs} (hsrs : srs.Canonical) (poly : List Nat) (z : Nat) :
    (kzgOpen srs poly z).1 < bls12381OrderR ∧ (kzgOpen srs poly z).2.Canonical := by
  constructor
  · unfold kzgOpen
    cases poly with
    | nil => exact r_pos
    | cons _ _ => exact Nat.mod_lt _ r_pos
  · exact kzgCommit_canonical hsrs (polyDivLinear poly z)

theorem kzgVerify_canonical_lhs_rhs {srs : KzgSrs} {comm proof : G1Proj}
    (hsrs : srs.Canonical) (hcomm : comm.Canonical) (hproof : proof.Canonical) (z y : Nat) :
    Fq12.Canonical (kzgVerifyLhs srs comm y) ∧ Fq12.Canonical (kzgVerifyRhs srs z proof) := by
  constructor
  · exact pairing_canonical
      (G1Proj.canonical_add hcomm
        (G1Proj.canonical_neg (G1Proj.canonical_scalarMul (frToU256 y) canonical_g1Generator)))
      hsrs.2.1
  · exact pairing_canonical hproof
      (G2Proj.canonical_add hsrs.2.2
        (G2Proj.canonical_neg (G2Proj.canonical_scalarMul (frToU256 z) hsrs.2.1)))

/-! ## Groth16 Input Validation Security and Algebraic QAP Completeness -/

private theorem allLtRLoop_eq_false_of_ge (xs : Array Nat) :
    ∀ (fuel idx i : Nat) (hi : i < xs.size),
      idx ≤ i → i < idx + fuel → bls12381OrderR ≤ xs[i] →
      allLtRLoop xs idx fuel = false
  | 0, idx, i, _, hle, hlt, _ =>
    False.elim (Nat.not_lt_of_ge hle (Nat.add_zero idx ▸ hlt))
  | fuel + 1, idx, i, hi, hle, hlt, hge => by
    unfold allLtRLoop
    have hidx : idx < xs.size := Nat.lt_of_le_of_lt hle hi
    rw [dite_eq_left_kzg hidx]
    by_cases hltR : xs[idx] < bls12381OrderR
    · rw [ite_eq_left_kzg hltR]
      have hne : idx ≠ i := by
        intro heq; subst heq; exact Nat.not_lt_of_ge hge hltR
      have hle' : idx + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle hne)
      have hlt' : i < idx + 1 + fuel := Nat.add_right_comm idx 1 fuel ▸ hlt
      exact allLtRLoop_eq_false_of_ge xs fuel (idx + 1) i hi hle' hlt' hge
    · rw [ite_eq_right_kzg hltR]

private theorem allLtR_eq_false_of_ge (xs : Array Nat) (i : Nat) (hi : i < xs.size)
    (hge : bls12381OrderR ≤ xs[i]) : allLtR xs = false :=
  allLtRLoop_eq_false_of_ge xs xs.size 0 i hi (Nat.zero_le i) (by rw [Nat.zero_add]; exact hi) hge

/-- Groth16 verifier rejects any call whose public input length does not equal `vk.ic.size - 1`. -/
theorem groth16Verify_rejects_bad_input_count (vk : Groth16Vk)
    (pubInputs : Array Nat) (proof : Groth16Proof)
    (h : pubInputs.size + 1 ≠ vk.ic.size) :
    groth16Verify vk pubInputs proof = false := by
  unfold groth16Verify
  have hne : (pubInputs.size + 1 != vk.ic.size) = true := by
    cases hbeq : (pubInputs.size + 1 == vk.ic.size)
    · unfold bne; rw [hbeq]; rfl
    · exact absurd (beq_iff_eq.mp hbeq) h
  rw [hne, ite_eq_left_kzg rfl]

/-- Groth16 verifier rejects any non-canonical public scalar input `≥ bls12381OrderR`. -/
theorem groth16Verify_rejects_noncanonical_input (vk : Groth16Vk)
    (pubInputs : Array Nat) (proof : Groth16Proof)
    (i : Nat) (hi : i < pubInputs.size) (hge : bls12381OrderR ≤ pubInputs[i]) :
    groth16Verify vk pubInputs proof = false := by
  unfold groth16Verify
  have hfalse : allLtR pubInputs = false := allLtR_eq_false_of_ge pubInputs i hi hge
  cases (pubInputs.size + 1 != vk.ic.size)
  · rw [ite_eq_right_kzg Bool.false_ne_true, hfalse]
    simp only [Bool.not_false, ↓reduceIte]
  · rw [ite_eq_left_kzg rfl]

private theorem groth16_poly_nat (alpha beta delta aWit bWit rB sB : Nat) :
    (alpha + aWit + rB * delta) * (beta + bWit + sB * delta) +
      rB * sB * delta * delta =
    alpha * beta + (beta * aWit + alpha * bWit + aWit * bWit) +
      (sB * (alpha + aWit + rB * delta) + rB * (beta + bWit + sB * delta)) * delta := by
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

/-- Algebraic Groth16 QAP verification completeness in the scalar field `ℤ_r`:
for any QAP witness satisfying `aWit · bWit ≡ cWit + ht (mod r)` and wire split
`icSum · γ + lSum · δ ≡ β · aWit + α · bWit + cWit (mod r)`, blinded proof exponents
`(aExp, bExp, cExp)` satisfy the Groth16 pairing exponent equation
`aExp · bExp ≡ α · β + icSum · γ + cExp · δ (mod r)`. -/
theorem groth16_exponent_completeness
    (alpha beta gamma delta icSum lSum aWit bWit cWit ht rB sB aExp bExp cExp : Nat)
    (hqap : (aWit * bWit) % bls12381OrderR = (cWit + ht) % bls12381OrderR)
    (hsplit : (icSum * gamma + lSum * delta) % bls12381OrderR =
      (beta * aWit + alpha * bWit + cWit) % bls12381OrderR)
    (ha : aExp % bls12381OrderR = (alpha + aWit + rB * delta) % bls12381OrderR)
    (hb : bExp % bls12381OrderR = (beta + bWit + sB * delta) % bls12381OrderR)
    (hc : (cExp * delta) % bls12381OrderR =
      (lSum * delta + ht +
        frSub (sB * aExp + rB * bExp) (rB * sB * delta) * delta) % bls12381OrderR) :
    (aExp * bExp) % bls12381OrderR =
      (alpha * beta + icSum * gamma + cExp * delta) % bls12381OrderR := by
  let r := bls12381OrderR
  apply mod_add_cancel_right (c := rB * sB * delta * delta)
  have hlhs : (aExp * bExp + rB * sB * delta * delta) % r =
      ((alpha + aWit + rB * delta) * (beta + bWit + sB * delta) +
        rB * sB * delta * delta) % r :=
    mod_add_congr (mod_mul_congr ha hb) rfl
  have hsub : (frSub (sB * aExp + rB * bExp) (rB * sB * delta) * delta +
      rB * sB * delta * delta) % r =
      ((sB * aExp + rB * bExp) * delta) % r := by
    rw [← Nat.add_mul, Nat.add_comm (frSub _ _)]
    exact mod_mul_congr (fr_add_sub_cancel (sB * aExp + rB * bExp) (rB * sB * delta)) rfl
  have habSum : ((sB * aExp + rB * bExp) * delta) % r =
      ((sB * (alpha + aWit + rB * delta) + rB * (beta + bWit + sB * delta)) * delta) % r :=
    mod_mul_congr (mod_add_congr (mod_mul_congr rfl ha) (mod_mul_congr rfl hb)) rfl
  have hrhs1 : (alpha * beta + icSum * gamma + cExp * delta + rB * sB * delta * delta) % r =
      (alpha * beta + (icSum * gamma + lSum * delta) + ht +
        (frSub (sB * aExp + rB * bExp) (rB * sB * delta) * delta +
          rB * sB * delta * delta)) % r := by
    have h1 : (alpha * beta + icSum * gamma + cExp * delta + rB * sB * delta * delta) % r =
        (alpha * beta + icSum * gamma +
          (lSum * delta + ht +
            frSub (sB * aExp + rB * bExp) (rB * sB * delta) * delta) +
          rB * sB * delta * delta) % r :=
      mod_add_congr (mod_add_congr rfl hc) rfl
    rw [h1]
    have hre : alpha * beta + icSum * gamma +
        (lSum * delta + ht + frSub (sB * aExp + rB * bExp) (rB * sB * delta) * delta) +
        rB * sB * delta * delta =
        alpha * beta + (icSum * gamma + lSum * delta) + ht +
        (frSub (sB * aExp + rB * bExp) (rB * sB * delta) * delta +
          rB * sB * delta * delta) := by ac_rfl
    rw [hre]
  have hrhs2 : (alpha * beta + (icSum * gamma + lSum * delta) + ht +
        (frSub (sB * aExp + rB * bExp) (rB * sB * delta) * delta +
          rB * sB * delta * delta)) % r =
      (alpha * beta + (beta * aWit + alpha * bWit + aWit * bWit) +
        (sB * (alpha + aWit + rB * delta) + rB * (beta + bWit + sB * delta)) * delta) % r := by
    have h1 : (alpha * beta + (icSum * gamma + lSum * delta) + ht +
          (frSub (sB * aExp + rB * bExp) (rB * sB * delta) * delta +
            rB * sB * delta * delta)) % r =
        (alpha * beta + (beta * aWit + alpha * bWit + cWit) + ht +
          (sB * (alpha + aWit + rB * delta) + rB * (beta + bWit + sB * delta)) * delta) % r :=
      mod_add_congr (mod_add_congr (mod_add_congr rfl hsplit) rfl) (hsub.trans habSum)
    rw [h1]
    have h2 : (alpha * beta + (beta * aWit + alpha * bWit + cWit) + ht) % r =
        (alpha * beta + (beta * aWit + alpha * bWit + (cWit + ht))) % r := by
      have hre : alpha * beta + (beta * aWit + alpha * bWit + cWit) + ht =
          alpha * beta + (beta * aWit + alpha * bWit + (cWit + ht)) := by ac_rfl
      rw [hre]
    have h3 : (alpha * beta + (beta * aWit + alpha * bWit + (cWit + ht))) % r =
        (alpha * beta + (beta * aWit + alpha * bWit + aWit * bWit)) % r :=
      mod_add_congr rfl (mod_add_congr rfl hqap.symm)
    exact mod_add_congr (h2.trans h3) rfl
  rw [hlhs, groth16_poly_nat, ← hrhs2, ← hrhs1]

end IxMP.Pairing.Bls12381

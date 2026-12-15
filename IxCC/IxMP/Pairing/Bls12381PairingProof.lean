import IxMP.Pairing.Bls12381Pairing
import IxMP.Field.Bls12381Fq12Proof
import IxMP.Curve.Bls12381G1Proof

/-!
# BLS12-381 Optimal Ate Pairing Proofs (`IxMP.Pairing.Bls12381PairingProof`)

Proves canonicality preservation, inversion identity laws, Frobenius composition/conjugation
identities, and degenerate pairing identity laws for `IxMP.Pairing.Bls12381Pairing`:
- `Fq{,2,6,12}.canonical_inv` and `Fq{,2,6,12}.inv_one`
- `Fq2.frobP_frobP`, `Fq6.frobP{2,3}_eq_frobP_frobP{,2}`, `Fq12.frobP{2,3}_eq_frobP_frobP{,2}`,
  `Fq12.frobP{,2,3}_one`, `Fq12.frobP{,2,3}_conj`, and `Fq12.canonical_frobP{,2,3}`
- `doubleLine_canonical`, `addLine_canonical`, `millerLoop_canonical`, `finalExp_canonical`,
  `pairing_canonical`
- `millerLoop_zero_left`, `millerLoop_zero_right`, `finalExp_one`,
  `pairing_eq_finalExp_millerLoop`, `pairing_zero_left`, `pairing_zero_right`.
-/

set_option autoImplicit false

namespace IxMP.Field.Bls12381

open IxMP.Fixed

/-! ## Congruence and `Int`-Bridge Helpers -/

private def pZ : Int := (Fq.pNat : Int)
private def valZ (a : U384) : Int := (Fq.toVal a : Int)

private theorem int_emod_congr_add {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a + b) % m = (a' + b') % m := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem int_emod_congr_sub {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a - b) % m = (a' - b') % m := by
  rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem int_emod_congr_mul {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a * b) % m = (a' * b') % m := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem int_emod_congr_neg {a a' m : Int} (h : a % m = a' % m) :
    (-a) % m = (-a') % m := by
  have h0 := int_emod_congr_sub (rfl : (0 : Int) % m = 0 % m) h
  simpa only [Int.zero_sub] using h0

private theorem nat_mod_eq_of_int_emod {a b : Nat}
    (h : (a : Int) % pZ = (b : Int) % pZ) : a % Fq.pNat = b % Fq.pNat := by
  unfold pZ at h
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h
  exact Int.ofNat.inj h

private theorem eq_of_valZ_emod {a b : U384} (ha : Fq.Canonical a) (hb : Fq.Canonical b)
    (h : valZ a % pZ = valZ b % pZ) : a = b := by
  have hnat := nat_mod_eq_of_int_emod h
  rw [Nat.mod_eq_of_lt (Fq.toVal_lt a), Nat.mod_eq_of_lt (Fq.toVal_lt b)] at hnat
  exact Fq.eq_of_toVal_eq ha hb hnat

private theorem fq2_mk_congr {a0 b0 a1 b1 : U384} (h0 : a0 = b0) (h1 : a1 = b1) :
    Fq2.mk a0 a1 = Fq2.mk b0 b1 := by subst h0; subst h1; rfl

private theorem fq6_mk_congr {a0 b0 a1 b1 a2 b2 : Fq2}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    Fq6.mk a0 a1 a2 = Fq6.mk b0 b1 b2 := by subst h0; subst h1; subst h2; rfl

private theorem fq12_mk_congr {a0 b0 a1 b1 : Fq6} (h0 : a0 = b0) (h1 : a1 = b1) :
    Fq12.mk a0 a1 = Fq12.mk b0 b1 := by subst h0; subst h1; rfl

private theorem fq2_eq_of_valZ_emod {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b)
    (h0 : valZ a.c0 % pZ = valZ b.c0 % pZ) (h1 : valZ a.c1 % pZ = valZ b.c1 % pZ) : a = b := by
  cases a; cases b; dsimp only at h0 h1
  exact fq2_mk_congr (eq_of_valZ_emod ha.1 hb.1 h0) (eq_of_valZ_emod ha.2 hb.2 h1)

private theorem valZ_neg {a : U384} (ha : Fq.Canonical a) :
    valZ (Fq.neg a) % pZ = (-valZ a) % pZ := by
  unfold valZ pZ
  rw [Fq.toVal_neg ha, Int.natCast_emod, Int.emod_emod]
  have hlt : Fq.toVal a < Fq.pNat := Fq.toVal_lt a
  have hcast : ((Fq.pNat - Fq.toVal a : Nat) : Int) = -(Fq.toVal a : Int) + (Fq.pNat : Int) := by
    omega
  rw [hcast, Int.add_emod_right]

private theorem valZ_fq2_neg {a : Fq2} (ha : Fq2.Canonical a) :
    valZ (Fq2.neg a).c0 % pZ = (-valZ a.c0) % pZ ∧
    valZ (Fq2.neg a).c1 % pZ = (-valZ a.c1) % pZ :=
  ⟨valZ_neg ha.1, valZ_neg ha.2⟩

private theorem valZ_fq2_conj {a : Fq2} (ha : Fq2.Canonical a) :
    valZ (Fq2.conj a).c0 % pZ = valZ a.c0 % pZ ∧
    valZ (Fq2.conj a).c1 % pZ = (-valZ a.c1) % pZ :=
  ⟨rfl, valZ_neg ha.2⟩

private theorem valZ_fq2_mul {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    valZ (Fq2.mul a b).c0 % pZ = (valZ a.c0 * valZ b.c0 - valZ a.c1 * valZ b.c1) % pZ ∧
    valZ (Fq2.mul a b).c1 % pZ = (valZ a.c0 * valZ b.c1 + valZ a.c1 * valZ b.c0) % pZ := by
  have hm := Fq2.toVal_mul ha hb
  constructor
  · unfold valZ pZ
    rw [hm.1, Int.natCast_emod, Int.emod_emod]
    have hlt : Fq.toVal a.c1 * Fq.toVal b.c1 < Fq.pNat * Fq.pNat :=
      Nat.mul_lt_mul'' (Fq.toVal_lt a.c1) (Fq.toVal_lt b.c1)
    have hcast : ((Fq.toVal a.c0 * Fq.toVal b.c0 + Fq.pNat * Fq.pNat -
        Fq.toVal a.c1 * Fq.toVal b.c1 : Nat) : Int) =
        (Fq.toVal a.c0 : Int) * (Fq.toVal b.c0 : Int) -
        (Fq.toVal a.c1 : Int) * (Fq.toVal b.c1 : Int) +
        (Fq.pNat : Int) * (Fq.pNat : Int) := by omega
    rw [hcast, Int.add_mul_emod_self_right]
  · unfold valZ pZ
    rw [hm.2, Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.emod_emod]

private theorem fq2_mul_assoc_int (a0 a1 b0 b1 c0 c1 : Int) :
    ((a0 * b0 - a1 * b1) * c0 - (a0 * b1 + a1 * b0) * c1 =
      a0 * (b0 * c0 - b1 * c1) - a1 * (b0 * c1 + b1 * c0)) ∧
    ((a0 * b0 - a1 * b1) * c1 + (a0 * b1 + a1 * b0) * c0 =
      a0 * (b0 * c1 + b1 * c0) + a1 * (b0 * c0 - b1 * c1)) := by
  constructor <;>
    (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)

private theorem fq2_conj_mul_int (a0 a1 b0 b1 : Int) :
    (a0 * b0 - a1 * b1 = a0 * b0 - (-a1) * (-b1)) ∧
    (-(a0 * b1 + a1 * b0) = a0 * (-b1) + (-a1) * b0) := by
  constructor <;> simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg] <;> omega

private theorem fq2_mul_neg_left_int (a0 a1 b0 b1 : Int) :
    ((-a0) * b0 - (-a1) * b1 = -(a0 * b0 - a1 * b1)) ∧
    ((-a0) * b1 + (-a1) * b0 = -(a0 * b1 + a1 * b0)) := by
  constructor <;> (simp only [Int.neg_mul]; omega)

/-! ## Basic `Fq`, `Fq2`, `Fq6`, `Fq12` Identity and Inversion Laws -/

private theorem fq_add_zero {a : U384} (ha : Fq.Canonical a) : Fq.add a Fq.zero = a :=
  Fq.eq_of_toVal_eq (Fq.canonical_add ha Fq.canonical_zero) ha
    (by rw [Fq.toVal_add ha Fq.canonical_zero, Fq.toVal_zero, Nat.add_zero,
            Nat.mod_eq_of_lt (Fq.toVal_lt a)])

private theorem fq_sub_zero {a : U384} (ha : Fq.Canonical a) : Fq.sub a Fq.zero = a :=
  Fq.eq_of_toVal_eq (Fq.canonical_sub ha Fq.canonical_zero) ha
    (by rw [Fq.toVal_sub ha Fq.canonical_zero, Fq.toVal_zero, Nat.sub_zero,
            Nat.add_mod_right, Nat.mod_eq_of_lt (Fq.toVal_lt a)])

private theorem fq_neg_zero : Fq.neg Fq.zero = Fq.zero :=
  Fq.eq_of_toVal_eq (Fq.canonical_neg Fq.canonical_zero) Fq.canonical_zero
    (by rw [Fq.toVal_neg Fq.canonical_zero, Fq.toVal_zero, Nat.sub_zero, Nat.mod_self])

private theorem fq_neg_neg {a : U384} (ha : Fq.Canonical a) : Fq.neg (Fq.neg a) = a :=
  eq_of_valZ_emod (Fq.canonical_neg (Fq.canonical_neg ha)) ha
    ((valZ_neg (Fq.canonical_neg ha)).trans
      ((int_emod_congr_neg (valZ_neg ha)).trans (by rw [Int.neg_neg])))

private theorem fq_mul_zero (a : U384) : Fq.mul a Fq.zero = Fq.zero :=
  Fq.eq_of_toVal_eq (Fq.canonical_mul a Fq.canonical_zero) Fq.canonical_zero
    (by rw [Fq.toVal_mul a Fq.canonical_zero, Fq.toVal_zero, Nat.mul_zero, Nat.zero_mod])

private theorem fq_mul_one {a : U384} (ha : Fq.Canonical a) : Fq.mul a Fq.one = a :=
  Fq.eq_of_toVal_eq (Fq.canonical_mul a Fq.canonical_one) ha
    (by rw [Fq.toVal_mul a Fq.canonical_one, Fq.toVal_one, Nat.mul_one,
            Nat.mod_eq_of_lt (Fq.toVal_lt a)])

private theorem fq_sqr_zero : Fq.sqr Fq.zero = Fq.zero := by
  rw [Fq.sqr_eq_mul Fq.canonical_zero, fq_mul_zero]

private theorem fq_sqr_one : Fq.sqr Fq.one = Fq.one := by
  rw [Fq.sqr_eq_mul Fq.canonical_one, fq_mul_one Fq.canonical_one]

private theorem fq2_add_zero {a : Fq2} (ha : Fq2.Canonical a) : Fq2.add a Fq2.zero = a :=
  fq2_mk_congr (fq_add_zero ha.1) (fq_add_zero ha.2)

private theorem fq2_sub_zero {a : Fq2} (ha : Fq2.Canonical a) : Fq2.sub a Fq2.zero = a :=
  fq2_mk_congr (fq_sub_zero ha.1) (fq_sub_zero ha.2)

private theorem fq2_neg_zero : Fq2.neg Fq2.zero = Fq2.zero :=
  fq2_mk_congr fq_neg_zero fq_neg_zero

private theorem fq2_nr_zero : Fq2.mulByNonResidue Fq2.zero = Fq2.zero :=
  fq2_mk_congr (fq_sub_zero Fq.canonical_zero) (fq_add_zero Fq.canonical_zero)

private theorem fq2_mul_zero {a : Fq2} (ha : Fq2.Canonical a) : Fq2.mul a Fq2.zero = Fq2.zero := by
  refine fq2_eq_of_valZ_emod (Fq2.canonical_mul ha Fq2.canonical_zero) Fq2.canonical_zero ?_ ?_
  · rw [(valZ_fq2_mul ha Fq2.canonical_zero).1]
    unfold valZ Fq2.zero; dsimp only; rw [Fq.toVal_zero]
    rw [Int.ofNat_zero, Int.mul_zero, Int.mul_zero, Int.sub_zero]
  · rw [(valZ_fq2_mul ha Fq2.canonical_zero).2]
    unfold valZ Fq2.zero; dsimp only; rw [Fq.toVal_zero]
    rw [Int.ofNat_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]

private theorem fq2_zero_mul {a : Fq2} (ha : Fq2.Canonical a) : Fq2.mul Fq2.zero a = Fq2.zero := by
  rw [Fq2.mul_comm Fq2.canonical_zero ha, fq2_mul_zero ha]

private theorem fq2_mul_one {a : Fq2} (ha : Fq2.Canonical a) : Fq2.mul a Fq2.one = a := by
  refine fq2_eq_of_valZ_emod (Fq2.canonical_mul ha Fq2.canonical_one) ha ?_ ?_
  · rw [(valZ_fq2_mul ha Fq2.canonical_one).1]
    unfold valZ Fq2.one; dsimp only; rw [Fq.toVal_one, Fq.toVal_zero]
    rw [Int.ofNat_one, Int.ofNat_zero, Int.mul_one, Int.mul_zero, Int.sub_zero]
  · rw [(valZ_fq2_mul ha Fq2.canonical_one).2]
    unfold valZ Fq2.one; dsimp only; rw [Fq.toVal_one, Fq.toVal_zero]
    rw [Int.ofNat_one, Int.ofNat_zero, Int.mul_one, Int.mul_zero, Int.zero_add]

private theorem fq2_sqr_zero : Fq2.sqr Fq2.zero = Fq2.zero := by
  rw [Fq2.sqr_eq_mul Fq2.canonical_zero, fq2_mul_zero Fq2.canonical_zero]

private theorem fq2_sqr_one : Fq2.sqr Fq2.one = Fq2.one := by
  rw [Fq2.sqr_eq_mul Fq2.canonical_one, fq2_mul_one Fq2.canonical_one]

private theorem fq2_mul_assoc {a b c : Fq2}
    (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) (hc : Fq2.Canonical c) :
    Fq2.mul (Fq2.mul a b) c = Fq2.mul a (Fq2.mul b c) := by
  have hab := valZ_fq2_mul ha hb
  have hbc := valZ_fq2_mul hb hc
  refine fq2_eq_of_valZ_emod
    (Fq2.canonical_mul (Fq2.canonical_mul ha hb) hc)
    (Fq2.canonical_mul ha (Fq2.canonical_mul hb hc)) ?_ ?_
  · rw [(valZ_fq2_mul (Fq2.canonical_mul ha hb) hc).1,
        (valZ_fq2_mul ha (Fq2.canonical_mul hb hc)).1,
        int_emod_congr_sub (int_emod_congr_mul hab.1 rfl) (int_emod_congr_mul hab.2 rfl),
        int_emod_congr_sub (int_emod_congr_mul rfl hbc.1) (int_emod_congr_mul rfl hbc.2)]
    exact congrArg (· % pZ)
      (fq2_mul_assoc_int (valZ a.c0) (valZ a.c1) (valZ b.c0) (valZ b.c1)
        (valZ c.c0) (valZ c.c1)).1
  · rw [(valZ_fq2_mul (Fq2.canonical_mul ha hb) hc).2,
        (valZ_fq2_mul ha (Fq2.canonical_mul hb hc)).2,
        int_emod_congr_add (int_emod_congr_mul hab.1 rfl) (int_emod_congr_mul hab.2 rfl),
        int_emod_congr_add (int_emod_congr_mul rfl hbc.2) (int_emod_congr_mul rfl hbc.1)]
    exact congrArg (· % pZ)
      (fq2_mul_assoc_int (valZ a.c0) (valZ a.c1) (valZ b.c0) (valZ b.c1)
        (valZ c.c0) (valZ c.c1)).2

private theorem fq2_mul_neg_left {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    Fq2.mul (Fq2.neg a) b = Fq2.neg (Fq2.mul a b) := by
  have hna := valZ_fq2_neg ha
  have hab := valZ_fq2_mul ha hb
  refine fq2_eq_of_valZ_emod
    (Fq2.canonical_mul (Fq2.canonical_neg ha) hb)
    (Fq2.canonical_neg (Fq2.canonical_mul ha hb)) ?_ ?_
  · rw [(valZ_fq2_mul (Fq2.canonical_neg ha) hb).1, (valZ_fq2_neg (Fq2.canonical_mul ha hb)).1,
        int_emod_congr_sub (int_emod_congr_mul hna.1 rfl) (int_emod_congr_mul hna.2 rfl),
        int_emod_congr_neg hab.1]
    exact congrArg (· % pZ) (fq2_mul_neg_left_int (valZ a.c0) (valZ a.c1) (valZ b.c0) (valZ b.c1)).1
  · rw [(valZ_fq2_mul (Fq2.canonical_neg ha) hb).2, (valZ_fq2_neg (Fq2.canonical_mul ha hb)).2,
        int_emod_congr_add (int_emod_congr_mul hna.1 rfl) (int_emod_congr_mul hna.2 rfl),
        int_emod_congr_neg hab.2]
    exact congrArg (· % pZ) (fq2_mul_neg_left_int (valZ a.c0) (valZ a.c1) (valZ b.c0) (valZ b.c1)).2

private theorem fq2_conj_mul {a b : Fq2} (ha : Fq2.Canonical a) (hb : Fq2.Canonical b) :
    Fq2.conj (Fq2.mul a b) = Fq2.mul (Fq2.conj a) (Fq2.conj b) := by
  have hca := valZ_fq2_conj ha
  have hcb := valZ_fq2_conj hb
  have hab := valZ_fq2_mul ha hb
  refine fq2_eq_of_valZ_emod
    (Fq2.canonical_conj (Fq2.canonical_mul ha hb))
    (Fq2.canonical_mul (Fq2.canonical_conj ha) (Fq2.canonical_conj hb)) ?_ ?_
  · rw [(valZ_fq2_conj (Fq2.canonical_mul ha hb)).1,
        (valZ_fq2_mul (Fq2.canonical_conj ha) (Fq2.canonical_conj hb)).1,
        hab.1,
        int_emod_congr_sub (int_emod_congr_mul hca.1 hcb.1) (int_emod_congr_mul hca.2 hcb.2)]
    exact congrArg (· % pZ) (fq2_conj_mul_int (valZ a.c0) (valZ a.c1) (valZ b.c0) (valZ b.c1)).1
  · rw [(valZ_fq2_conj (Fq2.canonical_mul ha hb)).2,
        (valZ_fq2_mul (Fq2.canonical_conj ha) (Fq2.canonical_conj hb)).2,
        int_emod_congr_neg hab.2,
        int_emod_congr_add (int_emod_congr_mul hca.1 hcb.2) (int_emod_congr_mul hca.2 hcb.1)]
    exact congrArg (· % pZ) (fq2_conj_mul_int (valZ a.c0) (valZ a.c1) (valZ b.c0) (valZ b.c1)).2

private theorem fqPowConstLoop_canonical {base acc : U384} (exp : U384)
    (hb : Fq.Canonical base) (ha : Fq.Canonical acc) :
    ∀ n : Nat, Fq.Canonical (fqPowConstLoop base acc exp n)
  | 0 => ha
  | n + 1 => by
    unfold fqPowConstLoop; dsimp only
    have hsq := Fq.canonical_sqr ha
    cases u384Bit exp n
    · exact fqPowConstLoop_canonical exp hb hsq n
    · exact fqPowConstLoop_canonical exp hb (Fq.canonical_mul _ hb) n

theorem Fq.canonical_inv {a : U384} (ha : Fq.Canonical a) : Fq.Canonical (Fq.inv a) :=
  fqPowConstLoop_canonical fqPMinus2 ha Fq.canonical_one 381

private theorem fqPowConstLoop_one (exp : U384) :
    ∀ n : Nat, fqPowConstLoop Fq.one Fq.one exp n = Fq.one
  | 0 => rfl
  | n + 1 => by
    unfold fqPowConstLoop; dsimp only
    rw [fq_sqr_one]
    cases u384Bit exp n
    · exact fqPowConstLoop_one exp n
    · rw [fq_mul_one Fq.canonical_one]; exact fqPowConstLoop_one exp n

theorem Fq.inv_one : Fq.inv Fq.one = Fq.one :=
  fqPowConstLoop_one fqPMinus2 381

theorem Fq2.canonical_inv {a : Fq2} (ha : Fq2.Canonical a) : Fq2.Canonical (Fq2.inv a) := by
  unfold Fq2.inv; dsimp only
  have hinv := Fq.canonical_inv (Fq2.canonical_norm ha)
  exact ⟨Fq.canonical_mul a.c0 hinv, Fq.canonical_mul (Fq.neg a.c1) hinv⟩

theorem Fq2.inv_one : Fq2.inv Fq2.one = Fq2.one := by
  unfold Fq2.inv Fq2.norm Fq2.one; dsimp only
  rw [fq_sqr_one, fq_sqr_zero, fq_add_zero Fq.canonical_one, Fq.inv_one,
      fq_mul_one Fq.canonical_one, fq_neg_zero, fq_mul_one Fq.canonical_zero]

theorem Fq6.canonical_inv {a : Fq6} (ha : Fq6.Canonical a) : Fq6.Canonical (Fq6.inv a) := by
  unfold Fq6.inv Fq6.Canonical; dsimp only
  have ht0 := Fq2.canonical_sub (Fq2.canonical_sqr ha.1)
    (Fq2.canonical_mulByNonResidue (Fq2.canonical_mul ha.2.1 ha.2.2))
  have ht1 := Fq2.canonical_sub (Fq2.canonical_mulByNonResidue (Fq2.canonical_sqr ha.2.2))
    (Fq2.canonical_mul ha.1 ha.2.1)
  have ht2 := Fq2.canonical_sub (Fq2.canonical_sqr ha.2.1) (Fq2.canonical_mul ha.1 ha.2.2)
  have hnorm := Fq2.canonical_add (Fq2.canonical_mul ha.1 ht0)
    (Fq2.canonical_mulByNonResidue
      (Fq2.canonical_add (Fq2.canonical_mul ha.2.2 ht1) (Fq2.canonical_mul ha.2.1 ht2)))
  have hinv := Fq2.canonical_inv hnorm
  exact ⟨Fq2.canonical_mul ht0 hinv, Fq2.canonical_mul ht1 hinv, Fq2.canonical_mul ht2 hinv⟩

theorem Fq6.inv_one : Fq6.inv Fq6.one = Fq6.one := by
  unfold Fq6.inv Fq6.one; dsimp only
  simp only [fq2_sqr_one, fq2_sqr_zero, fq2_mul_zero Fq2.canonical_zero,
      fq2_mul_zero Fq2.canonical_one, fq2_nr_zero, fq2_sub_zero Fq2.canonical_one,
      fq2_sub_zero Fq2.canonical_zero, fq2_mul_one Fq2.canonical_one,
      fq2_add_zero Fq2.canonical_zero, fq2_add_zero Fq2.canonical_one,
      Fq2.inv_one, fq2_mul_one Fq2.canonical_zero]

private theorem fq6_add_zero {a : Fq6} (ha : Fq6.Canonical a) : Fq6.add a Fq6.zero = a :=
  fq6_mk_congr (fq2_add_zero ha.1) (fq2_add_zero ha.2.1) (fq2_add_zero ha.2.2)

private theorem fq6_sub_zero {a : Fq6} (ha : Fq6.Canonical a) : Fq6.sub a Fq6.zero = a :=
  fq6_mk_congr (fq2_sub_zero ha.1) (fq2_sub_zero ha.2.1) (fq2_sub_zero ha.2.2)

private theorem fq6_neg_zero : Fq6.neg Fq6.zero = Fq6.zero :=
  fq6_mk_congr fq2_neg_zero fq2_neg_zero fq2_neg_zero

private theorem fq6_mulByV_zero : Fq6.mulByV Fq6.zero = Fq6.zero :=
  fq6_mk_congr fq2_nr_zero rfl rfl

private theorem fq6_mul_one_one : Fq6.mul Fq6.one Fq6.one = Fq6.one := by
  rw [Fq6.mul_eq_direct Fq6.canonical_one Fq6.canonical_one]
  unfold Fq6.one; dsimp only
  simp only [fq2_mul_one Fq2.canonical_one, fq2_mul_zero Fq2.canonical_zero,
      fq2_mul_zero Fq2.canonical_one, fq2_zero_mul Fq2.canonical_one,
      fq2_add_zero Fq2.canonical_zero, fq2_nr_zero, fq2_add_zero Fq2.canonical_one]

private theorem fq6_mul_zero_one : Fq6.mul Fq6.zero Fq6.one = Fq6.zero := by
  rw [Fq6.mul_eq_direct Fq6.canonical_zero Fq6.canonical_one]
  unfold Fq6.zero Fq6.one; dsimp only
  simp only [fq2_zero_mul Fq2.canonical_one, fq2_mul_zero Fq2.canonical_zero,
      fq2_add_zero Fq2.canonical_zero, fq2_nr_zero]

private theorem fq6_mul_one_zero : Fq6.mul Fq6.one Fq6.zero = Fq6.zero := by
  rw [Fq6.mul_comm Fq6.canonical_one Fq6.canonical_zero, fq6_mul_zero_one]

private theorem fq6_mul_zero_zero : Fq6.mul Fq6.zero Fq6.zero = Fq6.zero := by
  rw [Fq6.mul_eq_direct Fq6.canonical_zero Fq6.canonical_zero]
  unfold Fq6.zero; dsimp only
  simp only [fq2_mul_zero Fq2.canonical_zero, fq2_add_zero Fq2.canonical_zero, fq2_nr_zero]

private theorem fq6_sqr_one : Fq6.sqr Fq6.one = Fq6.one := by
  rw [Fq6.sqr_eq_mul Fq6.canonical_one, fq6_mul_one_one]

private theorem fq6_sqr_zero : Fq6.sqr Fq6.zero = Fq6.zero := by
  rw [Fq6.sqr_eq_mul Fq6.canonical_zero, fq6_mul_zero_zero]

theorem Fq12.canonical_inv {a : Fq12} (ha : Fq12.Canonical a) : Fq12.Canonical (Fq12.inv a) := by
  unfold Fq12.inv Fq12.Canonical; dsimp only
  have ht := Fq6.canonical_sub (Fq6.canonical_sqr ha.1)
    (Fq6.canonical_mulByV (Fq6.canonical_sqr ha.2))
  have hinv := Fq6.canonical_inv ht
  exact ⟨Fq6.canonical_mul ha.1 hinv, Fq6.canonical_mul (Fq6.canonical_neg ha.2) hinv⟩

theorem Fq12.inv_one : Fq12.inv Fq12.one = Fq12.one := by
  unfold Fq12.inv Fq12.one; dsimp only
  rw [fq6_sqr_one, fq6_sqr_zero, fq6_mulByV_zero, fq6_sub_zero Fq6.canonical_one,
      Fq6.inv_one, fq6_mul_one_one, fq6_neg_zero, fq6_mul_zero_one]

theorem Fq12.conj_one : Fq12.conj Fq12.one = Fq12.one :=
  fq12_mk_congr rfl fq6_neg_zero

theorem Fq12.mul_one_one : Fq12.mul Fq12.one Fq12.one = Fq12.one := by
  rw [Fq12.mul_eq_direct Fq12.canonical_one Fq12.canonical_one]
  unfold Fq12.one; dsimp only
  rw [fq6_mul_one_one, fq6_mul_zero_zero, fq6_mulByV_zero, fq6_add_zero Fq6.canonical_one,
      fq6_mul_one_zero, fq6_mul_zero_one, fq6_add_zero Fq6.canonical_zero]

theorem Fq12.sqr_one : Fq12.sqr Fq12.one = Fq12.one := by
  rw [Fq12.sqr_eq_mul Fq12.canonical_one, Fq12.mul_one_one]

/-! ## Frobenius Canonicality and Algebraic Laws -/

private theorem fq2PowConstLoop_canonical {base acc : Fq2} (exp : U384)
    (hb : Fq2.Canonical base) (ha : Fq2.Canonical acc) :
    ∀ n : Nat, Fq2.Canonical (fq2PowConstLoop base acc exp n)
  | 0 => ha
  | n + 1 => by
    unfold fq2PowConstLoop; dsimp only
    have hsq := Fq2.canonical_sqr ha
    cases u384Bit exp n
    · exact fq2PowConstLoop_canonical exp hb hsq n
    · exact fq2PowConstLoop_canonical exp hb (Fq2.canonical_mul hsq hb) n

theorem canonical_frob12C1_1 : Fq2.Canonical frob12C1_1 :=
  fq2PowConstLoop_canonical fqPMinus1Div6 Fq2.canonical_xi Fq2.canonical_one 379

theorem canonical_frob6C1_1 : Fq2.Canonical frob6C1_1 :=
  Fq2.canonical_sqr canonical_frob12C1_1

theorem canonical_frob6C2_1 : Fq2.Canonical frob6C2_1 :=
  Fq2.canonical_sqr canonical_frob6C1_1

theorem canonical_frob6C1_2 : Fq2.Canonical frob6C1_2 :=
  Fq2.canonical_mul (Fq2.canonical_conj canonical_frob6C1_1) canonical_frob6C1_1

theorem canonical_frob6C2_2 : Fq2.Canonical frob6C2_2 :=
  Fq2.canonical_mul (Fq2.canonical_conj canonical_frob6C2_1) canonical_frob6C2_1

theorem canonical_frob6C1_3 : Fq2.Canonical frob6C1_3 :=
  Fq2.canonical_mul (Fq2.canonical_conj canonical_frob6C1_2) canonical_frob6C1_1

theorem canonical_frob6C2_3 : Fq2.Canonical frob6C2_3 :=
  Fq2.canonical_mul (Fq2.canonical_conj canonical_frob6C2_2) canonical_frob6C2_1

theorem canonical_frob12C1_2 : Fq2.Canonical frob12C1_2 :=
  Fq2.canonical_mul (Fq2.canonical_conj canonical_frob12C1_1) canonical_frob12C1_1

theorem canonical_frob12C1_3 : Fq2.Canonical frob12C1_3 :=
  Fq2.canonical_mul (Fq2.canonical_conj canonical_frob12C1_2) canonical_frob12C1_1

theorem Fq2.canonical_frobP {a : Fq2} (ha : Fq2.Canonical a) : Fq2.Canonical (Fq2.frobP a) :=
  Fq2.canonical_conj ha

theorem Fq2.frobP_frobP {a : Fq2} (ha : Fq2.Canonical a) : Fq2.frobP (Fq2.frobP a) = a := by
  cases a; unfold Fq2.frobP Fq2.conj; dsimp only
  exact fq2_mk_congr rfl (fq_neg_neg ha.2)

theorem Fq2.frobP_zero : Fq2.frobP Fq2.zero = Fq2.zero :=
  fq2_mk_congr rfl fq_neg_zero

theorem Fq2.frobP_one : Fq2.frobP Fq2.one = Fq2.one :=
  fq2_mk_congr rfl fq_neg_zero

theorem Fq2.frobP_neg (a : Fq2) :
    Fq2.frobP (Fq2.neg a) = Fq2.neg (Fq2.frobP a) :=
  rfl

theorem Fq6.canonical_mulByFq2 {a : Fq6} {s : Fq2}
    (ha : Fq6.Canonical a) (hs : Fq2.Canonical s) : Fq6.Canonical (Fq6.mulByFq2 a s) :=
  ⟨Fq2.canonical_mul ha.1 hs, Fq2.canonical_mul ha.2.1 hs, Fq2.canonical_mul ha.2.2 hs⟩

theorem Fq6.canonical_frobP {a : Fq6} (ha : Fq6.Canonical a) : Fq6.Canonical (Fq6.frobP a) :=
  ⟨Fq2.canonical_frobP ha.1,
   Fq2.canonical_mul (Fq2.canonical_frobP ha.2.1) canonical_frob6C1_1,
   Fq2.canonical_mul (Fq2.canonical_frobP ha.2.2) canonical_frob6C2_1⟩

theorem Fq6.canonical_frobP2 {a : Fq6} (ha : Fq6.Canonical a) : Fq6.Canonical (Fq6.frobP2 a) := by
  unfold Fq6.frobP2 Fq6.Canonical; dsimp only
  exact ⟨ha.1, Fq2.canonical_mul ha.2.1 canonical_frob6C1_2,
    Fq2.canonical_mul ha.2.2 canonical_frob6C2_2⟩

theorem Fq6.canonical_frobP3 {a : Fq6} (ha : Fq6.Canonical a) : Fq6.Canonical (Fq6.frobP3 a) :=
  ⟨Fq2.canonical_frobP ha.1,
   Fq2.canonical_mul (Fq2.canonical_frobP ha.2.1) canonical_frob6C1_3,
   Fq2.canonical_mul (Fq2.canonical_frobP ha.2.2) canonical_frob6C2_3⟩

private theorem fq6_mulByFq2_zero {s : Fq2} (hs : Fq2.Canonical s) :
    Fq6.mulByFq2 Fq6.zero s = Fq6.zero :=
  fq6_mk_congr (fq2_zero_mul hs) (fq2_zero_mul hs) (fq2_zero_mul hs)

private theorem fq6_mulByFq2_neg {a : Fq6} {s : Fq2}
    (ha : Fq6.Canonical a) (hs : Fq2.Canonical s) :
    Fq6.mulByFq2 (Fq6.neg a) s = Fq6.neg (Fq6.mulByFq2 a s) :=
  fq6_mk_congr (fq2_mul_neg_left ha.1 hs) (fq2_mul_neg_left ha.2.1 hs) (fq2_mul_neg_left ha.2.2 hs)

private theorem fq6_mulByFq2_mulByFq2 {a : Fq6} {j k : Fq2}
    (ha : Fq6.Canonical a) (hj : Fq2.Canonical j) (hk : Fq2.Canonical k) :
    Fq6.mulByFq2 (Fq6.mulByFq2 a j) k = Fq6.mulByFq2 a (Fq2.mul j k) :=
  fq6_mk_congr (fq2_mul_assoc ha.1 hj hk) (fq2_mul_assoc ha.2.1 hj hk) (fq2_mul_assoc ha.2.2 hj hk)

private theorem fq6_frobP_mulByFq2 {a : Fq6} {k : Fq2}
    (ha : Fq6.Canonical a) (hk : Fq2.Canonical k) :
    Fq6.frobP (Fq6.mulByFq2 a k) = Fq6.mulByFq2 (Fq6.frobP a) (Fq2.conj k) := by
  unfold Fq6.frobP Fq6.mulByFq2 Fq2.frobP; dsimp only
  refine fq6_mk_congr (fq2_conj_mul ha.1 hk) ?_ ?_
  · rw [fq2_conj_mul ha.2.1 hk,
        fq2_mul_assoc (Fq2.canonical_conj ha.2.1) (Fq2.canonical_conj hk) canonical_frob6C1_1,
        Fq2.mul_comm (Fq2.canonical_conj hk) canonical_frob6C1_1,
        ← fq2_mul_assoc (Fq2.canonical_conj ha.2.1) canonical_frob6C1_1 (Fq2.canonical_conj hk)]
  · rw [fq2_conj_mul ha.2.2 hk,
        fq2_mul_assoc (Fq2.canonical_conj ha.2.2) (Fq2.canonical_conj hk) canonical_frob6C2_1,
        Fq2.mul_comm (Fq2.canonical_conj hk) canonical_frob6C2_1,
        ← fq2_mul_assoc (Fq2.canonical_conj ha.2.2) canonical_frob6C2_1 (Fq2.canonical_conj hk)]

theorem Fq6.frobP_zero : Fq6.frobP Fq6.zero = Fq6.zero := by
  unfold Fq6.frobP Fq6.zero; dsimp only
  rw [Fq2.frobP_zero, fq2_zero_mul canonical_frob6C1_1, fq2_zero_mul canonical_frob6C2_1]

theorem Fq6.frobP_one : Fq6.frobP Fq6.one = Fq6.one := by
  unfold Fq6.frobP Fq6.one; dsimp only
  rw [Fq2.frobP_one, Fq2.frobP_zero, fq2_zero_mul canonical_frob6C1_1,
      fq2_zero_mul canonical_frob6C2_1]

theorem Fq6.frobP2_zero : Fq6.frobP2 Fq6.zero = Fq6.zero := by
  unfold Fq6.frobP2 Fq6.zero; dsimp only
  rw [fq2_zero_mul canonical_frob6C1_2, fq2_zero_mul canonical_frob6C2_2]

theorem Fq6.frobP2_one : Fq6.frobP2 Fq6.one = Fq6.one := by
  unfold Fq6.frobP2 Fq6.one; dsimp only
  rw [fq2_zero_mul canonical_frob6C1_2, fq2_zero_mul canonical_frob6C2_2]

theorem Fq6.frobP3_zero : Fq6.frobP3 Fq6.zero = Fq6.zero := by
  unfold Fq6.frobP3 Fq6.zero; dsimp only
  rw [Fq2.frobP_zero, fq2_zero_mul canonical_frob6C1_3, fq2_zero_mul canonical_frob6C2_3]

theorem Fq6.frobP3_one : Fq6.frobP3 Fq6.one = Fq6.one := by
  unfold Fq6.frobP3 Fq6.one; dsimp only
  rw [Fq2.frobP_one, Fq2.frobP_zero, fq2_zero_mul canonical_frob6C1_3,
      fq2_zero_mul canonical_frob6C2_3]

theorem Fq6.frobP_neg {a : Fq6} (ha : Fq6.Canonical a) :
    Fq6.frobP (Fq6.neg a) = Fq6.neg (Fq6.frobP a) := by
  unfold Fq6.frobP Fq6.neg; dsimp only
  refine fq6_mk_congr (Fq2.frobP_neg a.c0) ?_ ?_
  · rw [Fq2.frobP_neg a.c1, fq2_mul_neg_left (Fq2.canonical_frobP ha.2.1) canonical_frob6C1_1]
  · rw [Fq2.frobP_neg a.c2, fq2_mul_neg_left (Fq2.canonical_frobP ha.2.2) canonical_frob6C2_1]

theorem Fq6.frobP2_neg {a : Fq6} (ha : Fq6.Canonical a) :
    Fq6.frobP2 (Fq6.neg a) = Fq6.neg (Fq6.frobP2 a) := by
  unfold Fq6.frobP2 Fq6.neg; dsimp only
  exact fq6_mk_congr rfl
    (fq2_mul_neg_left ha.2.1 canonical_frob6C1_2)
    (fq2_mul_neg_left ha.2.2 canonical_frob6C2_2)

theorem Fq6.frobP3_neg {a : Fq6} (ha : Fq6.Canonical a) :
    Fq6.frobP3 (Fq6.neg a) = Fq6.neg (Fq6.frobP3 a) := by
  unfold Fq6.frobP3 Fq6.neg; dsimp only
  refine fq6_mk_congr (Fq2.frobP_neg a.c0) ?_ ?_
  · rw [Fq2.frobP_neg a.c1, fq2_mul_neg_left (Fq2.canonical_frobP ha.2.1) canonical_frob6C1_3]
  · rw [Fq2.frobP_neg a.c2, fq2_mul_neg_left (Fq2.canonical_frobP ha.2.2) canonical_frob6C2_3]

theorem Fq6.frobP2_eq_frobP_frobP {a : Fq6} (ha : Fq6.Canonical a) :
    Fq6.frobP2 a = Fq6.frobP (Fq6.frobP a) := by
  unfold Fq6.frobP2 Fq6.frobP; dsimp only
  refine fq6_mk_congr (Fq2.frobP_frobP ha.1).symm ?_ ?_
  · rw [show Fq2.frobP (Fq2.mul (Fq2.frobP a.c1) frob6C1_1) =
          Fq2.mul (Fq2.frobP (Fq2.frobP a.c1)) (Fq2.conj frob6C1_1) from
        fq2_conj_mul (Fq2.canonical_frobP ha.2.1) canonical_frob6C1_1,
        Fq2.frobP_frobP ha.2.1,
        fq2_mul_assoc ha.2.1 (Fq2.canonical_conj canonical_frob6C1_1) canonical_frob6C1_1]
    rfl
  · rw [show Fq2.frobP (Fq2.mul (Fq2.frobP a.c2) frob6C2_1) =
          Fq2.mul (Fq2.frobP (Fq2.frobP a.c2)) (Fq2.conj frob6C2_1) from
        fq2_conj_mul (Fq2.canonical_frobP ha.2.2) canonical_frob6C2_1,
        Fq2.frobP_frobP ha.2.2,
        fq2_mul_assoc ha.2.2 (Fq2.canonical_conj canonical_frob6C2_1) canonical_frob6C2_1]
    rfl

theorem Fq6.frobP3_eq_frobP_frobP2 {a : Fq6} (ha : Fq6.Canonical a) :
    Fq6.frobP3 a = Fq6.frobP (Fq6.frobP2 a) := by
  unfold Fq6.frobP3 Fq6.frobP Fq6.frobP2; dsimp only
  refine fq6_mk_congr rfl ?_ ?_
  · rw [show Fq2.frobP (Fq2.mul a.c1 frob6C1_2) =
          Fq2.mul (Fq2.frobP a.c1) (Fq2.conj frob6C1_2) from
        fq2_conj_mul ha.2.1 canonical_frob6C1_2,
        fq2_mul_assoc (Fq2.canonical_frobP ha.2.1)
          (Fq2.canonical_conj canonical_frob6C1_2) canonical_frob6C1_1]
    rfl
  · rw [show Fq2.frobP (Fq2.mul a.c2 frob6C2_2) =
          Fq2.mul (Fq2.frobP a.c2) (Fq2.conj frob6C2_2) from
        fq2_conj_mul ha.2.2 canonical_frob6C2_2,
        fq2_mul_assoc (Fq2.canonical_frobP ha.2.2)
          (Fq2.canonical_conj canonical_frob6C2_2) canonical_frob6C2_1]
    rfl

theorem Fq12.canonical_frobP {a : Fq12} (ha : Fq12.Canonical a) : Fq12.Canonical (Fq12.frobP a) :=
  ⟨Fq6.canonical_frobP ha.1,
   Fq6.canonical_mulByFq2 (Fq6.canonical_frobP ha.2) canonical_frob12C1_1⟩

theorem Fq12.canonical_frobP2 {a : Fq12} (ha : Fq12.Canonical a) : Fq12.Canonical (Fq12.frobP2 a) :=
  ⟨Fq6.canonical_frobP2 ha.1,
   Fq6.canonical_mulByFq2 (Fq6.canonical_frobP2 ha.2) canonical_frob12C1_2⟩

theorem Fq12.canonical_frobP3 {a : Fq12} (ha : Fq12.Canonical a) : Fq12.Canonical (Fq12.frobP3 a) :=
  ⟨Fq6.canonical_frobP3 ha.1,
   Fq6.canonical_mulByFq2 (Fq6.canonical_frobP3 ha.2) canonical_frob12C1_3⟩

theorem Fq12.frobP_one : Fq12.frobP Fq12.one = Fq12.one := by
  unfold Fq12.frobP Fq12.one; dsimp only
  rw [Fq6.frobP_one, Fq6.frobP_zero, fq6_mulByFq2_zero canonical_frob12C1_1]

theorem Fq12.frobP2_one : Fq12.frobP2 Fq12.one = Fq12.one := by
  unfold Fq12.frobP2 Fq12.one; dsimp only
  rw [Fq6.frobP2_one, Fq6.frobP2_zero, fq6_mulByFq2_zero canonical_frob12C1_2]

theorem Fq12.frobP3_one : Fq12.frobP3 Fq12.one = Fq12.one := by
  unfold Fq12.frobP3 Fq12.one; dsimp only
  rw [Fq6.frobP3_one, Fq6.frobP3_zero, fq6_mulByFq2_zero canonical_frob12C1_3]

theorem Fq12.frobP_conj {a : Fq12} (ha : Fq12.Canonical a) :
    Fq12.frobP (Fq12.conj a) = Fq12.conj (Fq12.frobP a) := by
  unfold Fq12.frobP Fq12.conj; dsimp only
  refine fq12_mk_congr rfl ?_
  rw [Fq6.frobP_neg ha.2, fq6_mulByFq2_neg (Fq6.canonical_frobP ha.2) canonical_frob12C1_1]

theorem Fq12.frobP2_conj {a : Fq12} (ha : Fq12.Canonical a) :
    Fq12.frobP2 (Fq12.conj a) = Fq12.conj (Fq12.frobP2 a) := by
  unfold Fq12.frobP2 Fq12.conj; dsimp only
  refine fq12_mk_congr rfl ?_
  rw [Fq6.frobP2_neg ha.2, fq6_mulByFq2_neg (Fq6.canonical_frobP2 ha.2) canonical_frob12C1_2]

theorem Fq12.frobP3_conj {a : Fq12} (ha : Fq12.Canonical a) :
    Fq12.frobP3 (Fq12.conj a) = Fq12.conj (Fq12.frobP3 a) := by
  unfold Fq12.frobP3 Fq12.conj; dsimp only
  refine fq12_mk_congr rfl ?_
  rw [Fq6.frobP3_neg ha.2, fq6_mulByFq2_neg (Fq6.canonical_frobP3 ha.2) canonical_frob12C1_3]

theorem Fq12.frobP2_eq_frobP_frobP {a : Fq12} (ha : Fq12.Canonical a) :
    Fq12.frobP2 a = Fq12.frobP (Fq12.frobP a) := by
  unfold Fq12.frobP2 Fq12.frobP; dsimp only
  refine fq12_mk_congr (Fq6.frobP2_eq_frobP_frobP ha.1) ?_
  rw [fq6_frobP_mulByFq2 (Fq6.canonical_frobP ha.2) canonical_frob12C1_1,
      fq6_mulByFq2_mulByFq2 (Fq6.canonical_frobP (Fq6.canonical_frobP ha.2))
        (Fq2.canonical_conj canonical_frob12C1_1) canonical_frob12C1_1,
      ← Fq6.frobP2_eq_frobP_frobP ha.2]
  rfl

theorem Fq12.frobP3_eq_frobP_frobP2 {a : Fq12} (ha : Fq12.Canonical a) :
    Fq12.frobP3 a = Fq12.frobP (Fq12.frobP2 a) := by
  unfold Fq12.frobP3 Fq12.frobP Fq12.frobP2; dsimp only
  refine fq12_mk_congr (Fq6.frobP3_eq_frobP_frobP2 ha.1) ?_
  rw [fq6_frobP_mulByFq2 (Fq6.canonical_frobP2 ha.2) canonical_frob12C1_2,
      fq6_mulByFq2_mulByFq2 (Fq6.canonical_frobP (Fq6.canonical_frobP2 ha.2))
        (Fq2.canonical_conj canonical_frob12C1_2) canonical_frob12C1_1,
      ← Fq6.frobP3_eq_frobP_frobP2 ha.2]
  rfl

end IxMP.Field.Bls12381

namespace IxMP.Pairing.Bls12381

open IxMP.Fixed
open IxMP.Field.Bls12381
open IxMP.Curve.Bls12381

/-! ## Pairing Canonicality and Degenerate Identity Laws -/

private theorem canonical_fqTwoInv : Fq.Canonical fqTwoInv :=
  Fq.canonical_toMont _

private theorem canonical_fq2MulByFq {a : Fq2} {s : U384} (hs : Fq.Canonical s) :
    Fq2.Canonical (fq2MulByFq a s) :=
  ⟨Fq.canonical_mul a.c0 hs, Fq.canonical_mul a.c1 hs⟩

private theorem canonical_fq2Double {a : Fq2} (ha : Fq2.Canonical a) :
    Fq2.Canonical (fq2Double a) :=
  Fq2.canonical_add ha ha

private theorem canonical_fq2Triple {a : Fq2} (ha : Fq2.Canonical a) :
    Fq2.Canonical (fq2Triple a) :=
  Fq2.canonical_add (Fq2.canonical_add ha ha) ha

theorem g1ToAffine_canonical {P : G1Proj} {xP yP : U384}
    (hP : P.Canonical) (h : g1ToAffine P = some (xP, yP)) :
    Fq.Canonical xP ∧ Fq.Canonical yP := by
  unfold g1ToAffine at h
  split at h
  · cases h
  · cases h
    have hinv := Fq.canonical_inv hP.2.2
    exact ⟨Fq.canonical_mul P.x hinv, Fq.canonical_mul P.y hinv⟩

theorem g2ToAffine_canonical {Q : G2Proj} {qx qy : Fq2}
    (hQ : Q.Canonical) (h : g2ToAffine Q = some (qx, qy)) :
    Fq2.Canonical qx ∧ Fq2.Canonical qy := by
  unfold g2ToAffine at h
  split at h
  · cases h
  · cases h
    have hinv := Fq2.canonical_inv hQ.2.2
    exact ⟨Fq2.canonical_mul hQ.1 hinv, Fq2.canonical_mul hQ.2.1 hinv⟩

theorem doubleLine_canonical {T : G2Proj} {xP yP : U384}
    (hT : T.Canonical) (hx : Fq.Canonical xP) (hy : Fq.Canonical yP) :
    let r := doubleLine T xP yP
    r.1.Canonical ∧ Fq2.Canonical r.2.1 ∧ Fq2.Canonical r.2.2.1 ∧ Fq2.Canonical r.2.2.2 := by
  unfold doubleLine; dsimp only
  have hb := Fq2.canonical_sqr hT.2.1
  have hc := Fq2.canonical_sqr hT.2.2
  have he := Fq2.canonical_mul canonical_b4G2 (canonical_fq2Triple hc)
  have hf := canonical_fq2Triple he
  have hh := Fq2.canonical_sub (Fq2.canonical_sqr (Fq2.canonical_add hT.2.1 hT.2.2))
    (Fq2.canonical_add hb hc)
  have hi := Fq2.canonical_sub he hb
  have he2 := Fq2.canonical_sqr he
  exact ⟨⟨Fq2.canonical_mul (canonical_fq2MulByFq canonical_fqTwoInv) (Fq2.canonical_sub hb hf),
          Fq2.canonical_sub (Fq2.canonical_sqr (canonical_fq2MulByFq canonical_fqTwoInv))
            (canonical_fq2Triple he2),
          Fq2.canonical_mul hb hh⟩,
         hi, canonical_fq2MulByFq hx, canonical_fq2MulByFq hy⟩

theorem addLine_canonical {T : G2Proj} {qx qy : Fq2} {xP yP : U384}
    (hT : T.Canonical) (hqx : Fq2.Canonical qx) (hqy : Fq2.Canonical qy)
    (hx : Fq.Canonical xP) (hy : Fq.Canonical yP) :
    let r := addLine T qx qy xP yP
    r.1.Canonical ∧ Fq2.Canonical r.2.1 ∧ Fq2.Canonical r.2.2.1 ∧ Fq2.Canonical r.2.2.2 := by
  unfold addLine; dsimp only
  have hth := Fq2.canonical_sub hT.2.1 (Fq2.canonical_mul hqy hT.2.2)
  have hlam := Fq2.canonical_sub hT.1 (Fq2.canonical_mul hqx hT.2.2)
  have hc := Fq2.canonical_sqr hth
  have hd := Fq2.canonical_sqr hlam
  have he := Fq2.canonical_mul hlam hd
  have hf := Fq2.canonical_mul hT.2.2 hc
  have hg := Fq2.canonical_mul hT.1 hd
  have hh := Fq2.canonical_sub (Fq2.canonical_add he hf) (canonical_fq2Double hg)
  have hnx := Fq2.canonical_mul hlam hh
  have hny := Fq2.canonical_sub (Fq2.canonical_mul hth (Fq2.canonical_sub hg hh))
    (Fq2.canonical_mul he hT.2.1)
  have hnz := Fq2.canonical_mul hT.2.2 he
  have hj := Fq2.canonical_sub (Fq2.canonical_mul hth hqx) (Fq2.canonical_mul hlam hqy)
  exact ⟨⟨hnx, hny, hnz⟩, hj, canonical_fq2MulByFq hx, canonical_fq2MulByFq hy⟩

private theorem millerLoopStep_canonical {xP yP : U384} {qx qy : Fq2}
    (hx : Fq.Canonical xP) (hy : Fq.Canonical yP)
    (hqx : Fq2.Canonical qx) (hqy : Fq2.Canonical qy) :
    ∀ (n : Nat) (T : G2Proj) (f : Fq12),
      T.Canonical → Fq12.Canonical f →
      Fq12.Canonical (millerLoopStep xP yP qx qy T f n)
  | 0, _, _, _, hf => hf
  | n + 1, T, f, hT, hf => by
    unfold millerLoopStep; dsimp only
    have hd := doubleLine_canonical hT hx hy
    have hf1 := Fq12.canonical_mulBy014 (Fq12.canonical_sqr hf) hd.2.1 hd.2.2.1 hd.2.2.2
    cases u64Bit blsX n
    · exact millerLoopStep_canonical hx hy hqx hqy n (doubleLine T xP yP).1 _ hd.1 hf1
    · have ha := addLine_canonical hd.1 hqx hqy hx hy
      have hf2 := Fq12.canonical_mulBy014 hf1 ha.2.1 ha.2.2.1 ha.2.2.2
      exact millerLoopStep_canonical hx hy hqx hqy n
        (addLine (doubleLine T xP yP).1 qx qy xP yP).1 _ ha.1 hf2

theorem millerLoopAffine_canonical {xP yP : U384} {qx qy : Fq2}
    (hx : Fq.Canonical xP) (hy : Fq.Canonical yP)
    (hqx : Fq2.Canonical qx) (hqy : Fq2.Canonical qy) :
    Fq12.Canonical (millerLoopAffine xP yP qx qy) :=
  Fq12.canonical_conj
    (millerLoopStep_canonical hx hy hqx hqy 63 ⟨qx, qy, Fq2.one⟩ Fq12.one
      ⟨hqx, hqy, Fq2.canonical_one⟩ Fq12.canonical_one)

theorem millerLoop_canonical {P : G1Proj} {Q : G2Proj}
    (hP : P.Canonical) (hQ : Q.Canonical) : Fq12.Canonical (millerLoop P Q) := by
  unfold millerLoop
  cases h1 : g1ToAffine P with
  | none => exact Fq12.canonical_one
  | some p =>
    cases h2 : g2ToAffine Q with
    | none => exact Fq12.canonical_one
    | some q =>
      have hp := g1ToAffine_canonical hP h1
      have hq := g2ToAffine_canonical hQ h2
      exact millerLoopAffine_canonical hp.1 hp.2 hq.1 hq.2

private theorem powAbsXLoop_canonical {base acc : Fq12}
    (hb : Fq12.Canonical base) (ha : Fq12.Canonical acc) :
    ∀ n : Nat, Fq12.Canonical (powAbsXLoop base acc n)
  | 0 => ha
  | n + 1 => by
    unfold powAbsXLoop; dsimp only
    have hsq := Fq12.canonical_sqr ha
    cases u64Bit blsX n
    · exact powAbsXLoop_canonical hb hsq n
    · exact powAbsXLoop_canonical hb (Fq12.canonical_mul hsq hb) n

theorem powAbsX_canonical {a : Fq12} (ha : Fq12.Canonical a) : Fq12.Canonical (powAbsX a) :=
  powAbsXLoop_canonical ha ha 63

theorem expByX_canonical {a : Fq12} (ha : Fq12.Canonical a) : Fq12.Canonical (expByX a) :=
  Fq12.canonical_conj (powAbsX_canonical ha)

theorem easyFinalExp_canonical {f : Fq12} (hf : Fq12.Canonical f) :
    Fq12.Canonical (easyFinalExp f) := by
  unfold easyFinalExp; dsimp only
  have hf1 := Fq12.canonical_mul (Fq12.canonical_conj hf) (Fq12.canonical_inv hf)
  exact Fq12.canonical_mul (Fq12.canonical_frobP2 hf1) hf1

theorem hardFinalExp_canonical {m : Fq12} (hm : Fq12.Canonical m) :
    Fq12.Canonical (hardFinalExp m) := by
  unfold hardFinalExp; dsimp only
  have hy0 := Fq12.canonical_sqr hm
  have hy1 := Fq12.canonical_mul (expByX_canonical hm) (Fq12.canonical_conj hm)
  have hy2 := expByX_canonical hy1
  have hy1b := Fq12.canonical_mul (Fq12.canonical_conj hy1) hy2
  have hy2b := expByX_canonical hy1b
  have hy1c := Fq12.canonical_mul (Fq12.canonical_frobP hy1b) hy2b
  have hr3 := Fq12.canonical_mul hm hy0
  have hy0b := expByX_canonical hy1c
  have hy2c := expByX_canonical hy0b
  have hy0c := Fq12.canonical_frobP2 hy1c
  have hy1d := Fq12.canonical_mul (Fq12.canonical_mul (Fq12.canonical_conj hy1c) hy2c) hy0c
  exact Fq12.canonical_mul hr3 hy1d

theorem finalExp_canonical {f : Fq12} (hf : Fq12.Canonical f) :
    Fq12.Canonical (finalExp f) :=
  hardFinalExp_canonical (easyFinalExp_canonical hf)

theorem pairing_canonical {P : G1Proj} {Q : G2Proj}
    (hP : P.Canonical) (hQ : Q.Canonical) : Fq12.Canonical (pairing P Q) := by
  unfold pairing
  cases h1 : g1ToAffine P with
  | none => exact Fq12.canonical_one
  | some p =>
    cases h2 : g2ToAffine Q with
    | none => exact Fq12.canonical_one
    | some q =>
      have hp := g1ToAffine_canonical hP h1
      have hq := g2ToAffine_canonical hQ h2
      exact finalExp_canonical (millerLoopAffine_canonical hp.1 hp.2 hq.1 hq.2)

theorem millerLoop_zero_left (Q : G2Proj) : millerLoop G1Proj.zero Q = Fq12.one := by
  unfold millerLoop g1ToAffine G1Proj.zero; rfl

theorem millerLoop_zero_right (P : G1Proj) : millerLoop P G2Proj.zero = Fq12.one := by
  unfold millerLoop g2ToAffine G2Proj.zero
  cases g1ToAffine P <;> rfl

private theorem powAbsXLoop_one : ∀ n : Nat, powAbsXLoop Fq12.one Fq12.one n = Fq12.one
  | 0 => rfl
  | n + 1 => by
    unfold powAbsXLoop; dsimp only
    rw [Fq12.sqr_one]
    cases u64Bit blsX n
    · exact powAbsXLoop_one n
    · rw [Fq12.mul_one_one]; exact powAbsXLoop_one n

theorem powAbsX_one : powAbsX Fq12.one = Fq12.one :=
  powAbsXLoop_one 63

theorem expByX_one : expByX Fq12.one = Fq12.one := by
  unfold expByX; rw [powAbsX_one, Fq12.conj_one]

theorem easyFinalExp_one : easyFinalExp Fq12.one = Fq12.one := by
  unfold easyFinalExp; dsimp only
  rw [Fq12.conj_one, Fq12.inv_one, Fq12.mul_one_one, Fq12.frobP2_one, Fq12.mul_one_one]

theorem hardFinalExp_one : hardFinalExp Fq12.one = Fq12.one := by
  unfold hardFinalExp; dsimp only
  simp only [Fq12.sqr_one, expByX_one, Fq12.conj_one, Fq12.frobP_one,
      Fq12.frobP2_one, Fq12.mul_one_one]

theorem finalExp_one : finalExp Fq12.one = Fq12.one := by
  unfold finalExp; rw [easyFinalExp_one, hardFinalExp_one]

theorem pairing_eq_finalExp_millerLoop (P : G1Proj) (Q : G2Proj) :
    pairing P Q = finalExp (millerLoop P Q) := by
  unfold pairing millerLoop
  cases g1ToAffine P <;> cases g2ToAffine Q
  · exact finalExp_one.symm
  · exact finalExp_one.symm
  · exact finalExp_one.symm
  · rfl

theorem pairing_zero_left (Q : G2Proj) : pairing G1Proj.zero Q = Fq12.one := by
  unfold pairing g1ToAffine G1Proj.zero; rfl

theorem pairing_zero_right (P : G1Proj) : pairing P G2Proj.zero = Fq12.one := by
  unfold pairing g2ToAffine G2Proj.zero
  cases g1ToAffine P <;> rfl

end IxMP.Pairing.Bls12381
